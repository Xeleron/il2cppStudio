using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>Calling convention observed for a Win32 CRT math target.</summary>
public enum Win32MathAbi { StackToSt0, XmmToXmm, X87ToSt0, XmmToInt64 }

/// <summary>
/// Address → runtime helper classification for one binary. API anchors win; otherwise call-site statistics
/// decide. The discriminating feature must appear at ≥ 80 % of sites for small samples and at a strict
/// majority (≥ 50 %) once at least 10 sites are observed, because the scanner window cannot see the
/// feature at every site; a minority feature never classifies. Every classification is logged
/// with its evidence and written to <c>runtime-helpers.json</c> by the export.
/// </summary>
public sealed partial class RuntimeHelperMap
{
    private readonly Dictionary<ulong, RuntimeHelperInfo> _byVa = [];
    private readonly Dictionary<ulong, int> _interfaceTailArities = [];
    private readonly Dictionary<ulong, int> _fixedVirtSlots = [];
    private readonly HashSet<ulong> _classInitReturnsKlass = [];
    private readonly Dictionary<ulong, (string Op, int Width)> _interlockedInteger = [];
    private readonly HashSet<ulong> _interfaceInvokeDataLookups = [];
    private readonly HashSet<ulong> _provenObjectAllocators = [];
    private readonly Dictionary<ulong, Register[]?> _provenIncomingArgs = [];
    private readonly object _provenIncomingArgsLock = new();
    private X64Disassembler? _argDisassembler;
    private NativeAbi _mapAbi;
    public IReadOnlyCollection<RuntimeHelperInfo> Helpers => _byVa.Values;

    /// <summary>Raw call-site statistics of every non-metadata call target (for diagnostics).</summary>
    public IReadOnlyDictionary<ulong, CallSiteStats> Stats { get; private set; } = new Dictionary<ulong, CallSiteStats>();

    /// <summary>Cross-caller observations for ICF-folded metadata method addresses.</summary>
    public IcfCrossCallerProfile IcfProfile { get; private set; } = new();

    public RuntimeHelperKind KindOf(ulong va) => _byVa.TryGetValue(va, out var h) ? h.Kind : RuntimeHelperKind.Unknown;

    private readonly Dictionary<ulong, HelperDiscovery> _discovery = [];

    /// <summary>Role-discovery record per non-metadata call target (identified, ambiguous, or insufficient).</summary>
    public IReadOnlyDictionary<ulong, HelperDiscovery> Discovery => _discovery;

    public HelperDiscovery? DiscoveryOf(ulong va) => _discovery.GetValueOrDefault(va);

    /// <summary>Targets identified by an exact user-generated signature pattern.</summary>
    public int SignatureIdentified { get; private set; }

    /// <summary>Signature-identified targets by role (which roles the library actually added).</summary>
    public IReadOnlyDictionary<RuntimeHelperKind, int> SignatureIdentifiedByRole => _signatureIdentifiedByRole;
    private readonly Dictionary<RuntimeHelperKind, int> _signatureIdentifiedByRole = [];

    /// <summary>Unknown targets whose body matched signatures of two or more roles; identity declined.</summary>
    public int SignatureAmbiguous { get; private set; }

    /// <summary>Unknown targets checked against the signature library with no match.</summary>
    public int SignatureNoMatch { get; private set; }

    internal int InterfaceTailArity(ulong va) => _interfaceTailArities.GetValueOrDefault(va, -1);

    /// <summary>Baked-in vtable slot for a fixed-slot <see cref="RuntimeHelperKind.VirtSlotTailCall"/>, or -1.</summary>
    internal int FixedVirtSlot(ulong va) => _fixedVirtSlots.GetValueOrDefault(va, -1);

    /// <summary>Whether this ClassInit helper provably returns its klass argument in RAX.</summary>
    internal bool ClassInitReturnsKlass(ulong va) => _classInitReturnsKlass.Contains(va);

    /// <summary>Operation name and operand width of an <see cref="RuntimeHelperKind.InterlockedInteger"/>
    /// helper, or null when the address is not one.</summary>
    internal (string Op, int Width)? InterlockedIntegerOp(ulong va) =>
        _interlockedInteger.TryGetValue(va, out var op) ? op : null;

    internal bool IsInterfaceInvokeDataLookup(ulong va) => _interfaceInvokeDataLookups.Contains(va);

    internal bool IsProvenObjectAllocator(ulong va) => _provenObjectAllocators.Contains(va);

    /// <summary>
    /// Argument registers whose incoming caller values a direct Win64 native callee may read before overwriting
    /// them, or null when that cannot be proven for every reachable path. The walk stops on a return or once a
    /// call clobbers the volatile argument registers; it rejects unresolved branches and undecoded continuations.
    /// This is a liveness fact only; call emission keeps its existing argument set.
    /// </summary>
    internal Register[]? ProvenIncomingArgumentRegisters(ulong va)
    {
        if (_mapAbi != NativeAbi.Win64 || _argDisassembler is null) return null;
        lock (_provenIncomingArgsLock)
        {
            if (_provenIncomingArgs.TryGetValue(va, out var cached)) return cached;
            var fn = _argDisassembler.Disassemble(va, 0x600);
            var proven = fn.StartVa == va && TryProvenIncomingArgumentRegisters(fn.Instructions, out var regs) ? regs : null;
            _provenIncomingArgs[va] = proven;
            return proven;
        }
    }

    /// <summary>
    /// Tracks whether each Win64 argument register still holds its caller value along every reachable path from
    /// function entry. A register read while its incoming bit is set is recorded as observed; a definite write or
    /// a call (all tracked registers are volatile) clears the bit. Returns false when a path leaves the decoded
    /// instructions through an indirect branch, a branch target outside the list, or an undecoded fallthrough.
    /// </summary>
    internal static bool TryProvenIncomingArgumentRegisters(IReadOnlyList<Instruction> instructions, out Register[] registers)
    {
        registers = [];
        if (instructions.Count is 0 or > 2048) return false;
        Register[] tracked =
        [
            Register.RCX, Register.RDX, Register.R8, Register.R9,
            Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3,
        ];
        const int All = (1 << 8) - 1;
        var indexByVa = new Dictionary<ulong, int>(instructions.Count);
        for (var i = 0; i < instructions.Count; i++)
            if (!indexByVa.TryAdd(instructions[i].IP, i)) return false;
        var incoming = new int[instructions.Count];
        Array.Fill(incoming, -1);
        var pending = new Queue<int>();
        incoming[0] = All;
        pending.Enqueue(0);
        var readMask = 0;
        var factory = new InstructionInfoFactory();
        var covered = true;
        while (pending.Count > 0 && covered)
        {
            var index = pending.Dequeue();
            var mask = incoming[index];
            if (mask == 0) continue;
            var ins = instructions[index];
            var info = factory.GetInfo(ins);
            var zeroIdiom = ins.Mnemonic is Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor or Mnemonic.Xorpd
                && ins.OpCount == 2 && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == ins.Op1Register;
            var reads = 0;
            var written = 0;
            foreach (var use in info.GetUsedRegisters())
            {
                var bit = TrackedArgumentBit(tracked, use.Register.GetFullRegister());
                if (bit < 0) continue;
                if (!zeroIdiom && use.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite)
                    reads |= 1 << bit;
                if (use.Access is OpAccess.Write or OpAccess.ReadWrite)
                    written |= 1 << bit;
            }
            if (!zeroIdiom)
            {
                // Register info includes memory operand registers on current Iced; keep the explicit base/index
                // check so a decoder change cannot silently drop a read.
                AddTrackedArgument(tracked, ins.MemoryBase, ref reads);
                AddTrackedArgument(tracked, ins.MemoryIndex, ref reads);
            }
            readMask |= mask & reads;
            var nextMask = mask & ~written;
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall) nextMask = 0;
            void Push(int nextIndex)
            {
                if (nextMask == 0) return;
                if ((uint)nextIndex >= (uint)instructions.Count) { covered = false; return; }
                if (incoming[nextIndex] == -1)
                {
                    incoming[nextIndex] = nextMask;
                    pending.Enqueue(nextIndex);
                }
                else if ((incoming[nextIndex] | nextMask) != incoming[nextIndex])
                {
                    incoming[nextIndex] |= nextMask;
                    pending.Enqueue(nextIndex);
                }
            }
            switch (ins.FlowControl)
            {
                case FlowControl.Next:
                case FlowControl.Call:
                case FlowControl.IndirectCall:
                    Push(index + 1);
                    break;
                case FlowControl.ConditionalBranch:
                    if (!indexByVa.TryGetValue(ins.NearBranchTarget, out var branchTarget)) { covered = false; break; }
                    Push(branchTarget);
                    Push(index + 1);
                    break;
                case FlowControl.UnconditionalBranch:
                    if (!indexByVa.TryGetValue(ins.NearBranchTarget, out var jumpTarget)) { covered = false; break; }
                    Push(jumpTarget);
                    break;
                case FlowControl.Return:
                case FlowControl.Interrupt:
                    break;
                default:
                    covered = false;
                    break;
            }
        }
        if (!covered) return false;
        var observed = new List<Register>();
        for (var bit = 0; bit < tracked.Length; bit++)
            if ((readMask & (1 << bit)) != 0) observed.Add(tracked[bit]);
        registers = [.. observed];
        return true;
    }

    private static int TrackedArgumentBit(Register[] tracked, Register register)
    {
        for (var i = 0; i < tracked.Length; i++)
            if (tracked[i] == register) return i;
        return -1;
    }

    private static void AddTrackedArgument(Register[] tracked, Register register, ref int mask)
    {
        if (register == Register.None) return;
        var bit = TrackedArgumentBit(tracked, register.GetFullRegister());
        if (bit >= 0) mask |= 1 << bit;
    }

    /// <summary>Call targets that are exported il2cpp_* API functions, by name (used to label native calls).</summary>
    public Dictionary<ulong, string> ExportNames { get; } = [];

    /// <summary>Win32 CRT math entry-point calling convention (stack cdecl, XMM0/XMM1 SSE2, or x87 ST0/ST1).</summary>
    public Dictionary<ulong, Win32MathAbi> Win32MathAbis { get; } = [];

    public static RuntimeHelperMap Build(NativeSymbolizer sym, X64Disassembler disasm, IEnumerable<(string Name, ulong Va)> exports, IDiagnosticSink sink, NativeAbi abi = NativeAbi.Win64,
        HelperSignatureLibrary? signatures = null, string? signatureUnityVersion = null, string? signatureArchitecture = null)
    {
        var sw = System.Diagnostics.Stopwatch.StartNew();
        var reader = sym.Registration.Reader;
        var exportNames = new Dictionary<ulong, string>();
        foreach (var (name, eva) in exports) exportNames.TryAdd(eva, name);
        var anchors = RuntimeHelperAnchors.Build(reader, exportNames.Select(e => (e.Value, e.Key)));
        var icfProfile = new IcfCrossCallerProfile();
        var stats = CallSiteScanner.Scan(sym, disasm, abi, icfProfile,
            abi == NativeAbi.Win64 ? new InternalCallSignatures(sym).Resolve : null);
        var map = new RuntimeHelperMap { Stats = stats, IcfProfile = icfProfile, _argDisassembler = disasm, _mapAbi = abi };
        var arrayLenOff = sym.Registration.Ptr == 8 ? MemoryResolver.ArrayLengthOffset64 : 0x0C;
        var arrayDataOff = sym.Registration.Ptr == 8 ? MemoryResolver.ArrayDataOffset64 : 0x10;
        var staticFieldsOff = MemoryResolver.StaticFieldsOffsetFor(sym.Registration.Ptr, sym.Metadata.Version.Major);
        var ifaceCountOff = sym.Registration.Ptr == 8 ? 0x12E : 0xB6;
        // Il2CppClass::element_class - the same offset MemoryResolver resolves to MarkerKind.ElementClass at lift time.
        var elementClassOff = sym.Registration.Ptr == 8 ? MemoryResolver.ElementClassOffset64 : (sym.Metadata.Version.Major < 21 ? 0x18 : 0x20);
        var vtableOff = sym.Registration.Ptr == 8
            ? (sym.Metadata.Version.Major >= 108 && !sym.HasTypeObjectField ? MemoryResolver.VTableOffset64V108 : MemoryResolver.VTableOffset64)
            : (sym.Metadata.Version.Major >= 29 ? 0xC0 : 0xB8);
        var initExcOff = vtableOff == 0x130 ? 0xD0 : 0xD8;
        var ifaceSlowLookups = new List<ulong>();

        // Classification reads the partially built map (a null-check gate
        // consults its trap target's kind; discovery's class-init gate
        // consults kinds discovery itself just assigned), so iteration order
        // is part of the result. Stats arrive in a concurrent dictionary
        // filled by a parallel scan: enumerate in address order so the
        // classification is a pure function of the binary, independent of
        // thread count and scan timing.
        var orderedStats = stats.OrderBy(kv => kv.Key).ToList();
        foreach (var (va, s) in orderedStats)
        {
            var impl = RuntimeHelperAnchors.ResolveImplementation(reader, va);
            if (abi == NativeAbi.Win64 && vtableOff == 0x138 && s.Sites >= 2
                && IsInterfaceInvokeDataLookup(reader.SliceMemory(impl, 0x89).Span))
                map._interfaceInvokeDataLookups.Add(va);
            if (abi == NativeAbi.Win64 && vtableOff == 0x138 && s.Sites >= 2
                && IsWin64ObjectAllocation(reader.SliceMemory(impl, Win64ObjectAllocation.Length).Span))
                map._provenObjectAllocators.Add(va);

            if (anchors.TryGetValue(impl, out var a) || anchors.TryGetValue(va, out a))
                map.Add(va, a.Kind, $"thunk chain reaches {a.Api} (impl 0x{impl - reader.ImageBase:X})", s.Sites);
            else if (abi == NativeAbi.Win64 && IsWin64InternalCallResolver(reader.SliceMemory(impl, 0x7B).Span))
                map.Add(va, RuntimeHelperKind.ResolveInternalCall, "matches the exported internal-call resolver body", s.Sites);
            else if (abi == NativeAbi.Win64 && IsWin64MemZeroThunk(reader, va, impl))
                map.Add(va, RuntimeHelperKind.MemZeroThunk, "moves byte count to r8, zeros edx and tail-calls memset", s.Sites);
            else if (abi == NativeAbi.Win64 && vtableOff == 0x138 && s.Sites >= 2
                     && IsInterfaceMethodInfoLookup(reader.SliceMemory(impl, 0xA4).Span))
                map.Add(va, RuntimeHelperKind.InterfaceMethodInfo,
                    "walks the interface offset table and returns the MethodInfo field on both lookup paths", s.Sites);
            else if (abi == NativeAbi.Win64 && ReferenceCompareExchangeBarrier(reader.SliceMemory(impl, 0x23).Span, impl) is { } barrier
                     && anchors.TryGetValue(RuntimeHelperAnchors.ResolveImplementation(reader, barrier), out var barrierAnchor)
                     && barrierAnchor.Kind == RuntimeHelperKind.WriteBarrier)
                map.Add(va, RuntimeHelperKind.ReferenceCompareExchange,
                    "locked compare-exchange on [rcx] with comparand from r8, followed by the anchored GC write barrier", s.Sites);
            else if (abi == NativeAbi.Win32 && s.Sites >= 2 && IsWin32CompareExchange(disasm, va))
                map.Add(va, RuntimeHelperKind.ReferenceCompareExchange,
                    "Win32 locked compare-exchange helper (lock cmpxchg [reg], reg)", s.Sites);
            else if (abi == NativeAbi.Win64 && IsPreservingStackProbe(reader.SliceMemory(impl, 0x51).Span))
                map.Add(va, RuntimeHelperKind.Win64StackProbe,
                    "Win64 stack probe reads RAX, probes from the TEB stack limit, and restores R10, R11 and RSP", s.Sites);
            else if (s.Sites >= 2 && IsStackProbe(disasm, va))
                map.Add(va, RuntimeHelperKind.ScopeCleanup, "reads the TEB stack limit (gs:[10] / __alloca_probe) to probe guard pages before a dynamic stack allocation", s.Sites);
            else if (s.Sites >= 2 && Ratio(s.RaxUsedAfter, s) < 0.1 && IsArrayStoreCheck(disasm, va, elementClassOff))
                map.Add(va, RuntimeHelperKind.ArrayStoreCheck,
                    $"null-checked IsInst of the stored value against [arr->klass+0x{elementClassOff:X}] (element_class), raising when it fails; writes nothing", s.Sites);
            else if (Agrees(s.WriteBarrierShape, s, 0.5) && s.FollowedByInt3 == 0)
                map.Add(va, RuntimeHelperKind.WriteBarrier, $"{s.WriteBarrierShape}/{s.Sites} sites: store [B+D] then lea rcx,[B+D]", s.Sites);
            else if (abi == NativeAbi.SysV && s.FollowedByInt3 == 0 && IsSysVBoehmWriteBarrier(disasm, impl))
                map.Add(va, RuntimeHelperKind.WriteBarrier, "SysV Boehm incremental GC card-marking write barrier", s.Sites);
            else if (abi == NativeAbi.SysV && s.Sites >= 2 && s.RaxUsedAfter == 0 && IsSysVNoReturnThunk(disasm, impl))
                map.Add(va, RuntimeHelperKind.ThrowHelper, "SysV push-rax noreturn call thunk", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.Sites >= 2 && s.FollowedByInt3 == 0
                     && IsStaticFieldsLoadInstructions(disasm.Disassemble(va, 0x20).Instructions, staticFieldsOff, abi))
                map.Add(va, RuntimeHelperKind.StaticFieldsLoad,
                    abi == NativeAbi.SysV
                        ? "mov rax,[rdi+static_fields]; ret — returns the klass's static-fields block"
                        : "mov rax,[rcx+static_fields]; ret — returns the klass's static-fields block", s.Sites);
            else if (s.Sites >= 2 && ((Ratio(s.RcxLeaUsage, s) >= 0.8 && (s.Sites >= 10 || s.FollowedByInitFlagWrite > 0 || s.RaxUsedAfter == 0))
                || (s.FollowedByInitFlagWrite >= 2 && Ratio(s.FollowedByInitFlagWrite, s) >= 0.8 && s.RaxUsedAfter == 0)))
                map.Add(va, RuntimeHelperKind.MetadataInit, $"{s.RcxLeaUsage}/{s.Sites} sites: lea rcx,[metadata usage] (init-flag writes {s.FollowedByInitFlagWrite})", s.Sites);
            else if (s.Sites >= 2 && Ratio(s.FollowedByTrap, s) >= 0.8 && Ratio(s.RaxUsedAfter, s) < 0.1)
                map.Add(va, Ratio(s.RcxSetJustBefore, s) >= 0.5 ? RuntimeHelperKind.Raise : RuntimeHelperKind.ThrowHelper,
                    $"{s.FollowedByTrap}/{s.Sites} sites end in int3/another trap call (no return), rcx set before {s.RcxSetJustBefore}/{s.Sites}", s.Sites);
            else if (s.Sites >= 2 && Ratio(s.FollowedByIndirectCallAtRax, s) >= 0.5)
                map.Add(va, RuntimeHelperKind.InterfaceLookup, $"{s.FollowedByIndirectCallAtRax}/{s.Sites} sites followed by call [rax]", s.Sites);
            else if (abi == NativeAbi.Win64 && s.FollowedByInt3 == 0
                     && IsWin64ByteArrayStore(reader, va, arrayLenOff, arrayDataOff, exportNames))
                map.Add(va, RuntimeHelperKind.ArrayElementStoreByte,
                    "single byte store with unsigned length check and anchored IndexOutOfRangeException path", s.Sites);
            else if (s.Sites >= 2 && s.FollowedByInt3 == 0
                     && (abi == Lifting.NativeAbi.Win32
                         ? IsArrayElementStore(disasm, va, arrayLenOff, arrayDataOff)
                         : IsArrayElementStoreSysV(disasm, va, arrayLenOff, arrayDataOff)))
                map.Add(va, RuntimeHelperKind.ArrayElementStore,
                    abi == Lifting.NativeAbi.Win32
                        ? $"bounds-checked [ecx+0x{arrayLenOff:X}] array element store (ret 8)"
                        : $"bounds-checked [rcx+0x{arrayLenOff:X}] array element store with write barrier tail jump", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.Sites >= 2 && s.FollowedByInt3 == 0
                     && IsVirtOrFixedSlotTailCall(disasm, va, vtableOff, abi, out var fixedSlot))
            {
                map.Add(va, RuntimeHelperKind.VirtSlotTailCall,
                    $"{abi} virtual-slot tail thunk (slot arg or fixed slot); tail-jumps through klass vtable invoke data", s.Sites);
                if (fixedSlot >= 0) map._fixedVirtSlots[va] = fixedSlot;
            }
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.Sites >= 2 && s.FollowedByInt3 == 0
                     && IsArrayElementStoreInstructions(disasm.Disassemble(va, 0x100).Instructions, arrayLenOff, arrayDataOff, abi))
                map.Add(va, RuntimeHelperKind.ArrayElementStore,
                    $"{abi} bounds-checked [reg+0x{arrayLenOff:X}] array element store (any width, optional write barrier)", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.FollowedByInt3 == 0
                     && IsArray2DElementLoadInstructions(disasm.Disassemble(va, 0x60).Instructions, arrayDataOff, abi))
                map.Add(va, RuntimeHelperKind.Array2DElementLoad,
                    $"{abi} bounds-checked 2D reference-array element load (arr[i, j])", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.FollowedByInt3 == 0
                     && IsArray2DElementStoreInstructions(disasm.Disassemble(va, 0x100).Instructions, arrayDataOff, abi))
                map.Add(va, RuntimeHelperKind.Array2DElementStore,
                    $"{abi} bounds-checked 2D reference-array element store (arr[i, j] = val, optional write barrier)", s.Sites);
            else if (abi == Lifting.NativeAbi.Win32 && s.Sites >= 2 && s.FollowedByInt3 == 0 && IsVirtSlotCall(disasm, va, vtableOff))
                map.Add(va, RuntimeHelperKind.VirtSlotCall, $"Win32 virtual slot invoker (+0x{vtableOff:X})", s.Sites);
            else if (abi == Lifting.NativeAbi.Win32 && s.Sites >= 2 && s.FollowedByInt3 == 0 && IsIfaceSlotCall(disasm, va, ifaceCountOff, out var slowLookup))
            {
                map.Add(va, RuntimeHelperKind.IfaceSlotCall, $"Win32 interface slot invoker (0x{ifaceCountOff:X})", s.Sites);
                if (slowLookup != 0) ifaceSlowLookups.Add(slowLookup);
            }
            else if (s.Sites >= 2 && (Ratio(s.RcxLeaStack, s) >= 0.8 || abi == Lifting.NativeAbi.Win32) && Ratio(s.RaxUsedAfter, s) < 0.3 && s.FollowedByInt3 == 0 && IsScopeGuardDestructor(disasm, va, ifaceCountOff))
                map.Add(va, RuntimeHelperKind.ScopeCleanup, $"{s.RcxLeaStack}/{s.Sites} sites pass lea rcx,[rsp+d] to scope-guard destructor", s.Sites);
            else if (Agrees(s.RdxFromTypeInfo, s, 0.25) && Ratio(s.RaxUsedAfter, s) >= 0.8 && s.FollowedByInt3 == 0 && IsInstHelper(disasm, va))
                map.Add(va, RuntimeHelperKind.IsInst,
                    $"{s.RdxFromTypeInfo}/{s.Sites} sites pass a TypeInfo in rdx; body tests the object, reads [object] for its class and returns the object or null (failing yields null, so this is isinst, not castclass)", s.Sites);
            else if (abi == NativeAbi.SysV && s.Sites >= 2 && s.FollowedByInt3 == 0 && IsSysVIsInst(disasm, va))
                map.Add(va, RuntimeHelperKind.IsInst,
                    "SysV isinst helper (optional fs:0x28 stack-canary trampoline; tests obj != null, assigns klass/target, cmovne obj)", s.Sites);
            else if (abi == NativeAbi.SysV && s.Sites >= 2 && s.FollowedByInt3 == 0 && IsSysVClassInit(disasm, va, initExcOff))
                map.Add(va, RuntimeHelperKind.ClassInit,
                    $"SysV ClassInit helper (checks [klass+0x{initExcOff:X}] initializationExceptionGCHandle and returns klass)", s.Sites);
            else if (abi == Lifting.NativeAbi.Win64 && s.Sites >= 2
                     && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_CAST_DEPTH") != "1"
                     && IsCastClassWithDepthInstructions(disasm.Disassemble(va, 0x200).Instructions))
                map.Add(va, RuntimeHelperKind.Cast,
                    "castclass(obj, klass, depth) body: reads [obj] klass, zero-extends r8w depth, assignability call, slow-path flag/cached-pointer gate, throw tail, no null return, no non-frame stores", s.Sites);
            else if (abi == Lifting.NativeAbi.Win64 && s.Sites >= 2
                     && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_CLASSINIT_RETURNS") != "1"
                     && IsClassInitReturnsKlassInstructions(disasm.Disassemble(va, 0x100).Instructions))
            {
                map.Add(va, RuntimeHelperKind.ClassInit,
                    "class-init body returns the saved klass after the initialiser call, throwing only when the cctor-exception slot is set; no non-frame stores", s.Sites);
                map._classInitReturnsKlass.Add(va);
            }
            else if (abi == Lifting.NativeAbi.Win64 && s.Sites >= 2
                     && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_STRUCT_COPY") != "1"
                     && IsStructCopyBySizeInstructions(disasm.Disassemble(va, 0xA00).Instructions))
                map.Add(va, RuntimeHelperKind.StructCopy,
                    "bounded struct copy by size (memcpy shape): dst returned in rax, size dispatched at 15 through a jump table, scalar accesses in [src/dst+0..15], large-size path only through vector registers on dst/src cursors, no calls", s.Sites);
            else if (abi == Lifting.NativeAbi.Win32 && s.Sites >= 2 && IsWin32CastClass(disasm, va))
                map.Add(va, RuntimeHelperKind.Cast,
                    $"Win32 castclass helper (null-checked typeHierarchyDepth/typeHierarchy walk; {s.RdxFromTypeInfo}/{s.Sites} TypeInfo)", s.Sites);
            // Win32/64 interface tail dispatch. The ABI-specific Win32 slot/cast helpers above
            // run first so a returning invoker is classified by its own shape; a true tail helper
            // (no return, indirect branch through the invoke data) lands here.
            else if ((abi is Lifting.NativeAbi.Win64 or Lifting.NativeAbi.Win32)
                     && s.Sites >= 2 && IsIfaceTailDispatch(disasm, va, ifaceCountOff))
                map.Add(va, RuntimeHelperKind.IfaceSlotTailCall,
                    $"{s.RdxFromTypeInfo}/{s.Sites} sites pass a TypeInfo, body scans [klass+0x{ifaceCountOff:X}] and tail-jumps through the invoke data", s.Sites);
            else if (Agrees(s.RdxFromTypeInfo, s, abi == Lifting.NativeAbi.Win32 ? 0.3 : 0.4) && Ratio(s.RaxUsedAfter, s) >= 0.8 && s.FollowedByInt3 == 0)
                map.Add(va, RuntimeHelperKind.Cast, $"{s.RdxFromTypeInfo}/{s.Sites} sites pass a TypeInfo in rdx, result used {s.RaxUsedAfter}/{s.Sites}", s.Sites);
            else if (abi is Lifting.NativeAbi.SysV or Lifting.NativeAbi.Win32 && Agrees(s.RcxFromTypeInfo, s, 0.4) && Ratio(s.RaxUsedAfter, s) >= 0.8 && Ratio(s.RdxFromTypeInfo, s) < 0.1)
                // Clang/ELF and Win32: the codegen allocator is not reached through the exported il2cpp_object_new thunk chain.
                map.Add(va, RuntimeHelperKind.ObjectNew, $"{s.RcxFromTypeInfo}/{s.Sites} sites pass a TypeInfo as the only argument, result used {s.RaxUsedAfter}/{s.Sites}", s.Sites);
            else if ((s.Sites >= 10 || (abi == Lifting.NativeAbi.Win32 && s.Sites >= 2 && EndsInInt3Trap(disasm, va)))
                && Ratio(s.RaxUsedAfter, s) < 0.1 && NeverReturns(disasm, va))
                map.Add(va, Ratio(s.RcxSetJustBefore, s) >= 0.5 ? RuntimeHelperKind.Raise : RuntimeHelperKind.ThrowHelper,
                    $"body has no return path (no ret / indirect tail jump); result unused at {s.Sites - s.RaxUsedAfter}/{s.Sites} sites", s.Sites);
            else if (Agrees(s.MemZeroShape, s, 0.5) && s.FollowedByInt3 == 0)
                map.Add(va, RuntimeHelperKind.MemZero, $"{s.MemZeroShape}/{s.Sites} sites: memset(stack_dst, 0, size)", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.Sites >= 2 && IsNullCheckGate(disasm, va, map, abi))
                map.Add(va, RuntimeHelperKind.NullCheck,
                    abi == NativeAbi.SysV
                        ? "test rdi,rdi; je no-return trap; ret — conditional null check, checked value preserved"
                        : "test rcx,rcx; je no-return trap; ret — conditional null check, checked value preserved", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.Sites >= 2 && s.FollowedByInt3 == 0
                     && IsCheckedAddInstructions(disasm.Disassemble(va, 0x10).Instructions, abi))
                map.Add(va, RuntimeHelperKind.CheckedAdd,
                    abi == NativeAbi.SysV ? "lea eax,[rdi+rsi]; ret — 32-bit add thunk" : "lea eax,[rcx+rdx]; ret — 32-bit add thunk", s.Sites);
            else if (abi is NativeAbi.Win64 or NativeAbi.SysV && s.Sites >= 2
                     && IsCheckedSubtractInstructions(disasm.Disassemble(va, 0x10).Instructions, abi, out var subWidth))
                map.Add(va, subWidth == 8 ? RuntimeHelperKind.CheckedSubtract64 : RuntimeHelperKind.CheckedSubtract,
                    $"sub arg0,arg1; mov rax,arg0; ret — {subWidth * 8}-bit subtract thunk", s.Sites);
            else if (abi == NativeAbi.Win64 && s.Sites >= 2
                     && IsInterlockedIntegerInstructions(disasm.Disassemble(va, 0x20).Instructions, out var atomicOp, out var atomicWidth))
            {
                map.Add(va, RuntimeHelperKind.InterlockedInteger,
                    $"exact locked body for Interlocked.{atomicOp} on a {atomicWidth * 8}-bit integer", s.Sites);
                map._interlockedInteger[va] = (atomicOp, atomicWidth);
            }
            else if (s.Sites >= 2 && s.FollowedByInt3 == 0 && Ratio(s.RaxUsedAfter + s.ResultDerefAfter, s) >= 0.5 && IsArrayElementAddress(disasm, va, arrayLenOff))
                map.Add(va, RuntimeHelperKind.ArrayElementAddress, $"bounds-checked [reg+0x{arrayLenOff:X}] array element address", s.Sites);
            else if (s.Sites >= 2 && s.FollowedByInt3 == 0 && IsArrayElementCopy(disasm, va, arrayLenOff, arrayDataOff))
                map.Add(va, RuntimeHelperKind.ArrayElementCopy, $"bounds-checked [reg+0x{arrayLenOff:X}] array element copy", s.Sites);
            if (exportNames.TryGetValue(va, out var api)) map.ExportNames[va] = api;
        }

        foreach (var slowVa in ifaceSlowLookups.Distinct())
            if (!map._byVa.ContainsKey(slowVa))
                map.Add(slowVa, RuntimeHelperKind.InterfaceLookup, "slow-path lookup called by InterfaceSlotCall invoker", stats.GetValueOrDefault(slowVa)?.Sites ?? 0);

        if (abi == NativeAbi.Win64)
        {
            foreach (var (va, s) in orderedStats)
            {
                if (map.KindOf(va) is not (RuntimeHelperKind.IfaceSlotTailCall or RuntimeHelperKind.Cast)
                    || !Agrees(s.RdxFromTypeInfo, s, 0.5))
                    continue;
                var instructions = disasm.Disassemble(va, 0x180).Instructions;
                if (ProveInterfaceTailArity(instructions, ifaceCountOff, vtableOff) is >= 0 and var arity)
                    map._interfaceTailArities.Add(va, arity);
            }
        }

        // Exception factories: result feeds a Raise call at most sites.
        foreach (var (va, s) in orderedStats)
        {
            if (map._byVa.ContainsKey(va) || s.Sites < 2) continue;
            var toRaise = s.NextCalls.Where(n => map.KindOf(n.Key) == RuntimeHelperKind.Raise).Sum(n => n.Value);
            if (toRaise >= 0.8 * s.Sites) map.Add(va, RuntimeHelperKind.ExceptionFactory, $"{toRaise}/{s.Sites} sites pass the result to raise_exception", s.Sites);
        }

        // Role-discovery pass: score every target from call-site
        // statistics plus bounded body facts. Targets the classification chain already proved
        // keep that identity (its exact body proofs are signals the scorer does not model);
        // unclassified targets are assigned only when the scorer clears its threshold and
        // ambiguity margin, otherwise they decline with a reason code in the record.
        foreach (var (va, s) in orderedStats)
        {
            var impl = RuntimeHelperAnchors.ResolveImplementation(reader, va);
            var anchor = anchors.TryGetValue(impl, out var a) || anchors.TryGetValue(va, out a) ? a : default;
            var known = map.KindOf(va);
            var facts = new HelperBodyFacts(
                AnchorRole: anchor.Kind,
                AnchorApi: anchor.Api,
                IsInstBody: known == RuntimeHelperKind.Unknown && abi == NativeAbi.Win64
                    && s.Sites >= 2 && s.RdxFromTypeInfo >= 2 && Ratio(s.RdxFromTypeInfo, s) >= 0.2
                    && Ratio(s.RaxUsedAfter, s) >= 0.8 && IsInstHelper(disasm, va),
                ClassInitGate: known == RuntimeHelperKind.Unknown && abi == NativeAbi.Win64
                    && s.Sites >= 2 && Ratio(s.RaxUsedAfter, s) < 0.1
                    && IsClassInitGate(disasm.Disassemble(va, 0x20).Instructions.Where(ins => ins.IP >= va).ToList(),
                        target => anchors.TryGetValue(RuntimeHelperAnchors.ResolveImplementation(reader, target), out var ta)
                            && ta.Kind == RuntimeHelperKind.ClassInit
                            || map.KindOf(target) == RuntimeHelperKind.ClassInit),
                NeverReturns: known == RuntimeHelperKind.Unknown && s.Sites >= 10
                    && Ratio(s.RaxUsedAfter, s) < 0.1 && Ratio(s.FollowedByTrap, s) < 0.8
                    && NeverReturns(disasm, va),
                NextCallRaiseRatio: s.Sites == 0 ? 0
                    : (double)s.NextCalls.Where(n => map.KindOf(n.Key) == RuntimeHelperKind.Raise).Sum(n => n.Value) / s.Sites);
            var scored = HelperDiscoveryScorer.Score(va, s, facts);
            if (known != RuntimeHelperKind.Unknown)
            {
                map._discovery[va] = scored with
                {
                    Status = HelperDiscoveryStatus.Identified,
                    Role = known,
                    Signals = [map._byVa[va].Evidence],
                };
            }
            else if (scored.Status == HelperDiscoveryStatus.Identified)
            {
                map.Add(va, scored.Role, $"role discovery: {scored.Describe()}", s.Sites);
                map._discovery[va] = scored;
            }
            else
            {
                map._discovery[va] = scored;
            }
        }

        // Direct use-pattern pass: guard-thrower and argument/result pattern evidence
        // gathered by the scanner. Each pattern conjoins two independent site facts;
        // acceptance is singleton with a multiplicative margin (metadata initializer
        // multi-accepts by purity, as variants coexist), and hard contradictions veto a
        // candidate before margin is even considered. Only targets earlier, more certain
        // stages left unknown are eligible, but a kind already named elsewhere does not
        // block a proven variant address. Identification is not emission: the emitter's
        // per-site proof obligations still decide what each call site becomes.
        if (abi == NativeAbi.Win64)
        {
            void AcceptPattern(ulong va, RuntimeHelperKind kind, string evidence, int sites)
            {
                map.Add(va, kind, evidence, sites);
                map._discovery[va] = new HelperDiscovery(
                    va, HelperDiscoveryStatus.Identified, kind,
                    HelperDiscoveryScorer.IdentifyThreshold, HelperDiscoveryScorer.AmbiguityMargin,
                    sites, [evidence], []);
            }

            void PatternSingleton(RuntimeHelperKind kind, string label,
                Func<CallSiteStats, int> evidenceOf, Func<CallSiteStats, bool> vetoed,
                int minEvidence, double margin)
            {
                var candidates = orderedStats
                    .Where(kv => map.KindOf(kv.Key) == RuntimeHelperKind.Unknown && !vetoed(kv.Value))
                    .Select(kv => (kv.Key, Evidence: evidenceOf(kv.Value)))
                    .ToList();
                if (UsePatternRules.SingletonWinner(candidates, minEvidence, margin) is not { } winner)
                    return;
                var s = stats[winner];
                var runnerUp = candidates.Where(c => c.Key != winner)
                    .Select(c => c.Evidence).DefaultIfEmpty(0).Max();
                AcceptPattern(winner, kind,
                    $"use pattern: {label} at {evidenceOf(s)}/{s.Sites} sites (runner-up {runnerUp})",
                    s.Sites);
            }

            // Allocator: type-info slot content in arg0, result constructed by a
            // constructor of that same class. A trap-followed site, an unused result, a
            // type-info second argument (cast/box shape), or guard-trap evidence
            // contradicts allocation and vetoes the candidate.
            PatternSingleton(RuntimeHelperKind.ObjectNew,
                "type-info arg0 constructed by same-class constructor",
                s => s.AllocatorPattern,
                s => s.FollowedByInt3 > 0 || Ratio(s.RaxUsedAfter, s) < 0.8
                    || Ratio(s.RdxFromTypeInfo, s) >= 0.1
                    || s.GuardNullThrow + s.GuardBoundsThrow > 0,
                minEvidence: 10, margin: 3);

            // Internal-call resolver: member-name string resolving to an internal-call
            // method, result tested or cached. The purity floor separates it from a
            // reporter receiving the same string but returning nothing: incidental
            // result tests after such a call are rare, never half its sites.
            PatternSingleton(RuntimeHelperKind.ResolveInternalCall,
                "member-name arg0 resolving to an internal-call method, result tested or cached",
                s => s.IcallResolverPattern,
                s => s.FollowedByInt3 > 0 || Ratio(s.RaxUsedAfter, s) < 0.8
                    || s.IcallResolverPattern < 0.5 * s.Sites
                    || s.GuardNullThrow + s.GuardBoundsThrow > 0,
                minEvidence: 10, margin: 3);

            // Metadata initializer variants: arg0 is a metadata slot address at >=90% of
            // sites. Several variants may coexist, so every pure candidate is accepted;
            // trap-followed, allocator, resolver, or guard evidence contradicts it.
            foreach (var (va, s) in orderedStats)
            {
                if (map.KindOf(va) != RuntimeHelperKind.Unknown) continue;
                if (!UsePatternRules.MetadataInitializerAccepted(s.SlotAddressArg, s.Sites)) continue;
                if (s.FollowedByInt3 > 0 || s.AllocatorPattern > 0 || s.IcallResolverPattern > 0
                    || s.GuardNullThrow + s.GuardBoundsThrow > 0) continue;
                AcceptPattern(va, RuntimeHelperKind.MetadataInit,
                    $"use pattern: metadata slot address arg0 at {s.SlotAddressArg}/{s.Sites} sites",
                    s.Sites);
            }

            // Guard throwers: a failed check branches to call+trap. Acceptance needs
            // >=50 guard sites, >=4x the runner-up, and guard sites at >=75% of all
            // calls — a function doing other work too is not the thrower. A used result
            // or a freshly set arg0 (raise shape) vetoes.
            foreach (var (label, evidenceOf) in new (string, Func<CallSiteStats, int>)[]
            {
                ("null-check guard to call+trap", s => s.GuardNullThrow),
                ("bounds-check guard to call+trap", s => s.GuardBoundsThrow),
            })
            {
                var before = map._byVa.Count;
                PatternSingleton(RuntimeHelperKind.ThrowHelper, label, evidenceOf,
                    s => evidenceOf(s) < 0.75 * s.Sites
                        || Ratio(s.RaxUsedAfter, s) >= 0.1
                        || Ratio(s.RcxSetJustBefore, s) >= 0.5
                        || s.AllocatorPattern > 0 || s.IcallResolverPattern > 0,
                    minEvidence: 50, margin: 4);
                if (map._byVa.Count == before) continue;
                // Pure jump aliases of the accepted thrower are the same helper: the
                // jump preserves every register and the target never returns.
                var winner = map._byVa.Values
                    .Where(h => h.Kind == RuntimeHelperKind.ThrowHelper
                        && h.Evidence.Contains(label, StringComparison.Ordinal))
                    .OrderByDescending(h => h.CallSites).First().Va;
                var winnerImpl = RuntimeHelperAnchors.ResolveImplementation(reader, winner);
                foreach (var (va, s) in orderedStats)
                {
                    if (map.KindOf(va) != RuntimeHelperKind.Unknown) continue;
                    var first = disasm.Disassemble(va, 0x10).Instructions;
                    if (first.Count == 0 || first[0].IP != va
                        || first[0].Mnemonic != Mnemonic.Jmp
                        || first[0].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                        || first[0].NearBranchTarget != winner
                            && first[0].NearBranchTarget != winnerImpl)
                        continue;
                    AcceptPattern(va, RuntimeHelperKind.ThrowHelper,
                        $"use pattern: jump alias of the {label} thrower", s.Sites);
                }
            }

            // Pattern leaders over all targets, identified or not: the cross-check that
            // each pattern's strongest carrier is the kind it names.
            string Leader(string label, Func<CallSiteStats, int> evidenceOf)
            {
                var top = orderedStats.OrderByDescending(kv => evidenceOf(kv.Value))
                    .ThenBy(kv => kv.Key).FirstOrDefault();
                return top.Value is null || evidenceOf(top.Value) == 0
                    ? $"{label} none"
                    : $"{label} sub_{top.Key - reader.ImageBase:X} {map.KindOf(top.Key)} {evidenceOf(top.Value)}/{top.Value.Sites}";
            }
            sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RuntimeHelperIdentified,
                "Use-pattern leaders: " + string.Join("; ",
                    Leader("guard-null", s => s.GuardNullThrow),
                    Leader("guard-bounds", s => s.GuardBoundsThrow),
                    Leader("allocator", s => s.AllocatorPattern),
                    Leader("icall-resolver", s => s.IcallResolverPattern),
                    Leader("slot-address", s => s.SlotAddressArg)));
        }

        // Kind-first singleton pass: for kinds still unnamed, ask which single unknown
        // target is used exactly like that kind. A rule fires only when one candidate
        // clears the trait conjunction and has at least 4x the sites of the runner-up
        // satisfying the same conjunction (two independent trait families plus
        // contradiction vetoes); anything else stays declined. Earlier, more certain
        // identifications are never revisited.
        if (abi == NativeAbi.Win64)
        {
            void Singleton(RuntimeHelperKind kind, Func<ulong, CallSiteStats, string?> evidence, bool allowNamedKind = false)
            {
                if (!allowNamedKind && map._byVa.Values.Any(h => h.Kind == kind)) return;
                var candidates = stats
                    .Where(kv => map.KindOf(kv.Key) == RuntimeHelperKind.Unknown)
                    .Select(kv => (kv.Key, kv.Value, Evidence: evidence(kv.Key, kv.Value)))
                    .Where(c => c.Evidence is not null)
                    .OrderByDescending(c => c.Value.Sites)
                    .ToList();
                if (candidates.Count == 0) return;
                var best = candidates[0];
                if (candidates.Count > 1 && best.Value.Sites < 4L * candidates[1].Value.Sites) return;
                map.Add(best.Key, kind, best.Evidence!, best.Value.Sites);
                map._discovery[best.Key] = new HelperDiscovery(
                    best.Key, HelperDiscoveryStatus.Identified, kind,
                    HelperDiscoveryScorer.IdentifyThreshold, HelperDiscoveryScorer.AmbiguityMargin,
                    best.Value.Sites, [best.Evidence!], []);
            }

            // memset(dst, 0, size): constant-zero byte argument and constant size at
            // most sites, result essentially unused, no trap-followed sites. A copy
            // helper (memcpy/memmove) takes a source pointer in the second argument,
            // never a constant zero, so the conjunction separates the pair.
            Singleton(RuntimeHelperKind.MemZero, (va, s) =>
                s.Sites >= 40 && Ratio(s.RdxConstZero, s) >= 0.8
                    && (Ratio(s.R8Const, s) >= 0.2 || Ratio(s.RcxLeaStackWindow, s) >= 0.5)
                    && Ratio(s.RaxUsedAfter, s) < 0.1 && s.FollowedByInt3 == 0
                    && IsMemsetBroadcastBody(
                        disasm.Disassemble(RuntimeHelperAnchors.ResolveImplementation(reader, va), 0x60).Instructions)
                    ? $"trait singleton: const-zero byte {s.RdxConstZero}/{s.Sites}, const size {s.R8Const}/{s.Sites}, result unused {s.Sites - s.RaxUsedAfter}/{s.Sites}"
                    : null);

            // Full memory barrier: exact locked-or-on-stack body (through any thunk
            // chain) plus result-unused purity at scale.
            Singleton(RuntimeHelperKind.MemoryBarrier, (va, s) =>
                s.Sites >= 40 && Ratio(s.RaxUsedAfter, s) < 0.1 && s.FollowedByInt3 == 0
                    && IsMemoryBarrierInstructions(
                        disasm.Disassemble(RuntimeHelperAnchors.ResolveImplementation(reader, va), 0x20).Instructions)
                    ? $"trait singleton: locked-or stack barrier body, result unused {s.Sites - s.RaxUsedAfter}/{s.Sites}"
                    : null);

            // Null-returning wrapper around the anchored string allocation: the body
            // itself proves null-in/null-out plus tail jump to the proven impl.
            Singleton(RuntimeHelperKind.StringNew, (va, s) =>
                s.Sites >= 10 && Ratio(s.RaxUsedAfter, s) >= 0.8 && s.FollowedByInt3 == 0
                    && IsNullWrapperInstructions(
                        disasm.Disassemble(RuntimeHelperAnchors.ResolveImplementation(reader, va), 0x30).Instructions,
                        target => anchors.TryGetValue(
                            RuntimeHelperAnchors.ResolveImplementation(reader, target), out var ta)
                            && ta.Kind == RuntimeHelperKind.StringNew)
                    ? $"trait singleton: null-check wrapper tail-jumping to the anchored string allocation, result used {s.RaxUsedAfter}/{s.Sites}"
                    : null, allowNamedKind: true);
        }

        // Signature pass: a user-generated library is an
        // accelerator over discovery, never a substitute for it. Only targets role
        // discovery left unknown are checked; an exact normalized-pattern match for
        // exactly one role identifies, two or more roles decline as ambiguous, and
        // call-site semantics still go through the emitter's proof obligations.
        // Version/architecture keying is exact here: closest-version fallback is a
        // caller decision (the caller passes that version explicitly), never silent.
        if (signatures is { Entries.Count: > 0 })
        {
            var fingerprints = HelperSignatureLibrary.FingerprintResolver(disasm);
            foreach (var (va, s) in orderedStats)
            {
                if (map.KindOf(va) != RuntimeHelperKind.Unknown) continue;
                var fn = disasm.Disassemble(va, 0x4000);
                if (fn.StartVa != va || fn.Truncated || fn.Instructions.Count == 0)
                {
                    map.SignatureNoMatch++;
                    continue;
                }
                var match = signatures.Match(
                    fn.Instructions, signatureUnityVersion, signatureArchitecture, map.KindOf, fingerprints);
                switch (match.Status)
                {
                    case HelperSignatureMatchStatus.Matched:
                        map.SignatureIdentified++;
                        map._signatureIdentifiedByRole[match.Role] =
                            map._signatureIdentifiedByRole.GetValueOrDefault(match.Role) + 1;
                        var evidence =
                            $"signature: exact normalized body pattern for {match.Role} " +
                            $"(Unity {signatureUnityVersion ?? "any"} / {signatureArchitecture ?? "any"}, user-generated library)";
                        map.Add(va, match.Role, evidence, s.Sites);
                        map._discovery[va] = new HelperDiscovery(
                            va, HelperDiscoveryStatus.Identified, match.Role,
                            HelperDiscoveryScorer.IdentifyThreshold, HelperDiscoveryScorer.AmbiguityMargin,
                            s.Sites, [evidence], []);
                        break;
                    case HelperSignatureMatchStatus.Ambiguous:
                        map.SignatureAmbiguous++;
                        break;
                    default:
                        map.SignatureNoMatch++;
                        break;
                }
            }
            sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RuntimeHelperIdentified,
                $"Helper signatures: {map.SignatureIdentified} identified" +
                (map._signatureIdentifiedByRole.Count > 0
                    ? $" ({string.Join(", ", map._signatureIdentifiedByRole.OrderBy(kv => kv.Key).Select(kv => $"{kv.Key}x{kv.Value}"))})"
                    : "") +
                $", {map.SignatureAmbiguous} ambiguous (declined), " +
                $"{map.SignatureNoMatch} no match, from {signatures.Entries.Count} entries " +
                $"(Unity {signatureUnityVersion ?? "any"} / {signatureArchitecture ?? "any"})");
        }

        foreach (var h in map._byVa.Values.OrderByDescending(h => h.CallSites))
            sink.Debug(DiagnosticCategory.Registration, DiagnosticCodes.RuntimeHelperIdentified,
                $"sub_{h.Va - reader.ImageBase:X} = {h.Kind} ({h.CallSites} call sites; {h.Evidence})", new() { Rva = h.Va - reader.ImageBase });
        sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RuntimeHelperIdentified,
            $"Identified {map._byVa.Count} runtime helpers from {stats.Count:N0} non-metadata call targets in {sw.Elapsed.TotalSeconds:F1}s: " +
            string.Join(", ", map._byVa.Values.GroupBy(h => h.Kind).OrderBy(g => g.Key).Select(g => $"{g.Key}×{g.Count()}")));
        var identifiedSites = map._discovery.Values.Where(d => d.Status == HelperDiscoveryStatus.Identified).Sum(d => (long)d.CallSites);
        var totalSites = map._discovery.Values.Sum(d => (long)d.CallSites);
        sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RuntimeHelperIdentified,
            $"Helper discovery: {map._discovery.Values.Count(d => d.Status == HelperDiscoveryStatus.Identified)} identified, " +
            $"{map._discovery.Values.Count(d => d.Status == HelperDiscoveryStatus.Ambiguous)} ambiguous, " +
            $"{map._discovery.Values.Count(d => d.Status == HelperDiscoveryStatus.InsufficientEvidence)} insufficient-evidence; " +
            $"{identifiedSites:N0}/{totalSites:N0} call sites role-identified");
        return map;
    }

    private void Add(ulong va, RuntimeHelperKind kind, string evidence, int sites) => _byVa[va] = new RuntimeHelperInfo(va, kind, evidence, sites);

}
