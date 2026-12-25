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
public sealed class RuntimeHelperMap
{
    private readonly Dictionary<ulong, RuntimeHelperInfo> _byVa = [];
    private readonly Dictionary<ulong, int> _interfaceTailArities = [];
    private readonly Dictionary<ulong, int> _fixedVirtSlots = [];
    private readonly HashSet<ulong> _classInitReturnsKlass = [];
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

    /// <summary>Targets identified by an exact user-generated signature pattern (docs/helper-signatures.md).</summary>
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
        var stats = CallSiteScanner.Scan(sym, disasm, abi, icfProfile);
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

        foreach (var (va, s) in stats)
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
            else if (s.Sites >= 2 && s.FollowedByInt3 == 0 && Ratio(s.RaxUsedAfter, s) >= 0.5 && IsArrayElementAddress(disasm, va, arrayLenOff))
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
            foreach (var (va, s) in stats)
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
        foreach (var (va, s) in stats)
        {
            if (map._byVa.ContainsKey(va) || s.Sites < 2) continue;
            var toRaise = s.NextCalls.Where(n => map.KindOf(n.Key) == RuntimeHelperKind.Raise).Sum(n => n.Value);
            if (toRaise >= 0.8 * s.Sites) map.Add(va, RuntimeHelperKind.ExceptionFactory, $"{toRaise}/{s.Sites} sites pass the result to raise_exception", s.Sites);
        }

        // Role-discovery pass (docs/helper-discovery.md): score every target from call-site
        // statistics plus bounded body facts. Targets the classification chain already proved
        // keep that identity (its exact body proofs are signals the scorer does not model);
        // unclassified targets are assigned only when the scorer clears its threshold and
        // ambiguity margin, otherwise they decline with a reason code in the record.
        foreach (var (va, s) in stats)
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

        // Signature pass (docs/helper-signatures.md): a user-generated library is an
        // accelerator over discovery, never a substitute for it. Only targets role
        // discovery left unknown are checked; an exact normalized-pattern match for
        // exactly one role identifies, two or more roles decline as ambiguous, and
        // call-site semantics still go through the emitter's proof obligations.
        // Version/architecture keying is exact here: closest-version fallback is a
        // caller decision (the caller passes that version explicitly), never silent.
        if (signatures is { Entries.Count: > 0 })
        {
            var fingerprints = HelperSignatureLibrary.FingerprintResolver(disasm);
            foreach (var (va, s) in stats.OrderBy(kv => kv.Key))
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

    private static readonly byte[] Win64InternalCallResolver = Convert.FromHexString(
        "48895C2408488974241848897C2420554154415541564157488D6C24C94881EC90000000"
        + "488BD933C00F57C00F11450F4889451F4889452749C7C0FFFFFFFF9049FFC04238040175F7"
        + "488BD3488D4D0FE8000000004C8D450F488D55D7E8000000004C8B3D00000000"
        + "4C8B6D27488B7D0F488B75E7807E19007550");

    internal static bool IsWin64InternalCallResolver(ReadOnlySpan<byte> code)
    {
        // The resolver builds a native string from RCX and searches its internal-call table.
        // The two relative callees and the tree sentinel address vary across builds.
        var pattern = Win64InternalCallResolver.AsSpan();
        return code.Length >= pattern.Length
            && code[..0x51].SequenceEqual(pattern[..0x51])
            && code[0x55..0x5E].SequenceEqual(pattern[0x55..0x5E])
            && code[0x62..0x65].SequenceEqual(pattern[0x62..0x65])
            && code[0x69..pattern.Length].SequenceEqual(pattern[0x69..]);
    }

    /// <summary>
    /// Class-init gate: <c>cmp dword [rcx+disp],0; je &lt;class-init&gt;; ret</c> — the fast path
    /// returns when the klass initialised flag is set and branches to the anchored class-init
    /// implementation otherwise. The branch target must itself be proven class-init (anchor
    /// adjacency), so an unrelated flag gate is not classified. The flag offset is a parameter
    /// of the shape, not part of its identity.
    /// </summary>
    internal static bool IsClassInitGate(IReadOnlyList<Instruction> fn, Func<ulong, bool> isClassInitTarget)
    {
        var i = 0;
        if (i < fn.Count && fn[i].Mnemonic is Mnemonic.Sub or Mnemonic.Add && fn[i].Op0Register == Register.RSP) i++;
        if (i + 2 >= fn.Count) return false;
        var cmp = fn[i];
        if (cmp.Mnemonic != Mnemonic.Cmp || cmp.Op0Kind != OpKind.Memory
            || cmp.MemoryBase != Register.RCX || cmp.MemoryIndex != Register.None
            || cmp.MemorySize.GetSize() != 4
            || cmp.Op1Kind is not (OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32) || cmp.GetImmediate(1) != 0)
            return false;
        var je = fn[i + 1];
        if (je.Mnemonic != Mnemonic.Je || je.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
            return false;
        var j = i + 2;
        if (j < fn.Count && fn[j].Mnemonic is Mnemonic.Add or Mnemonic.Sub && fn[j].Op0Register == Register.RSP) j++;
        if (j >= fn.Count || fn[j].Mnemonic != Mnemonic.Ret) return false;
        return isClassInitTarget(je.NearBranchTarget);
    }

    /// <summary>
    /// Win64 null-check gate: the body tests its first argument, traps only on null, and returns otherwise,
    /// leaving the checked value in place. The trap target must itself be a no-return body in this build
    /// (follow a direct call there and require <see cref="NeverReturns"/>), so an unrelated conditional-return
    /// helper whose failure path returns normally is not classified.
    /// </summary>
    internal static bool IsWin64NullCheckGate(X64Disassembler disasm, ulong va, RuntimeHelperMap map) =>
        IsNullCheckGate(disasm, va, map, NativeAbi.Win64);

    internal static bool IsNullCheckGate(X64Disassembler disasm, ulong va, RuntimeHelperMap map, NativeAbi abi)
    {
        var fn = disasm.Disassemble(va, 0x40).Instructions;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        return IsNullCheckGateInstructions(fn, target => NeverReturns(disasm, target) || map.KindOf(target) is RuntimeHelperKind.ThrowHelper or RuntimeHelperKind.Raise, arg0);
    }

    internal static bool IsWin64NullCheckGateInstructions(IReadOnlyList<Instruction> fn, Func<ulong, bool> trapNeverReturns) =>
        IsNullCheckGateInstructions(fn, trapNeverReturns, Register.RCX);

    internal static bool IsNullCheckGateInstructions(IReadOnlyList<Instruction> fn, Func<ulong, bool> trapNeverReturns, Register arg0)
    {
        // Optional stack adjustment, then `test arg0, arg0` / `je <trap>` / optional stack restore / `ret`,
        // with the trap block right after the ret: `call <noreturn>; int3`.
        var i = 0;
        if (i < fn.Count && fn[i].Mnemonic is Mnemonic.Sub or Mnemonic.Add && fn[i].Op0Register == Register.RSP) i++;
        if (i >= fn.Count || fn[i] is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || fn[i].Op0Register != arg0 || fn[i].Op1Register != arg0) return false;
        i++;
        if (i >= fn.Count || fn[i].Mnemonic != Mnemonic.Je
            || fn[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) return false;
        var trapVa = fn[i].NearBranchTarget;
        i++;
        if (i < fn.Count && fn[i].Mnemonic is Mnemonic.Add or Mnemonic.Sub && fn[i].Op0Register == Register.RSP) i++;
        if (i >= fn.Count || fn[i].Mnemonic != Mnemonic.Ret) return false;
        i++;
        if (trapVa != (i < fn.Count ? fn[i].IP : 0)) return false;
        if (i >= fn.Count || fn[i].Mnemonic != Mnemonic.Call
            || fn[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) return false;
        return trapNeverReturns(fn[i].NearBranchTarget);
    }

    internal static bool IsWin64MemZeroThunk(VirtualReader reader, ulong thunkVa, ulong implVa)
    {
        if (!TryGetWin64MemZeroDirectTarget(reader.SliceMemory(thunkVa, 10).Span, thunkVa, out var directTarget))
            return false;
        if (directTarget != implVa && RuntimeHelperAnchors.ResolveImplementation(reader, directTarget) != implVa)
            return false;
        return IsWin64MemZeroTarget(reader.SliceMemory(implVa, 0x27).Span);
    }

    internal static bool IsWin64MemZeroThunk(ReadOnlySpan<byte> thunk, ReadOnlySpan<byte> target, ulong thunkVa, ulong targetVa) =>
        TryGetWin64MemZeroDirectTarget(thunk, thunkVa, out var directTarget)
        && directTarget == targetVa
        && IsWin64MemZeroTarget(target);

    private static bool TryGetWin64MemZeroDirectTarget(ReadOnlySpan<byte> thunk, ulong thunkVa, out ulong directTarget)
    {
        ReadOnlySpan<byte> wrapper = [0x4C, 0x8B, 0xC2, 0x33, 0xD2, 0xE9];
        if (thunk.Length >= 10 && thunk.StartsWith(wrapper))
        {
            directTarget = unchecked((ulong)((long)thunkVa + 10 + BinaryPrimitives.ReadInt32LittleEndian(thunk[6..])));
            return true;
        }
        directTarget = 0;
        return false;
    }

    private static bool IsWin64MemZeroTarget(ReadOnlySpan<byte> target)
    {
        ReadOnlySpan<byte> destination = [0x48, 0x8B, 0xC1, 0x4C, 0x8B, 0xC9, 0x4C, 0x8D, 0x15];
        ReadOnlySpan<byte> broadcast = [0x0F, 0xB6, 0xD2, 0x49, 0xBB, 1, 1, 1, 1, 1, 1, 1, 1,
            0x4C, 0x0F, 0xAF, 0xDA, 0x66, 0x49, 0x0F, 0x6E, 0xC3, 0x49, 0x83, 0xF8, 0x0F];
        return target.StartsWith(destination) && target.Length >= 13 && target[13..].StartsWith(broadcast);
    }

    // The allocation paths use the class's instance size, initialize its object header,
    // and join at the return of the new object. Only relative call and global operands vary.
    private static readonly byte[] Win64ObjectAllocation = Convert.FromHexString(
        "48895C2418574883EC30488BD9E80000000048837B6000740DF68335010000087404488B5B40F68335010000208B8BF8"
        + "000000755D33D2E80000000033D2488BF8488918488D48104889500881BBF800000080000000448B83F80000007328"
        + "4903C04C8BC04C2BC14983C00749C1E803483BC84C0F47C24D85C0743A49C1E003E800000000EB2F4983C0F0"
        + "E800000000EB2448837B0800740D488BD3E800000000488BF8EB18BA01000000E800000000488BF8488918"
        + "F048FF0500000000F6833601000002741E488D442440488BCF4C8D4C24484889442420488D1500000000"
        + "E800000000F6050000000080740B488BD3488BCFE800000000488BCBE800000000488B5C2450488BC74883C4305FC3");

    internal static bool IsWin64ObjectAllocation(ReadOnlySpan<byte> code)
    {
        if (code.Length < Win64ObjectAllocation.Length) return false;
        ReadOnlySpan<int> displacements = [0xE, 0x38, 0x81, 0x8C, 0x9D, 0xAC, 0xBA, 0xDC, 0xE1, 0xE7, 0xF5, 0xFD];
        var start = 0;
        foreach (var displacement in displacements)
        {
            if (!code[start..displacement].SequenceEqual(Win64ObjectAllocation.AsSpan(start, displacement - start)))
                return false;
            start = displacement + sizeof(int);
        }
        return code[start..Win64ObjectAllocation.Length].SequenceEqual(Win64ObjectAllocation.AsSpan(start));
    }

    internal static bool IsInterfaceInvokeDataLookup(ReadOnlySpan<byte> code)
    {
        // (object, interface, uint16 slot). Both successful paths leave the invoke-data
        // pointer in RAX. The fallback reads its MethodInfo for class initialization.
        // Match the whole wrapper, with only the four relative call operands variable.
        ReadOnlySpan<byte> classLookup = [
            0x48, 0x89, 0x5C, 0x24, 8, 0x48, 0x89, 0x6C, 0x24, 0x10, 0x48, 0x89, 0x74, 0x24, 0x18,
            0x57, 0x48, 0x83, 0xEC, 0x20, 0x48, 0x8B, 0x39, 0x48, 0x8B, 0xD9, 0x48, 0x8B, 0xCF,
            0x41, 0x0F, 0xB7, 0xF0, 0x48, 0x8B, 0xEA, 0xE8];
        ReadOnlySpan<byte> objectLookup = [
            0x48, 0x85, 0xC0, 0x75, 0x36, 0xF6, 0x87, 0x36, 1, 0, 0, 0x10, 0x74, 0x42,
            0x48, 0x39, 0x43, 0x10, 0x74, 0x3C, 0x44, 0x0F, 0xB7, 0xC6, 0x48, 0x8B, 0xD5, 0x48, 0x8B, 0xCB, 0xE8];
        ReadOnlySpan<byte> initializeClass = [
            0x48, 0x8B, 0xD8, 0x48, 0x85, 0xC0, 0x74, 0x25, 0x48, 0x8B, 0x48, 8, 0x48, 0x8B, 0x49, 0x20, 0xE8];
        ReadOnlySpan<byte> returnOrThrow = [
            0x48, 0x8B, 0xC3, 0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48, 0x8B, 0x6C, 0x24, 0x38, 0x48, 0x8B,
            0x74, 0x24, 0x40, 0x48, 0x83, 0xC4, 0x20, 0x5F, 0xC3, 0x44, 0x0F, 0xB7, 0xC6, 0x48, 0x8B,
            0xD5, 0x48, 0x8B, 0xCF, 0xE8];

        var objectOffset = classLookup.Length + sizeof(int);
        var initOffset = objectOffset + objectLookup.Length + sizeof(int);
        var returnOffset = initOffset + initializeClass.Length + sizeof(int);
        var trapOffset = returnOffset + returnOrThrow.Length + sizeof(int);
        return code.Length > trapOffset && code.StartsWith(classLookup)
            && code[objectOffset..].StartsWith(objectLookup)
            && code[initOffset..].StartsWith(initializeClass)
            && code[returnOffset..].StartsWith(returnOrThrow)
            && code[trapOffset] == 0xCC;
    }

    internal static bool IsInterfaceMethodInfoLookup(ReadOnlySpan<byte> code)
    {
        // Win64 implementation of (obj, uint16 slot, iface). Match the full body, allowing the two
        // relative call displacements to vary. Returning [invokeData + 8] differs from returning the
        // record itself or its first field (the code pointer).
        ReadOnlySpan<byte> search = [
            0x40, 0x57, 0x48, 0x83, 0xEC, 0x20, 0x4D, 0x8B, 0xD0, 0x0F, 0xB7, 0xFA, 0x4C, 0x8B, 0xD9,
            0x48, 0x85, 0xC9, 0x0F, 0x84, 0x86, 0, 0, 0, 0x48, 0x89, 0x5C, 0x24, 0x30, 0x48, 0x8B, 0x19,
            0x33, 0xC9, 0x44, 0x0F, 0xB7, 0x83, 0x2E, 1, 0, 0, 0x66, 0x41, 0x3B, 0xC8, 0x73, 0x27,
            0x4C, 0x8B, 0x8B, 0xB0, 0, 0, 0, 0x66, 0x0F, 0x1F, 0x84, 0, 0, 0, 0, 0,
            0x0F, 0xB7, 0xD1, 0x8B, 0xC2, 0x48, 0x03, 0xC0, 0x4D, 0x39, 0x14, 0xC1, 0x74, 0x27, 0x66,
            0xFF, 0xC1, 0x66, 0x41, 0x3B, 0xC8, 0x72, 0xE9, 0x44, 0x0F, 0xB7, 0xC7, 0x49, 0x8B, 0xD2,
            0x49, 0x8B, 0xCB, 0xE8];
        ReadOnlySpan<byte> returns = [
            0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48, 0x8B, 0x40, 8, 0x48, 0x83, 0xC4, 0x20, 0x5F, 0xC3,
            0x48, 0x03, 0xD2, 0x0F, 0xB7, 0xC7, 0x41, 0x03, 0x44, 0xD1, 8, 0x48, 0x98, 0x48, 0xC1, 0xE0,
            4, 0x48, 0x05, 0x38, 1, 0, 0, 0x48, 0x03, 0xC3, 0x48, 0x8B, 0x5C, 0x24, 0x30, 0x48, 0x8B,
            0x40, 8, 0x48, 0x83, 0xC4, 0x20, 0x5F, 0xC3, 0xE8];
        var afterSlowCall = search.Length + sizeof(int);
        var trap = afterSlowCall + returns.Length + sizeof(int);
        return code.Length > trap && code.StartsWith(search) && code[afterSlowCall..].StartsWith(returns)
            && code[trap] == 0xCC;
    }

    internal static ulong? ReferenceCompareExchangeBarrier(ReadOnlySpan<byte> code, ulong va)
    {
        // Save R8, seed RAX, execute lock cmpxchg [RCX],RDX, and keep the observed value across the barrier call.
        ReadOnlySpan<byte> before = [0x40, 0x53, 0x48, 0x83, 0xEC, 0x20, 0x49, 0x8B, 0xD8, 0x49, 0x8B, 0xC0,
            0xF0, 0x48, 0x0F, 0xB1, 0x11, 0x48, 0x0F, 0x45, 0xD8, 0xE8];
        ReadOnlySpan<byte> after = [0x48, 0x8B, 0xC3, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3];
        var callEnd = before.Length + sizeof(int);
        if (code.Length < callEnd + after.Length || !code.StartsWith(before) || !code[callEnd..].StartsWith(after))
            return null;
        return unchecked(va + (ulong)callEnd + (ulong)BinaryPrimitives.ReadInt32LittleEndian(code[before.Length..]));
    }

    /// <summary>Whether the discriminating feature agrees at enough sites to classify: at least 80 %
    /// for small samples, and never below a strict majority however many sites are observed. The
    /// per-kind <paramref name="loose"/> value can only raise that floor, not lower it: a feature
    /// seen at a minority of sites is evidence against the classification, not for it, and one
    /// misclassification rewrites every call to the address.</summary>
    internal static bool Agrees(int n, CallSiteStats s, double loose) =>
        s.Sites >= 2 && Ratio(n, s) >= (s.Sites >= 10 ? Math.Max(loose, 0.5) : 0.8);

    private static double Ratio(int n, CallSiteStats s) => s.Sites == 0 ? 0 : (double)n / s.Sites;

    /// <summary>
    /// No-return helper (raise / throw null-reference / index-out-of-range): following direct jumps (thunks), the body
    /// contains no <c>ret</c> and no indirect jump, and ends in calls. Compilers without trap padding (Clang) need this,
    /// since call sites are not followed by <c>int3</c>.
    /// </summary>
    private static bool IsSysVNoReturnThunk(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x20).Instructions;
        if (fn.Count < 2) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Kind != OpKind.Register || fn[0].Op0Register != Register.RAX)
            return false;
        if (fn[1].Mnemonic != Mnemonic.Call || fn[1].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
            return false;
        return NeverReturns(disasm, fn[1].NearBranchTarget);
    }

    private static bool NeverReturns(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x400).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }
            var calls = 0;
            ulong furthestTarget = 0;
            for (var k = 0; k < fn.Count; k++)
            {
                var i = fn[k];
                if (i.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) return false;
                if (i.Mnemonic == Iced.Intel.Mnemonic.Jmp && i.Op0Kind is not (Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)) return false;
                if (i.FlowControl is Iced.Intel.FlowControl.ConditionalBranch or Iced.Intel.FlowControl.UnconditionalBranch
                    && i.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
                {
                    if (i.NearBranchTarget < fn[0].IP || i.NearBranchTarget > fn[^1].IP) return false;   // tail jump elsewhere may return
                    furthestTarget = Math.Max(furthestTarget, i.NearBranchTarget);
                }
                if (i.Mnemonic != Iced.Intel.Mnemonic.Call) continue;
                calls++;
                // Function end without a function table: a call followed by padding with no branch beyond it.
                var next = k + 1 < fn.Count ? fn[k + 1] : default;
                if ((k + 1 >= fn.Count || next.Mnemonic is Iced.Intel.Mnemonic.Nop or Iced.Intel.Mnemonic.Int3 or Iced.Intel.Mnemonic.Ud2) && furthestTarget <= i.IP)
                    return true;
            }
            return calls > 0 && fn.Count < 200;
        }
        return false;
    }

    private static bool EndsInInt3Trap(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x40).Instructions;
        if (fn.Count is < 2 or > 12) return false;
        return fn[^1].Mnemonic is Iced.Intel.Mnemonic.Int3 or Iced.Intel.Mnemonic.Ud2
            && fn.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Call)
            && !fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf);
    }

    private static bool IsScopeGuardDestructor(X64Disassembler disasm, ulong va, int ifaceCountOff)
    {
        var ins = disasm.Disassemble(va, 0x200).Instructions;
        return ins.Count <= 60 && ins.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Movzx && i.Op1Kind == Iced.Intel.OpKind.Memory && (long)i.MemoryDisplacement64 == ifaceCountOff);
    }

    /// <summary>
    /// The out-of-line array-store covariance check: null-test the value, read <c>arr->klass->element_class</c>, call the
    /// cast helper and trap through an exception factory when it returns null. It writes nothing, so eliding it leaves the
    /// <c>stelem.ref</c> - which performs the same check - as the only observable behavior.
    /// </summary>
    private static bool IsArrayStoreCheck(X64Disassembler disasm, ulong va, int elementClassOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 30) return false;
        var testsValueForNull = false;
        var readsElementClass = false;
        var callsCastHelper = false;
        var returns = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Test && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op1Kind == Iced.Intel.OpKind.Register && ins.Op0Register == ins.Op1Register
                && ins.Op0Register is Iced.Intel.Register.RDX or Iced.Intel.Register.EDX)
                testsValueForNull = true;
            if (ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryIndex == Iced.Intel.Register.None
                && (long)ins.MemoryDisplacement64 == elementClassOffset && elementClassOffset != 0)
                readsElementClass = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) callsCastHelper = true;
        }
        return returns && testsValueForNull && readsElementClass && callsCastHelper;
    }

    /// <summary>
    /// The type-test helper that returns the object itself or null: it null-tests the first argument, reads
    /// <c>[object]</c> for the object's class, calls the assignability routine, and has at least one path that returns
    /// zero. Throwing variants call a raise helper instead, so requiring a zeroed return path keeps them out.
    /// </summary>
    private static bool IsInstHelper(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x400).Instructions;
        // The call target is often a `jmp` thunk: the shape lives in the implementation it points at.
        for (var hop = 0; hop < 4 && fn.Count > 0 && fn.Count <= 2
             && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].NearBranchTarget != 0; hop++)
            fn = disasm.Disassemble(fn[0].NearBranchTarget, 0x400).Instructions;
        if (fn.Count is < 12 or > 240) return false;
        var testsObject = false;
        var readsObjectClass = false;
        var callsAssignability = false;
        var returnsNull = false;
        var returnsObject = false;
        var rets = 0;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Test && i + 1 < fn.Count
                && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op0Register == Iced.Intel.Register.RCX
                && ins.Op1Kind == Iced.Intel.OpKind.Register && ins.Op1Register == Iced.Intel.Register.RCX)
                testsObject = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Mov && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryIndex == Iced.Intel.Register.None && ins.MemoryDisplacement64 == 0
                && ins.MemoryBase == Iced.Intel.Register.RCX)
                readsObjectClass = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) callsAssignability = true;
            // xor eax,eax is the "not assignable → null" path; the compiler may still restore callee-saved
            // registers between it and the ret.
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Xor && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Iced.Intel.Register.EAX && ins.Op1Register == Iced.Intel.Register.EAX)
                returnsNull = true;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) rets++;
            // The object may be saved in any callee-saved register and returned by
            // mov or cmove depending on the build's allocation.
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Mov or Iced.Intel.Mnemonic.Cmove && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op0Register == Iced.Intel.Register.RAX && ins.Op1Kind == Iced.Intel.OpKind.Register)
                returnsObject = true;
        }
        return testsObject && readsObjectClass && callsAssignability && returnsNull && returnsObject && rets >= 2;
    }

    /// <summary>
    /// <c>__chkstk</c>-style stack probe: it walks the guard pages down from the TEB stack limit before a dynamic stack
    /// allocation, so it has no CIL and cannot fail. The <c>gs:[10]</c> read is MSVC's stack-limit access on Win64,
    /// while Win32 uses <c>__alloca_probe_16</c> / <c>__alloca_probe_8</c> or <c>fs:[4/8]</c>.
    /// </summary>
    internal static bool IsStackProbe(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x80).Instructions;
            var res = ClassifyStackProbe(fn, out var tailTarget);
            if (res == true) return true;
            if (tailTarget != 0) { va = tailTarget; continue; }
            return false;
        }
        return false;
    }

    internal static bool IsPreservingStackProbe(ReadOnlySpan<byte> code)
    {
        // This Win64 leaf preserves RAX and both scratch registers. Match the complete body,
        // including both internal branches and the balanced return, before eliding its clobbers.
        ReadOnlySpan<byte> body = [
            0x48, 0x83, 0xEC, 0x10, 0x4C, 0x89, 0x14, 0x24, 0x4C, 0x89, 0x5C, 0x24, 8,
            0x4D, 0x33, 0xDB, 0x4C, 0x8D, 0x54, 0x24, 0x18, 0x4C, 0x2B, 0xD0, 0x4D, 0x0F, 0x42, 0xD3,
            0x65, 0x4C, 0x8B, 0x1C, 0x25, 0x10, 0, 0, 0, 0x4D, 0x3B, 0xD3, 0xF2, 0x73, 0x17,
            0x66, 0x41, 0x81, 0xE2, 0, 0xF0, 0x4D, 0x8D, 0x9B, 0, 0xF0, 0xFF, 0xFF, 0x41, 0xC6, 3, 0,
            0x4D, 0x3B, 0xD3, 0xF2, 0x75, 0xEF, 0x4C, 0x8B, 0x14, 0x24, 0x4C, 0x8B, 0x5C, 0x24, 8,
            0x48, 0x83, 0xC4, 0x10, 0xF2, 0xC3];
        return code.StartsWith(body);
    }

    internal static bool ClassifyStackProbe(IReadOnlyList<Instruction> fn, out ulong tailTarget)
    {
        tailTarget = 0;
        if (fn.Count is < 4 or > 40) return false;
        var hasProbeMask = false;
        var hasPageTouch = false;
        ulong jmpTarget = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.SegmentPrefix == Iced.Intel.Register.GS
                && (ins.Op0Kind == Iced.Intel.OpKind.Memory || ins.Op1Kind == Iced.Intel.OpKind.Memory)
                && (long)ins.MemoryDisplacement64 == 0x10)
                return true;
            if (ins.SegmentPrefix == Iced.Intel.Register.FS
                && (ins.Op0Kind == Iced.Intel.OpKind.Memory || ins.Op1Kind == Iced.Intel.OpKind.Memory)
                && ins.MemoryDisplacement32 is 4 or 8)
                return true;
            if (ins.Mnemonic == Mnemonic.Sub && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.EAX
                && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate16 && ins.GetImmediate(1) == 0x1000
                && fn.Any(i => i.Mnemonic == Mnemonic.Test && i.Op0Kind == OpKind.Memory && i.MemoryBase == Register.EAX))
                hasPageTouch = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.And && ins.Op0Kind == Iced.Intel.OpKind.Register
                && ins.Op1Kind is Iced.Intel.OpKind.Immediate8 or Iced.Intel.OpKind.Immediate8to32 or Iced.Intel.OpKind.Immediate32
                && ins.GetImmediate(1) is 7 or 0xF)
                hasProbeMask = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Jmp && ins.Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { jmpTarget = ins.NearBranchTarget; break; }
        }
        if (hasPageTouch) return true;
        if (hasProbeMask && fn.Any(i => i.Mnemonic == Iced.Intel.Mnemonic.Sbb) && jmpTarget != 0)
        { tailTarget = jmpTarget; return false; }
        return hasProbeMask && fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Lea) && fn.Any(i => i.Mnemonic is Iced.Intel.Mnemonic.Sbb);
    }

    internal static bool IsWin32CastClass(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x100).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { va = fn[0].NearBranchTarget; continue; }
            return IsWin32CastClassInstructions(fn);
        }
        return false;
    }

    internal static bool IsWin32CastClassInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 40) return false;
        var readsArg0 = false;
        var readsArg1 = false;
        var testsArg0 = false;
        var readsDepth = false;
        var checksHierarchy = false;
        var returns = false;
        var callsOrTraps = false;
        foreach (var ins in fn)
        {
            if (ins.Op1Kind == OpKind.Memory && ins.MemoryBase == Register.EBP && ins.MemoryIndex == Register.None)
            {
                if ((long)ins.MemoryDisplacement32 == 8) readsArg0 = true;
                else if ((long)ins.MemoryDisplacement32 == 0xC) readsArg1 = true;
            }
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register)
                testsArg0 = true;
            if (ins.MemorySize == MemorySize.UInt8 && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement32 >= 0x80)
                readsDepth = true;
            if (ins.Mnemonic == Mnemonic.Cmp && (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                && ins.MemoryIndexScale == 4 && unchecked((int)ins.MemoryDisplacement32) == -4)
                checksHierarchy = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic is Mnemonic.Call or Mnemonic.Int3) callsOrTraps = true;
        }
        return readsArg0 && readsArg1 && testsArg0 && readsDepth && checksHierarchy && returns && callsOrTraps;
    }

/// <summary>Whether every memory store in the body targets the frame (stack slots), so the
    /// helper cannot mutate managed state. Pushes are frame stores by construction.</summary>
    private static bool StoresOnlyToFrame(IReadOnlyList<Instruction> fn)
    {
        foreach (var ins in fn)
        {
            // Only actual stores count: cmp/test read their memory operand.
            if (ins.Op0Kind != OpKind.Memory) continue;
            if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movsd
                    or Mnemonic.Movss or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Inc or Mnemonic.Dec
                    or Mnemonic.Add or Mnemonic.Sub or Mnemonic.And or Mnemonic.Or or Mnemonic.Xor
                    or Mnemonic.Xchg or Mnemonic.Cmpxchg or Mnemonic.Xadd))
                continue;
            if (ins.MemoryIndex != Register.None) return false;
            if (BlockGraph.Normalize(ins.MemoryBase) is not (Register.RSP or Register.RBP)) return false;
        }
        return true;
    }

    /// <summary>
    /// Win64 castclass with hierarchy depth: <c>castclass(obj, klass, depth)</c>. The body reads
    /// <c>[obj]</c> for the object's klass, zero-extends the depth argument in <c>r8w</c>, calls the
    /// assignability routine, and on failure either takes a slow path or reaches a call+int3 throw
    /// tail; it never returns null for a failed cast (that is the IsInst shape) and writes nothing
    /// outside the frame. The byte test at a klass flag offset and the cached-pointer comparison at
    /// <c>[obj+0x10]</c> are the slow-path gate. Argument shape alone (a TypeInfo in rdx) is not
    /// treated as proof; this body shape is.
    /// </summary>
    internal static bool IsCastClassWithDepthInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 20 or > 90) return false;
        var readsObjectClass = false;
        var readsDepth = false;
        var calls = 0;
        var testsResult = false;
        var flagGate = false;
        var cachedPtrCompare = false;
        var throwTail = false;
        var returns = false;
        var returnsNull = false;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.RCX && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement64 == 0)
                readsObjectClass = true;
            if (ins.Mnemonic == Mnemonic.Movzx && ins.Op1Kind == OpKind.Register
                && ins.Op1Register == Register.R8W)
                readsDepth = true;
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Register == Register.RAX
                && ins.Op1Register == Register.RAX)
                testsResult = true;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Memory
                && ins.MemorySize == MemorySize.UInt8 && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement64 is >= 0x120 and <= 0x150
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32
                && ins.GetImmediate(1) == 0x10)
                flagGate = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0x10)
                cachedPtrCompare = true;
            if (ins.Mnemonic == Mnemonic.Int3 && i > 0 && fn[i - 1].Mnemonic == Mnemonic.Call)
                throwTail = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
            if (ins.Mnemonic == Mnemonic.Xor && ins.Op0Register == Register.EAX
                && ins.Op1Register == Register.EAX)
                returnsNull = true;
        }
        return readsObjectClass && readsDepth && calls >= 3 && testsResult && flagGate
            && cachedPtrCompare && throwTail && returns && !returnsNull && StoresOnlyToFrame(fn);
    }

    /// <summary>
    /// Class-initialisation helper that returns the klass: saves <c>rcx</c>, calls the runtime
    /// initialiser, throws through a call+int3 tail when the stored cctor-exception slot at
    /// <c>[klass+0xD8]</c> is set, otherwise returns the saved klass unchanged and writes nothing
    /// outside the frame. Eliding it is the ClassInit contract; the result is the argument.
    /// </summary>
    internal static bool IsClassInitReturnsKlassInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 45) return false;
        Register saved = Register.None;
        var calls = 0;
        var exceptionSlotCheck = false;
        var returnsSaved = false;
        var throwTail = false;
        var returns = false;
        for (var i = 0; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (saved == Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Register == Register.RCX
                && BlockGraph.Normalize(ins.Op0Register) is Register.RBX or Register.RBP
                    or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15)
                saved = BlockGraph.Normalize(ins.Op0Register);
            if (ins.Mnemonic == Mnemonic.Call) calls++;
            if (saved != Register.None && ins.Mnemonic == Mnemonic.Cmp
                && ins.Op0Kind == OpKind.Memory && BlockGraph.Normalize(ins.MemoryBase) == saved
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == 0xD8
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                && ins.GetImmediate(1) == 0)
                exceptionSlotCheck = true;
            if (saved != Register.None && ins.Mnemonic == Mnemonic.Mov
                && ins.Op0Register == Register.RAX && ins.Op1Kind == OpKind.Register
                && BlockGraph.Normalize(ins.Op1Register) == saved)
                returnsSaved = true;
            if (ins.Mnemonic == Mnemonic.Int3 && i > 0 && fn[i - 1].Mnemonic == Mnemonic.Call)
                throwTail = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) returns = true;
        }
        return saved != Register.None && calls >= 2 && exceptionSlotCheck && returnsSaved
            && throwTail && returns && StoresOnlyToFrame(fn);
    }

    /// <summary>
    /// Bounded struct copy by size (the CRT memcpy shape): <c>dst</c> in rcx (also returned in
    /// rax), <c>src</c> in rdx, byte size in r8 dispatched at 15 through a jump table for the
    /// small cases. Scalar loads/stores stay in the <c>[src/dst+0..15]</c> window, the large-size
    /// path copies only through vector registers on dst/src-derived cursors, and there are no
    /// calls. The emitter still only reconstructs a copy whose constant size and exact struct
    /// type are proven on both sides; anything else declines to named residue.
    /// </summary>
    internal static bool IsStructCopyBySizeInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 15 or > 560) return false;
        var returnsDst = false;
        var boundsSize = false;
        var tableJump = false;
        var copies = 0;
        var rets = 0;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == Register.RAX
                && ins.Op1Register == Register.RCX)
                returnsDst = true;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Register == Register.R8
                && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                && ins.GetImmediate(1) == 0xF)
                boundsSize = true;
            if (ins.Mnemonic == Mnemonic.Jmp && ins.Op0Kind == OpKind.Register)
                tableJump = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) rets++;
            if (ins.Mnemonic == Mnemonic.Nop) continue; // multi-byte nop carries a dummy memory operand
            for (var op = 0; op < ins.OpCount; op++)
            {
                if (ins.GetOpKind(op) != OpKind.Memory || ins.IsIPRelativeMemoryOperand) continue;
                // Every access is through a dst/src/size-derived register: rcx/rax (dst),
                // rdx (src), r8 (size), r9-r11 (cursors and jump-table bases). A global or
                // frame access other than the frame itself declines.
                var baseReg = BlockGraph.Normalize(ins.MemoryBase);
                var index = BlockGraph.Normalize(ins.MemoryIndex);
                if (baseReg is Register.RSP or Register.RBP) continue;
                if (baseReg is not (Register.RCX or Register.RDX or Register.RAX
                        or Register.R8 or Register.R9 or Register.R10 or Register.R11))
                    return false;
                if (index is not (Register.None or Register.RCX or Register.RDX
                        or Register.R8 or Register.R9 or Register.R11))
                    return false;
                var disp = (long)ins.MemoryDisplacement64;
                var vector = ins.Mnemonic is Mnemonic.Movups or Mnemonic.Movaps
                    or Mnemonic.Movdqu or Mnemonic.Movdqa or Mnemonic.Vmovdqu or Mnemonic.Vmovdqa
                    or Mnemonic.Vmovups or Mnemonic.Vmovaps or Mnemonic.Vmovntdq or Mnemonic.Movntdq;
                if (ins.Mnemonic == Mnemonic.Lea) continue;
                if (index != Register.None)
                {
                    // Jump-table loads and cursor+size tail copies.
                    if ((disp is < -0x100 or > 0x70) && ins.MemoryIndexScale != 4) return false;
                    continue;
                }
                // Scalar accesses are the bounded small-size cases (window 0..15); the
                // large-size path copies through vector registers at wider displacements.
                if (vector ? disp is < -0x20 or > 0xE0 : disp is < 0 or > 15) return false;
                if (op == 0) copies++;
            }
        }
        return returnsDst && boundsSize && tableJump && copies >= 2 && rets >= 3;
    }

    internal static bool IsWin32CompareExchange(X64Disassembler disasm, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x80).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64)
            { va = fn[0].NearBranchTarget; continue; }
            return IsWin32CompareExchangeInstructions(fn);
        }
        return false;
    }

    internal static bool IsWin32CompareExchangeInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 4 or > 28) return false;
        var hasLockCmpxchg = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Cmpxchg) hasLockCmpxchg = true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Retf) hasRet = true;
        }
        return hasLockCmpxchg && hasRet;
    }

    private static bool IsArrayElementStore(X64Disassembler disasm, ulong va, int arrayLenOffset, int arrayDataOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 5 or > 25) return false;
        var hasBounds = false;
        var hasStore = false;
        var hasRet8 = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Cmp && ins.MemoryBase == Iced.Intel.Register.ECX
                && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                hasBounds = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Mov && ins.Op0Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryBase == Iced.Intel.Register.ECX && ins.MemoryIndexScale == 4
                && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                hasStore = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Ret && ins.OpCount == 1 && ins.GetImmediate(0) == 8)
                hasRet8 = true;
        }
        return hasBounds && hasStore && hasRet8;
    }

    /// <summary>
    /// SysV shape of the reference array-store helper: <c>arr[index] = value</c> in (rcx, edx, r8), bounds-checked
    /// against <c>[rcx+len]</c>. Two barrier shapes occur: the element address formed with
    /// <c>lea base,[rcx+index*8]</c> and the write barrier reached by a tail jump, or the direct
    /// store <c>[rcx+index*8+data]</c> followed by the inline card-marking loop
    /// (<c>lock cmpxchg</c> setting the card bit) and a plain return. CIL's <c>stelem</c> performs
    /// the same store and barrier, so the call has no CIL of its own.
    /// </summary>
    internal static bool IsSysVBoehmWriteBarrier(X64Disassembler disasm, ulong va) =>
        IsSysVBoehmWriteBarrierInstructions(disasm.Disassemble(va, 0x80).Instructions);

    internal static bool IsSysVBoehmWriteBarrierInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 8 or > 32) return false;
        var hasGuardCmp = false;
        var hasJe = false;
        var hasShr12 = false;
        var hasShr15 = false;
        var hasShr18 = false;
        var hasCardMask = false;
        var hasQwordCardMask = false;
        var hasLockOr = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Call) return false;
            if (ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt32,
                    IsIPRelativeMemoryOperand: true, Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 }
                && ins.GetImmediate(1) == 0)
                hasGuardCmp = true;
            else if (hasGuardCmp && ins.Mnemonic == Mnemonic.Je)
                hasJe = true;
            else if (ins.Mnemonic == Mnemonic.Shr && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 0xC)
                hasShr12 = true;
            else if (ins.Mnemonic == Mnemonic.Shr && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 0xF)
                hasShr15 = true;
            else if (ins.Mnemonic == Mnemonic.Shr && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 0x12)
                hasShr18 = true;
            else if (ins.Mnemonic == Mnemonic.And && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 0x3FFF8)
                hasCardMask = true;
            else if (ins.Mnemonic == Mnemonic.And && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 0x7FFF)
                hasQwordCardMask = true;
            else if (ins.HasLockPrefix && ins.Mnemonic == Mnemonic.Or && ins.Op0Kind == OpKind.Memory)
                hasLockOr = true;
            else if (ins.Mnemonic == Mnemonic.Ret)
            {
                hasRet = true;
                break;
            }
        }
        var hasCardIndex = (hasShr15 && hasCardMask) || (hasShr18 && hasQwordCardMask);
        return hasGuardCmp && hasJe && hasShr12 && hasCardIndex && hasLockOr && hasRet;
    }

    private static bool IsArrayElementStoreSysV(X64Disassembler disasm, ulong va, int arrayLenOffset, int arrayDataOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 32) return false;
        var indexReg = Iced.Intel.Register.None;
        var leaReg = Iced.Intel.Register.None;
        var hasBounds = false;
        var hasStore = false;
        var hasDirectStore = false;
        var hasBarrierTail = false;
        var hasLockCmpxchg = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.HasLockPrefix && ins.Mnemonic == Iced.Intel.Mnemonic.Cmpxchg) hasLockCmpxchg = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Ret) hasRet = true;
            if (!hasBounds)
            {
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Cmp
                    && ins.Op0Kind == Iced.Intel.OpKind.Register && ins.Op1Kind == Iced.Intel.OpKind.Memory
                    && ins.MemoryBase.GetFullRegister() == Iced.Intel.Register.RCX
                    && ins.MemoryIndex == Iced.Intel.Register.None
                    && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                {
                    indexReg = ins.Op0Register.GetFullRegister();
                    hasBounds = true;
                }
                continue;
            }
            if (!hasStore && ins.Mnemonic == Iced.Intel.Mnemonic.Mov
                && ins.Op0Kind == Iced.Intel.OpKind.Memory && ins.Op1Kind == Iced.Intel.OpKind.Register
                && ins.Op1Register.GetFullRegister() == Iced.Intel.Register.R8
                && ins.MemoryBase.GetFullRegister() == leaReg && leaReg != Iced.Intel.Register.None
                && ins.MemoryIndex == Iced.Intel.Register.None
                && ((long)ins.MemoryDisplacement64 == 0 || (long)ins.MemoryDisplacement64 == arrayDataOffset))
                hasStore = true;
            if (!hasDirectStore && ins.Mnemonic == Iced.Intel.Mnemonic.Mov
                && ins.Op0Kind == Iced.Intel.OpKind.Memory && ins.Op1Kind == Iced.Intel.OpKind.Register
                && ins.Op1Register.GetFullRegister() == Iced.Intel.Register.R8
                && ins.MemoryBase.GetFullRegister() == Iced.Intel.Register.RCX
                && ins.MemoryIndex.GetFullRegister() == indexReg && ins.MemoryIndexScale == 8
                && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                hasDirectStore = true;
            if (leaReg == Iced.Intel.Register.None)
            {
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Lea
                    && ins.Op0Kind == Iced.Intel.OpKind.Register
                    && ins.MemoryBase.GetFullRegister() == Iced.Intel.Register.RCX
                    && ins.MemoryIndex.GetFullRegister() == indexReg
                    && ins.MemoryIndexScale == 8)
                    leaReg = ins.Op0Register.GetFullRegister();
                continue;
            }
            if (ins.FlowControl == Iced.Intel.FlowControl.UnconditionalBranch)
            {
                hasBarrierTail = true;
                break;
            }
        }
        return hasBounds
            && ((hasStore && hasBarrierTail) || (hasDirectStore && hasLockCmpxchg && hasRet));
    }

    /// <summary>
    /// Win64 bounds-checked array element store <c>arr[index] = value</c> in (rcx, edx, r8) for any element
    /// width (1/2/4/8-byte stores; the element type comes from the array signature at emit time, which
    /// also covers the reference-array write-barrier variant that tail-jumps with a lock-cmpxchg card mark).
    /// Shape: cmp edx,[rcx+len]; jae trap; mov [rcx+index*scale+data], r8{,b,w,d}; ret — or the same store
    /// followed by the inline card-marking loop and a ret.
    /// </summary>
    internal static bool IsWin64ByteArrayStore(VirtualReader reader, ulong va, int arrayLength, int arrayData,
        IReadOnlyDictionary<ulong, string> exports)
    {
        var body = reader.Slice(va, 25);
        if (body is not [0x48, 0x83, 0xEC, 0x28, 0x3B, 0x51, var lengthOffset, 0x73, 0x0A,
            0x44, 0x88, 0x44, 0x0A, var dataOffset, 0x48, 0x83, 0xC4, 0x28, 0xC3, 0xE8, _, _, _, _, 0xCC]
            || lengthOffset != arrayLength || dataOffset != arrayData) return false;

        var trapVa = Rel32(va, body, 20);
        var trap = reader.Slice(trapVa, 10);
        if (!reader.IsExecutable(trapVa) || trap is not [0x48, 0x83, 0xEC, 0x28, 0xE8, _, _, _, _, 0xCC]) return false;
        var raiseVa = Rel32(trapVa, trap, 5);
        var raise = reader.Slice(raiseVa, 20);
        if (!reader.IsExecutable(raiseVa) || raise is not [0x48, 0x83, 0xEC, 0x28, 0xE8, _, _, _, _,
            0x48, 0x8B, 0xC8, 0x33, 0xD2, 0xE8, _, _, _, _, 0xCC]
            || !ReachesExport(Rel32(raiseVa, raise, 15), "il2cpp_raise_exception")) return false;

        var factoryVa = Rel32(raiseVa, raise, 5);
        var factory = reader.Slice(factoryVa, 62);
        if (!reader.IsExecutable(factoryVa) || factory is not [0x40, 0x53, 0x48, 0x83, 0xEC, 0x20,
            0x48, 0x8B, 0x0D, _, _, _, _, 0x4C, 0x8D, 0x05, _, _, _, _, 0x48, 0x8D, 0x15, _, _, _, _,
            0xE8, _, _, _, _, 0x48, 0x8B, 0xC8, 0xE8, _, _, _, _, 0x33, 0xD2,
            0x48, 0x8B, 0xC8, 0x48, 0x8B, 0xD8, 0xE8, _, _, _, _, 0x48, 0x8B, 0xC3, 0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3]
            || !ReachesExport(Rel32(factoryVa, factory, 28), "il2cpp_class_from_name")
            || !ReachesExport(Rel32(factoryVa, factory, 36), "il2cpp_object_new")
            || !ReachesExport(Rel32(factoryVa, factory, 49), "il2cpp_runtime_object_init_exception")
            || reader.ReadCString(Rel32(factoryVa, factory, 16), 25) != "IndexOutOfRangeException"
            || reader.ReadCString(Rel32(factoryVa, factory, 23), 7) != "System") return false;

        var corlibVa = ExportVa("il2cpp_get_corlib");
        var corlib = reader.Slice(corlibVa, 8);
        return corlibVa != 0 && corlib is [0x48, 0x8B, 0x05, _, _, _, _, 0xC3]
            && Rel32(corlibVa, corlib, 3) == Rel32(factoryVa, factory, 9);

        ulong ExportVa(string name) => exports.FirstOrDefault(entry => entry.Value == name).Key;
        bool ReachesExport(ulong target, string name) => ExportVa(name) is not 0 and var export
            && reader.IsExecutable(target) && (export == target || RuntimeHelperAnchors.ResolveImplementation(reader, export, maxHops: 1) == target);
        static ulong Rel32(ulong address, ReadOnlySpan<byte> code, int offset) =>
            unchecked(address + (ulong)(offset + 4) + (ulong)BinaryPrimitives.ReadInt32LittleEndian(code[offset..]));
    }

    internal static bool IsWin64ArrayElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayLenOffset, int arrayDataOffset) =>
        IsArrayElementStoreInstructions(fn, arrayLenOffset, arrayDataOffset, NativeAbi.Win64);

    internal static bool IsArrayElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayLenOffset, int arrayDataOffset, NativeAbi abi)
    {
        if (fn.Count is < 5 or > 32) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg2 = abi == NativeAbi.SysV ? Register.RDX : Register.R8;
        var indexReg = Register.None;
        var indexAlias = Register.None;
        var hasBounds = false;
        var hasStore = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Ret) hasRet = true;
            if (!hasBounds)
            {
                if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                    && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex == Register.None
                    && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                {
                    indexReg = ins.Op0Register.GetFullRegister();
                    indexAlias = indexReg;
                    hasBounds = true;
                }
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Movsxd or Mnemonic.Movzx or Mnemonic.Mov
                && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op1Register.GetFullRegister() == indexReg && ins.Op0Register.IsGPR())
            {
                indexAlias = ins.Op0Register.GetFullRegister();
                continue;
            }
            if (!hasStore && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                && ins.Op1Register.GetFullRegister() == arg2
                && ((ins.MemoryBase.GetFullRegister() == arg0 && (ins.MemoryIndex.GetFullRegister() == indexReg || ins.MemoryIndex.GetFullRegister() == indexAlias))
                    || ((ins.MemoryBase.GetFullRegister() == indexReg || ins.MemoryBase.GetFullRegister() == indexAlias) && ins.MemoryIndex.GetFullRegister() == arg0))
                && (long)ins.MemoryDisplacement64 == arrayDataOffset
                && ins.MemoryIndexScale is 1 or 2 or 4 or 8)
                hasStore = true;
        }
        return hasBounds && hasStore && hasRet;
    }

    internal static bool IsWin64Array2DElementLoadInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: false, NativeAbi.Win64);

    internal static bool IsWin64Array2DElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: true, NativeAbi.Win64);

    internal static bool IsArray2DElementLoadInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset, NativeAbi abi) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: false, abi);

    internal static bool IsArray2DElementStoreInstructions(IReadOnlyList<Instruction> fn, int arrayDataOffset, NativeAbi abi) =>
        MatchArray2DElement(fn, arrayDataOffset, isStore: true, abi);

    private static bool MatchArray2DElement(IReadOnlyList<Instruction> fn, int arrayDataOffset, bool isStore, NativeAbi abi)
    {
        fn = UpToFirstRet(fn);
        var maxCount = isStore ? 48 : 20;
        if (fn.Count < 8 || fn.Count > maxCount) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        var arg2 = abi == NativeAbi.SysV ? Register.RDX : Register.R8;
        var arg3 = abi == NativeAbi.SysV ? Register.RCX : Register.R9;
        var boundsReg = Register.None;
        var len1Reg = Register.None;
        var idxReg = Register.None;
        var step = 0; // 0: bounds load, 1: cmp dim0, 2: jae, 3: len1 load, 4: cmp dim1, 5: jae, 6: imul, 7: add/lea, 8: load/store, 9: ret
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Ret && step == 9) return true;
            switch (step)
            {
                case 0:
                    if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex == Register.None
                        && (long)ins.MemoryDisplacement64 == 0x10)
                    {
                        boundsReg = ins.Op0Register.GetFullRegister();
                        step = 1;
                    }
                    break;
                case 1:
                    if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.Op0Register.GetFullRegister() == arg1
                        && ins.MemoryBase.GetFullRegister() == boundsReg && ins.MemoryIndex == Register.None
                        && (long)ins.MemoryDisplacement64 == 0)
                        step = 2;
                    else return false;
                    break;
                case 2:
                    if (ins.Mnemonic == Mnemonic.Jae) step = 3;
                    else return false;
                    break;
                case 3:
                    if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryBase.GetFullRegister() == boundsReg && ins.MemoryIndex == Register.None
                        && (long)ins.MemoryDisplacement64 == 0x10)
                    {
                        len1Reg = ins.Op0Register.GetFullRegister();
                        step = 4;
                    }
                    else return false;
                    break;
                case 4:
                    if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                        && ins.Op0Register.GetFullRegister() == arg2
                        && ins.Op1Register.GetFullRegister() == len1Reg)
                        step = 5;
                    else return false;
                    break;
                case 5:
                    if (ins.Mnemonic == Mnemonic.Jae) step = 6;
                    else return false;
                    break;
                case 6:
                    if (ins.Mnemonic == Mnemonic.Imul && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register)
                    {
                        var r0 = ins.Op0Register.GetFullRegister();
                        var r1 = ins.Op1Register.GetFullRegister();
                        if ((r0 == len1Reg && r1 == arg1) || (r0 == arg1 && r1 == len1Reg))
                        {
                            idxReg = r0;
                            step = 7;
                        }
                        else return false;
                    }
                    else return false;
                    break;
                case 7:
                    if (ins.Mnemonic == Mnemonic.Add && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                        && ins.Op0Register.GetFullRegister() == idxReg && ins.Op1Register.GetFullRegister() == arg2)
                        step = 8;
                    else if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.MemoryDisplacement64 == 0
                        && ((ins.MemoryBase.GetFullRegister() == idxReg && ins.MemoryIndex.GetFullRegister() == arg2)
                            || (ins.MemoryBase.GetFullRegister() == arg2 && ins.MemoryIndex.GetFullRegister() == idxReg))
                        && ins.MemoryIndexScale == 1)
                    {
                        idxReg = ins.Op0Register.GetFullRegister();
                        step = 8;
                    }
                    else if (isStore && ins.Mnemonic == Mnemonic.Cmp && ins.IsIPRelativeMemoryOperand)
                        continue; // optional GC write-barrier flag check interleaved before lea
                    else return false;
                    break;
                case 8:
                    if (!isStore && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                        && ins.Op0Register.GetFullRegister() == Register.RAX
                        && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex.GetFullRegister() == idxReg
                        && ins.MemoryIndexScale == 8 && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                        step = 9;
                    else if (isStore && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register
                        && ins.Op1Register.GetFullRegister() == arg3
                        && ins.MemoryBase.GetFullRegister() == arg0 && ins.MemoryIndex.GetFullRegister() == idxReg
                        && ins.MemoryIndexScale == 8 && (long)ins.MemoryDisplacement64 == arrayDataOffset)
                        step = 9;
                    else return false;
                    break;
            }
        }
        return false;
    }

    /// <summary>Instructions up to and including the first ret/int3 — the disassembler keeps alignment
    /// padding (int3 runs) after a tiny helper's ret, which exact-shape checks must ignore.</summary>
    private static IReadOnlyList<Instruction> UpToFirstRet(IReadOnlyList<Instruction> fn)
    {
        for (var k = 0; k < fn.Count; k++)
            if (fn[k].Mnemonic is Mnemonic.Ret or Mnemonic.Retf or Mnemonic.Int3)
                return fn.Take(k + 1).ToArray();
        return fn;
    }

    /// <summary><c>mov rax,[arg0+staticFieldsOffset]; ret</c> — returns the klass's static-fields block.</summary>
    internal static bool IsStaticFieldsLoadInstructions(IReadOnlyList<Instruction> fn, int staticFieldsOffset, NativeAbi abi = NativeAbi.Win64)
    {
        fn = UpToFirstRet(fn);
        if (fn.Count != 2) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var load = fn[0];
        return load.Mnemonic == Mnemonic.Mov && load.Op0Register == Register.RAX && load.Op1Kind == OpKind.Memory
            && load.MemoryBase == arg0 && load.MemoryIndex == Register.None
            && (long)load.MemoryDisplacement64 == staticFieldsOffset
            && fn[1].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
    }

    /// <summary><c>lea eax,[arg0+arg1]; ret</c> — 32-bit add thunk of the first two integer args.</summary>
    internal static bool IsCheckedAddInstructions(IReadOnlyList<Instruction> fn, NativeAbi abi = NativeAbi.Win64)
    {
        fn = UpToFirstRet(fn);
        if (fn.Count != 2) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        var lea = fn[0];
        return lea.Mnemonic == Mnemonic.Lea && lea.Op0Register == Register.EAX && lea.Op1Kind == OpKind.Memory
            && ((lea.MemoryBase == arg0 && lea.MemoryIndex == arg1)
                || (abi == NativeAbi.SysV && lea.MemoryBase == arg1 && lea.MemoryIndex == arg0))
            && lea.MemoryIndexScale == 1
            && lea.MemoryDisplacement64 == 0
            && fn[1].Mnemonic is Mnemonic.Ret or Mnemonic.Retf;
    }

    /// <summary>
    /// Virtual-slot tail thunk, slot passed in arg0 (`rcx` on Win64, `rdi` on SysV), receiver in arg1 (`rdx`/`rsi`).
    /// </summary>
    internal static bool IsWin64VirtSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, out int slotArgPosition) =>
        IsVirtSlotTailCallInstructions(fn, vtableOffset, NativeAbi.Win64, out slotArgPosition);

    internal static bool IsVirtSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, NativeAbi abi, out int slotArgPosition)
    {
        slotArgPosition = -1;
        fn = UpToFirstRet(fn);
        if (fn.Count is < 6 or > 10 || fn[^1].FlowControl != FlowControl.IndirectBranch) return false;
        if (fn.Any(i => i.Mnemonic is Mnemonic.Call or Mnemonic.Ret or Mnemonic.Retf)) return false;
        if (abi == NativeAbi.SysV)
        {
            if (!fn.Any(i => i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Register
                && i.Op1Register is Register.DI or Register.RDI)) return false;
            var hasBaseLoad = fn.Any(i => i.Op1Kind == OpKind.Memory && i.MemoryIndexScale == 8
                && (long)i.MemoryDisplacement64 == vtableOffset);
            var hasInfoLoad = fn.Any(i => i.Op1Kind == OpKind.Memory && i.MemoryIndexScale == 8
                && (long)i.MemoryDisplacement64 == vtableOffset + 8);
            if (!hasBaseLoad || !hasInfoLoad) return false;
            slotArgPosition = 0;
            return true;
        }
        if (!fn.Any(i => i.Mnemonic == Mnemonic.Movzx && i.Op1Kind == OpKind.Register
            && i.Op0Register.GetFullRegister() == Register.RDX && i.Op1Register == Register.CX)) return false;
        if (!fn.Any(i => i.Mnemonic == Mnemonic.Mov && i.Op0Register == Register.R9 && i.Op1Register == Register.RDX)) return false;
        bool HasInvokeLoad(long disp) => fn.Any(i => i.Op1Kind == OpKind.Memory
            && i.MemoryBase.GetFullRegister() == Register.RAX && i.MemoryIndex.GetFullRegister() == Register.RDX
            && i.MemoryIndexScale == 8 && (long)i.MemoryDisplacement64 == disp);
        if (!HasInvokeLoad(vtableOffset) || !HasInvokeLoad(vtableOffset + 8)) return false;
        slotArgPosition = 0;
        return true;
    }

    internal static bool IsWin64FixedSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, out int fixedSlot) =>
        IsFixedSlotTailCallInstructions(fn, vtableOffset, NativeAbi.Win64, out fixedSlot);

    internal static bool IsFixedSlotTailCallInstructions(IReadOnlyList<Instruction> fn, int vtableOffset, NativeAbi abi, out int fixedSlot)
    {
        fixedSlot = -1;
        fn = UpToFirstRet(fn);
        if (fn.Count != 5 || fn[^1].FlowControl != FlowControl.IndirectBranch) return false;
        if (fn.Any(i => i.Mnemonic is Mnemonic.Call or Mnemonic.Ret or Mnemonic.Retf)) return false;
        var arg0 = abi == NativeAbi.SysV ? Register.RDI : Register.RCX;
        var arg1 = abi == NativeAbi.SysV ? Register.RSI : Register.RDX;
        if (fn[0] is not { Mnemonic: Mnemonic.Mov } m0 || m0.Op0Register != arg0 || m0.Op1Register != arg1) return false;
        if (fn[1] is not { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryDisplacement64: 0 } m1
            || m1.Op0Register != arg1 || m1.MemoryBase != arg1) return false;
        if (fn[2] is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory, MemoryIndex: Register.None } m2
            || m2.MemoryBase != arg1) return false;
        var disp = (long)m2.MemoryDisplacement64;
        if (disp < vtableOffset || (disp - vtableOffset) % 16 != 0) return false;
        if (fn[3] is not { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryIndex: Register.None } m3
            || m3.Op0Register != arg1 || m3.MemoryBase != arg1
            || (long)m3.MemoryDisplacement64 != disp + 8) return false;
        if (fn[4] is not { Mnemonic: Mnemonic.Jmp, Op0Register: Register.RAX }) return false;
        fixedSlot = (int)((disp - vtableOffset) / 16);
        return true;
    }

    private static bool IsVirtOrFixedSlotTailCall(X64Disassembler disasm, ulong va, int vtableOffset, NativeAbi abi, out int fixedSlot)
    {
        fixedSlot = -1;
        if (IsVirtSlotTailCallInstructions(disasm.Disassemble(va, 0x60).Instructions, vtableOffset, abi, out _)) return true;
        return IsFixedSlotTailCallInstructions(disasm.Disassemble(va, 0x30).Instructions, vtableOffset, abi, out fixedSlot);
    }

    /// <summary>
    /// SysV <c>isinst</c> helper (optionally wrapped in a single Clang <c>fs:0x28</c> stack-canary trampoline):
    /// <c>test rdi,rdi; je null; mov rbx,rdi; mov rax,[rdi]; mov rdi,rsi; mov rsi,rax; call assignable; test al,al; cmovne rax,rbx; ret</c>.
    /// </summary>
    internal static bool IsSysVIsInst(X64Disassembler disasm, ulong va)
    {
        var fn = disasm.Disassemble(va, 0x50).Instructions;
        if (TryUnwrapSysVCanaryTrampoline(fn, out var targetVa))
            fn = disasm.Disassemble(targetVa, 0x60).Instructions;
        return IsSysVIsInstInstructions(fn);
    }

    internal static bool IsSysVIsInstInstructions(IReadOnlyList<Instruction> fn)
    {
        if (fn.Count is < 10 or > 30) return false;
        var hasNullTest = false;
        var hasKlassLoad = false;
        var hasCall = false;
        var hasCmovne = false;
        var hasRet = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if (ins.Mnemonic == Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == Register.RDI && ins.Op1Register == Register.RDI)
                hasNullTest = true;
            if (hasNullTest && ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory
                && ins.MemoryBase == Register.RDI && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0)
                hasKlassLoad = true;
            if (hasKlassLoad && ins.Mnemonic == Mnemonic.Call)
                hasCall = true;
            if (hasCall && ins.Mnemonic == Mnemonic.Cmovne && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                && ins.Op0Register == Register.RAX)
                hasCmovne = true;
            if (hasCmovne && ins.Mnemonic == Mnemonic.Ret)
                hasRet = true;
        }
        return hasNullTest && hasKlassLoad && hasCall && hasCmovne && hasRet;
    }

    /// <summary>
    /// Unwraps a Clang <c>fs:0x28</c> stack-canary forwarding trampoline:
    /// <c>push rax; mov rax,fs:0x28; mov [rsp],rax; [xor edx,edx]; call target; mov rcx,fs:0x28; cmp [rsp],rcx; jne fail; pop rcx; ret</c>.
    /// </summary>
    internal static bool TryUnwrapSysVCanaryTrampoline(IReadOnlyList<Instruction> fn, out ulong targetVa)
    {
        targetVa = 0;
        var i = 0;
        if (i + 5 >= fn.Count) return false;
        if (fn[i].Mnemonic != Mnemonic.Push || fn[i].Op0Register != Register.RAX) return false;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Mov, SegmentPrefix: Register.FS, MemoryDisplacement64: 0x28 }) return false;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemoryBase: Register.RSP, MemoryDisplacement64: 0 }) return false;
        i++;
        if (i < fn.Count && fn[i] is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && fn[i].Op0Register == fn[i].Op1Register && fn[i].Op0Register is Register.EDX or Register.RDX)
            i++;
        if (i + 4 >= fn.Count || fn[i] is not { Mnemonic: Mnemonic.Call, Op0Kind: OpKind.NearBranch64 or OpKind.NearBranch32 })
            return false;
        targetVa = fn[i].NearBranchTarget;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Mov, SegmentPrefix: Register.FS, MemoryDisplacement64: 0x28 }) return false;
        i++;
        if (fn[i] is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemoryBase: Register.RSP, MemoryDisplacement64: 0 }) return false;
        i++;
        if (fn[i].Mnemonic != Mnemonic.Jne) return false;
        i++;
        if (fn[i].Mnemonic != Mnemonic.Pop) return false;
        i++;
        return i < fn.Count && fn[i].Mnemonic == Mnemonic.Ret;
    }

    /// <summary>
    /// SysV <c>ClassInit</c> helper: <c>push rbx; mov rbx,rdi; call init; mov/cmp [rbx+initExcOff]; test/jne raise; mov rax,rbx; pop rbx; ret</c>.
    /// </summary>
    internal static bool IsSysVClassInit(X64Disassembler disasm, ulong va, int initExcOff) =>
        IsSysVClassInitInstructions(disasm.Disassemble(va, 0x40).Instructions, initExcOff);

    internal static bool IsSysVClassInitInstructions(IReadOnlyList<Instruction> fn, int initExcOff)
    {
        if (fn.Count is < 7 or > 18) return false;
        if (fn[0].Mnemonic != Mnemonic.Push || fn[0].Op0Register != Register.RBX) return false;
        if (fn[1] is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RBX, Op1Register: Register.RDI }) return false;
        if (fn[2].Mnemonic != Mnemonic.Call) return false;
        var checksExc = false;
        var returnsKlass = false;
        var hasRet = false;
        for (var i = 3; i < fn.Count; i++)
        {
            var ins = fn[i];
            if (ins.Mnemonic == Mnemonic.Int3) break;
            if ((ins.Mnemonic is Mnemonic.Mov or Mnemonic.Cmp)
                && ins.MemoryBase == Register.RBX && ins.MemoryIndex == Register.None
                && (long)ins.MemoryDisplacement64 == initExcOff)
                checksExc = true;
            if (checksExc && ins.Mnemonic == Mnemonic.Mov && ins.Op0Register == Register.RAX && ins.Op1Register == Register.RBX)
                returnsKlass = true;
            if (returnsKlass && ins.Mnemonic == Mnemonic.Ret)
                hasRet = true;
        }
        return checksExc && returnsKlass && hasRet;
    }

    private static bool IsVirtSlotCall(X64Disassembler disasm, ulong va, int vtableOffset)
    {
        var fn = disasm.Disassemble(va, 0x100).Instructions;
        if (fn.Count is < 6 or > 24) return false;
        var hasSlotLoad = false;
        var hasVtableRead = false;
        var hasIndirectCall = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Movzx && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryBase == Iced.Intel.Register.EBP && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement32 == 8)
                hasSlotLoad = true;
            if (ins.Op1Kind == Iced.Intel.OpKind.Memory && ins.MemoryIndexScale == 8 && (long)ins.MemoryDisplacement32 == vtableOffset)
                hasVtableRead = true;
            if (ins.FlowControl == Iced.Intel.FlowControl.IndirectCall)
                hasIndirectCall = true;
        }
        return hasSlotLoad && hasVtableRead && hasIndirectCall;
    }

    private static bool IsIfaceSlotCall(X64Disassembler disasm, ulong va, int ifaceCountOff, out ulong slowLookupVa)
    {
        slowLookupVa = 0;
        var fn = disasm.Disassemble(va, 0x180).Instructions;
        if (fn.Count is < 10 or > 45) return false;
        var hasIfaceCount = false;
        var hasSlotArg = false;
        var hasIndirectCall = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Movzx && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement64 == ifaceCountOff)
                hasIfaceCount = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Push && ins.Op0Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryBase == Iced.Intel.Register.EBP && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement32 == 8)
                hasSlotArg = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call && ins.Op0Kind is Iced.Intel.OpKind.NearBranch32 or Iced.Intel.OpKind.NearBranch64 && slowLookupVa == 0)
                slowLookupVa = ins.NearBranchTarget;
            if (ins.FlowControl == Iced.Intel.FlowControl.IndirectCall)
                hasIndirectCall = true;
        }
        return hasIfaceCount && hasSlotArg && hasIndirectCall;
    }

    /// <summary>
    /// Interface invoker that dispatches to the method itself: it walks the interface table (<c>[klass+interfaces_count]</c>),
    /// moves <c>this</c>/<c>MethodInfo*</c> into place and tail-jumps, so the body has an indirect branch and no return.
    /// </summary>
    private static bool IsIfaceTailDispatch(X64Disassembler disasm, ulong va, int ifaceCountOffset) =>
        IsIfaceTailDispatchInstructions(disasm.Disassemble(va, 0x180).Instructions, ifaceCountOffset);

    internal static bool IsIfaceTailDispatchInstructions(IReadOnlyList<Instruction> fn, int ifaceCountOffset)
    {
        if (fn.Count is < 10 or > 60) return false;
        var hasIfaceCount = false;
        var hasTailBranch = false;
        var hasCall = false;
        foreach (var ins in fn)
        {
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Int3) break;
            if (ins.Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) return false;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Movzx && ins.Op1Kind == Iced.Intel.OpKind.Memory
                && ins.MemoryIndex == Iced.Intel.Register.None && (long)ins.MemoryDisplacement64 == ifaceCountOffset)
                hasIfaceCount = true;
            if (ins.FlowControl == Iced.Intel.FlowControl.IndirectBranch) hasTailBranch = true;
            if (ins.Mnemonic == Iced.Intel.Mnemonic.Call) hasCall = true;
        }
        return hasIfaceCount && hasTailBranch && hasCall;
    }

    internal static int ProveInterfaceTailArity(IReadOnlyList<Instruction> instructions, int countOffset, int vtableOffset)
    {
        var body = instructions.TakeWhile(ins => ins.Mnemonic != Mnemonic.Int3).ToArray();
        if (body.Length is < 10 or > 60 || body.Any(ins => ins.FlowControl == FlowControl.Return)
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Movzx && ins.Op1Kind == OpKind.Memory
                && ins.MemoryIndex == Register.None && (long)ins.MemoryDisplacement64 == countOffset)
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
                && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0xB0)
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Add && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate32to64
                && (long)ins.GetImmediate(1) == vtableOffset)
            || !body.Any(ins => ins.Mnemonic == Mnemonic.Shl && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 4)
            || !body.Any(ins => ins.FlowControl == FlowControl.Call))
            return -1;

        var tail = Array.FindIndex(body, ins => ins.FlowControl == FlowControl.IndirectBranch);
        if (tail < 2 || body.Skip(tail + 1).Any(ins => ins.FlowControl == FlowControl.IndirectBranch))
            return -1;

        var factory = new InstructionInfoFactory();
        bool Writes(Instruction ins, Register register)
        {
            foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
                if (use.Register.GetFullRegister() == register
                    && use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                    return true;
            return false;
        }

        var lastRdx = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.RDX));
        if (lastRdx < 1 || body[lastRdx] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op0Register: Register.RDX }
            || body.Take(lastRdx).Any(ins => ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.NearBranchTarget > body[lastRdx].IP && ins.NearBranchTarget <= body[tail].IP))
            return -1;

        // The helper installs MethodInfo in the argument register after the last forwarded value.
        if (IsMethodInfoLoad(body[lastRdx], Register.RDX)) return 0;
        var lastR8 = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.R8));
        if (lastR8 < 0 || body[lastRdx] is not { Op1Kind: OpKind.Register, Op1Register: var saved }
            || saved is not (Register.RBX or Register.RBP or Register.RDI or Register.RSI or >= Register.R12 and <= Register.R15))
            return -1;

        var capture = Array.FindLastIndex(body, lastRdx - 1, ins => Writes(ins, saved));
        if (capture < 0 || body[capture] is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op0Register: var dst,
                Op1Kind: OpKind.Register, Op1Register: Register.R9 } || dst != saved
            || body.Take(capture).Any(ins => ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall || Writes(ins, Register.R9)))
            return -1;
        if (IsMethodInfoLoad(body[lastR8], Register.R8)) return 1;

        // A two-argument wrapper can forward its fifth incoming argument as a byte to R8D, and
        // install MethodInfo in R9. Prove the stack load addresses the incoming argument home.
        var lastR9 = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.R9));
        var lastRcx = Array.FindLastIndex(body, tail - 1, ins => Writes(ins, Register.RCX));
        if (lastR9 < 0 || !IsMethodInfoLoad(body[lastR9], Register.R9)
            || lastRcx < 1 || body[lastRcx] is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RCX,
                Op1Kind: OpKind.Register, Op1Register: var savedReceiver }
            || savedReceiver == saved
            || savedReceiver is not (Register.RBX or Register.RBP or Register.RDI or Register.RSI or >= Register.R12 and <= Register.R15)
            || body[lastR8] is not { Mnemonic: Mnemonic.Movzx, Op0Register: Register.R8D, Op1Kind: OpKind.Memory,
                MemoryBase: Register.RSP, MemoryIndex: Register.None, MemorySize: MemorySize.UInt8 }
            || body[tail] is not { Mnemonic: Mnemonic.Jmp, Op0Kind: OpKind.Memory, MemoryBase: Register.RAX,
                MemoryIndex: Register.None, MemoryDisplacement64: 0 })
            return -1;

        var receiverCapture = Array.FindLastIndex(body, lastRcx - 1, ins => Writes(ins, savedReceiver));
        var firstBind = Math.Min(Math.Min(lastR8, lastR9), Math.Min(lastRcx, lastRdx));
        if (receiverCapture < 0 || body[receiverCapture] is not { Mnemonic: Mnemonic.Mov,
                Op1Kind: OpKind.Register, Op1Register: Register.R8 }
            || body.Take(receiverCapture).Any(ins => ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall || Writes(ins, Register.R8))
            || body.Any(ins => ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && ins.NearBranchTarget > body[firstBind].IP && ins.NearBranchTarget <= body[tail].IP))
            return -1;

        const int fifthArgument = 0x28; // return address and four Win64 register homes
        var frameSize = 0L;
        var inPrologue = true;
        for (var i = 0; i < lastR8; i++)
        {
            var ins = body[i];
            if (ins.FlowControl != FlowControl.Next) inPrologue = false;
            if (inPrologue && ins is { Mnemonic: Mnemonic.Push, Op0Kind: OpKind.Register }) frameSize += 8;
            else if (inPrologue && ins is { Mnemonic: Mnemonic.Sub, Op0Register: Register.RSP,
                Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 } && (long)ins.GetImmediate(1) > 0)
                frameSize += (long)ins.GetImmediate(1);
            else if (ins.FlowControl == FlowControl.Call) continue; // the slow lookup returns at the same stack depth
            else if (Writes(ins, Register.RSP)) return -1;

            foreach (var use in factory.GetInfo(ins).GetUsedMemory())
                if (use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite
                    && (use.Base != Register.RSP || use.Index != Register.None
                        || (long)use.Displacement - frameSize + use.MemorySize.GetSize() > fifthArgument))
                    return -1;
        }
        return (long)body[lastR8].MemoryDisplacement64 == frameSize + fifthArgument ? 2 : -1;
    }

    private static bool IsMethodInfoLoad(in Instruction ins, Register dest) =>
        ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
            MemoryBase: Register.RAX, MemoryIndex: Register.None, MemoryDisplacement64: 8 } && ins.Op0Register == dest;

    private static bool IsArrayElementAddress(X64Disassembler disasm, ulong va, int arrayLenOffset)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x100).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }

            var retIdx = -1;
            for (var k = 0; k < Math.Min(fn.Count, 24); k++)
            {
                if (fn[k].Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) { retIdx = k; break; }
                if (fn[k].Mnemonic == Iced.Intel.Mnemonic.Call) return false;
            }
            if (retIdx < 2) return false;
            var retIp = fn[retIdx].IP;
            for (var k = 0; k < retIdx - 1; k++)
            {
                var cmp = fn[k];
                if (cmp.Mnemonic != Iced.Intel.Mnemonic.Cmp) continue;
                var memOp = cmp.Op0Kind == Iced.Intel.OpKind.Memory ? 0 : cmp.Op1Kind == Iced.Intel.OpKind.Memory ? 1 : -1;
                if (memOp < 0 || cmp.IsIPRelativeMemoryOperand || cmp.MemoryIndex != Iced.Intel.Register.None || (long)cmp.MemoryDisplacement64 != arrayLenOffset)
                    continue;
                var j = fn[k + 1];
                if (j.Mnemonic is Iced.Intel.Mnemonic.Jae or Iced.Intel.Mnemonic.Ja or Iced.Intel.Mnemonic.Jb or Iced.Intel.Mnemonic.Jbe
                    && j.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                    && j.NearBranchTarget > retIp)
                    return true;
            }
            return false;
        }
        return false;
    }

    private static bool IsArrayElementCopy(X64Disassembler disasm, ulong va, int arrayLenOffset, int arrayDataOffset)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var fn = disasm.Disassemble(va, 0x140).Instructions;
            if (fn.Count == 0) return false;
            if (fn.Count <= 2 && fn[0].Mnemonic == Iced.Intel.Mnemonic.Jmp && fn[0].Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32)
            { va = fn[0].NearBranchTarget; continue; }

            var retIdx = -1;
            for (var k = 0; k < fn.Count; k++)
            {
                if (fn[k].Mnemonic is Iced.Intel.Mnemonic.Ret or Iced.Intel.Mnemonic.Retf) { retIdx = k; break; }
                if (fn[k].Mnemonic == Iced.Intel.Mnemonic.Call) return false;
            }
            if (retIdx < 4) return false;
            var startIp = fn[0].IP;
            var retIp = fn[retIdx].IP;
            var hasBounds = false;
            var hasDataOffset = false;
            var hasStore = false;
            for (var k = 0; k < retIdx; k++)
            {
                var ins = fn[k];
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Jmp
                    && ins.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                    && (ins.NearBranchTarget < startIp || ins.NearBranchTarget > retIp))
                    return false;
                if (ins.Mnemonic is Iced.Intel.Mnemonic.Inc or Iced.Intel.Mnemonic.Dec && ins.Op0Kind == Iced.Intel.OpKind.Memory)
                    return false;
                if (ins.Mnemonic == Iced.Intel.Mnemonic.Cmp && k + 1 < retIdx)
                {
                    var memOp = ins.Op0Kind == Iced.Intel.OpKind.Memory ? 0 : ins.Op1Kind == Iced.Intel.OpKind.Memory ? 1 : -1;
                    if (memOp >= 0 && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Iced.Intel.Register.None
                        && (long)ins.MemoryDisplacement64 == arrayLenOffset)
                    {
                        var j = fn[k + 1];
                        if (j.Mnemonic is Iced.Intel.Mnemonic.Jae or Iced.Intel.Mnemonic.Ja or Iced.Intel.Mnemonic.Jb or Iced.Intel.Mnemonic.Jbe
                            && j.Op0Kind is Iced.Intel.OpKind.NearBranch64 or Iced.Intel.OpKind.NearBranch32
                            && j.NearBranchTarget > retIp)
                            hasBounds = true;
                    }
                }
                if ((ins.Mnemonic == Iced.Intel.Mnemonic.Add && ins.Op1Kind is Iced.Intel.OpKind.Immediate8 or Iced.Intel.OpKind.Immediate8to64 or Iced.Intel.OpKind.Immediate32 or Iced.Intel.OpKind.Immediate32to64
                        && (long)ins.GetImmediate(1) == arrayDataOffset)
                    || (ins.Op1Kind == Iced.Intel.OpKind.Memory && !ins.IsIPRelativeMemoryOperand && (long)ins.MemoryDisplacement64 >= arrayDataOffset))
                    hasDataOffset = true;
                if (ins.Op0Kind == Iced.Intel.OpKind.Memory && !ins.IsIPRelativeMemoryOperand && ins.MemoryBase != Iced.Intel.Register.RSP
                    && ins.Mnemonic is Iced.Intel.Mnemonic.Movups or Iced.Intel.Mnemonic.Movdqu or Iced.Intel.Mnemonic.Movaps or Iced.Intel.Mnemonic.Movsd or Iced.Intel.Mnemonic.Movq or Iced.Intel.Mnemonic.Mov)
                    hasStore = true;
            }
            return hasBounds && hasDataOffset && hasStore;
        }
        return false;
    }
}
