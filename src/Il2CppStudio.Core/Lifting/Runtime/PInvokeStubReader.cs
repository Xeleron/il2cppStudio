using System.Text;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// The arguments of the <c>[DllImport]</c> declaration an IL2CPP P/Invoke method was compiled from. Recovered values
/// are exactly what the source said: <see cref="Module"/> and <see cref="EntryPoint"/> are the strings the stub
/// passes to the resolver, and the three enums are the raw attribute arguments.
/// </summary>
public sealed record PInvokeImport(string Module, string EntryPoint, int CallConvention, int CharSet, bool ExactSpelling);

/// <summary>
/// Recovers a <c>[DllImport]</c> declaration from the bytes of its marshalling stub.
///
/// A managed <c>[DllImport] static extern</c> method has no body. IL2CPP compiles it to a stub whose first act is to
/// resolve the native entry point once and cache it:
///
/// <code>
///     mov  rax,[rip+CELL]          ; cached function pointer
///     test rax,rax
///     jne  CALL_IT
///     ...fill a PInvokeArguments on the stack...
///     lea  rcx,[that struct]
///     call il2cpp_codegen_resolve_pinvoke
///     mov  [rip+CELL],rax
///   CALL_IT: ...marshal the arguments, `call rax`, marshal the result...
/// </code>
///
/// The struct is libil2cpp's <c>PInvokeArguments</c> (il2cpp-pinvoke-support.h):
///
/// <code>
///     +0x00 moduleName.str     (Il2CppNativeChar*: UTF-16 on Windows)  +0x08 moduleName.length (characters)
///     +0x10 entryPoint.str     (char*)                                 +0x18 entryPoint.length
///     +0x20 callingConvention  (Il2CppCallConvention)                  +0x24 charSet (Il2CppCharSet)
///     +0x28 parameterSize                                              +0x2C isNoMangle (ExactSpelling)
/// </code>
///
/// Reading those eight stores back is the original declaration, where the lifted marshalling plumbing is compiler
/// output. The recovery is structural and address-free: an RSP-relative frame model tracks the stores (including
/// <c>mov r11,rsp</c> copies and adjacent dword fields the compiler fuses into one qword store), the resolver call is
/// the one whose RCX addresses a fully populated struct, and the instruction after it stores RAX into the
/// RIP-relative cache cell. Anything that does not prove all eight fields and both strings declines, so the caller
/// keeps its lifted body. Metadata cannot gate this: a <c>[DllImport]</c> method's <c>flags</c> carry no
/// <c>PInvokeImpl</c> bit in IL2CPP output, so the cache probe in the body is what selects candidates.
/// </summary>
public static partial class PInvokeStubReader
{
    private const int MaxInstructions = 200;
    private const int MaxWindowBytes = 2048;
    /// <summary>How far into a body the <c>mov/test/jne</c> cache probe may sit before the method is not a stub.</summary>
    private const int ProbeScanLimit = 24;
    /// <summary>How many instructions back from the branch its cached-pointer test may sit.</summary>
    private const int ProbeLookback = 10;

    /// <summary><c>PInvokeArguments</c> field offsets and widths, in declaration order.</summary>
    private static readonly (int Offset, int Size)[] Fields =
        [(0x00, 8), (0x08, 8), (0x10, 8), (0x18, 8), (0x20, 4), (0x24, 4), (0x28, 4), (0x2C, 1)];

    private enum Kind { Immediate, Frame, Pointer }

    /// <summary>A tracked value: an immediate, a byte offset from the entry RSP, or an absolute address.</summary>
    private readonly record struct Loc(Kind Kind, long Value);

    /// <summary>One inlined stub copy: the resolver it calls, where, the native call it ends in, the declaration
    /// its <c>PInvokeArguments</c> names, and the RIP-relative cell the resolved pointer is cached in.</summary>
    internal readonly record struct InlinedSite(ulong ResolverVa, ulong ResolverSite, ulong CallVa, PInvokeImport Import, ulong Cell);

    /// <summary>Decodes the <c>PInvokeArguments</c> of the marshalling stub at <paramref name="va"/>, or null.</summary>
    /// <param name="names">
    /// Resolves a code address to a symbol name. Used to tell IL2CPP's own marshalling helpers (native code in the
    /// image, which carry no managed name) from a managed method a wrapper calls around an inlined stub.
    /// </param>
    public static PInvokeImport? TryRead(VirtualReader reader, ulong va, Func<ulong, string?>? names = null) =>
        TryRead(reader, va, names, out _);

    /// <summary>As <see cref="TryRead(VirtualReader, ulong, Func<ulong, string?>?)"/>, also reporting the resolver it calls.</summary>
    public static PInvokeImport? TryRead(VirtualReader reader, ulong va, Func<ulong, string?>? names, out ulong resolverVa) =>
        TryRead(reader, va, names, out resolverVa, -1);

    internal static PInvokeImport? TryRead(VirtualReader reader, ulong va, Func<ulong, string?>? names, out ulong resolverVa,
        int tailArgumentMask, ulong stackArrays = 0)
    {
        resolverVa = 0;
        if (reader.PointerSize != 8) return null;   // the struct layout and the ABI below are the x64 marshaller's
        var mem = reader.SliceMemory(va, MaxWindowBytes);
        if (mem.Length < 16) return null;
        var decoder = Iced.Intel.Decoder.Create(64, new MemoryCodeReader(mem), va, DecoderOptions.None);
        var insns = new List<Instruction>(MaxInstructions);
        // The probe costs a decode of the whole window, so only a body that shows the cache probe near its start is
        // worth decoding past the prologue. That keeps this off every method of the image.
        var probed = false;
        for (var i = 0; i < MaxInstructions; i++)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid) break;
            insns.Add(ins);
            if (!probed && i >= 2 && IsCacheProbe(insns, i)) probed = true;
            if (!probed && i >= ProbeScanLimit) return null;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Int3 or Mnemonic.Ud2
                || (tailArgumentMask >= 0 && ins.FlowControl == FlowControl.IndirectBranch)) break;
        }
        if (!probed) return null;
        var found = new List<InlinedSite>(1);
        var import = Scan(reader, insns, names, found, requireTail: true, tailArgumentMask, stackArrays);
        if (found.Count > 0) resolverVa = found[0].ResolverVa;
        return import;
    }

    /// <summary>
    /// The marshalling stubs <em>inlined into</em> the body at <paramref name="va"/>, each with the address of the
    /// native call it ends in. A wrapper that the compiler inlined a stub into has the same probe, resolver call,
    /// argument building and native call as a stub body; what it also has is its own work after that call, so the
    /// pure-tail gate cannot apply. The resolver proof — a frame-built <c>PInvokeArguments</c> plus the cached store
    /// — is what identifies the sequence, exactly as for a stub body.
    /// </summary>
    public static List<(ulong ResolverVa, ulong CallVa, PInvokeImport Import)> FindInlined(VirtualReader reader, ulong va,
        Func<ulong, string?>? names = null)
    {
        if (reader.PointerSize != 8) return [];
        var mem = reader.SliceMemory(va, MaxWindowBytes);
        if (mem.Length < 16) return [];
        var body = X64Disassembler.DisassembleBytes(mem, va, reader.ImageBase, 64);
        return FindInlined(reader, body.Instructions, names).Select(site => (site.ResolverVa, site.CallVa, site.Import)).ToList();
    }

    internal static List<InlinedSite> FindInlined(VirtualReader reader, IReadOnlyList<Instruction> insns,
        Func<ulong, string?>? names)
    {
        var found = new List<InlinedSite>();
        if (reader.PointerSize != 8 || insns.Count == 0) return found;
        Scan(reader, insns, names, found, requireTail: false);
        return found;
    }

    /// <summary>
    /// The cached-pointer check every marshalling stub opens with, in either form MSVC emits:
    /// <c>mov r,[rip+cell]; test r,r; jne</c> (the pointer is kept) or <c>cmp qword [rip+cell],0; jne</c> (it is
    /// re-read through memory at the call).
    /// </summary>
    private static bool IsCacheProbe(List<Instruction> insns, int i)
    {
        if (insns[i].Mnemonic != Mnemonic.Jne) return false;
        // Between the test and the branch, and before the test, the compiler spills the incoming arguments to their
        // homes and zeroes the constants the struct is built from, so the shape is matched over a window rather than
        // by adjacency. This is only a candidate test: what makes a body a stub is the resolver call and its cached
        // store, which the scan below proves.
        for (var n = i - 1; n >= 0 && i - n <= ProbeLookback; n--)
        {
            var ins = insns[n];
            // cmp qword ptr [rip+cell], 0 ; jne
            if (ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory }
                && IsCell(ins) && TryImmediate(ins, 1, out var expected) && expected == 0)
                return true;
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Int3) return false;
            // mov r,[rip+cell] ; ... test r,r ; jne
            if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Register || ins.Op1Kind != OpKind.Memory
                || !IsCell(ins)) continue;
            var cached = ins.Op0Register.GetFullRegister();
            for (var m = n + 1; m < i; m++)
            {
                var t = insns[m];
                if (t.Mnemonic != Mnemonic.Test || t.Op0Kind != OpKind.Register || t.Op1Kind != OpKind.Register)
                    continue;
                if (t.Op0Register.GetFullRegister() == cached && t.Op1Register.GetFullRegister() == cached)
                    return true;
            }
        }
        return false;
    }

    /// <summary>An 8-byte access to a RIP-relative cell — the cached function pointer.</summary>
    private static bool IsCell(in Instruction ins) =>
        ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8;

    private static PInvokeImport? Scan(VirtualReader reader, IReadOnlyList<Instruction> insns, Func<ulong, string?>? names,
        List<InlinedSite> found, bool requireTail,
        int tailArgumentMask = -1, ulong stackArrays = 0)
    {
        var rsp = 0L;
        var regs = new Dictionary<Register, Loc>();
        var frame = new Dictionary<long, (int Size, Loc Value)>();
        PInvokeImport? first = null; // in collect mode the scan runs on; the first match is still the answer
        Instruction? previous = null;
        var segmentStart = 0;
        var needsEntry = false;
        var forwardSnapshots = requireTail ? null : new Dictionary<ulong, ScanSnapshot>();
        var limit = Math.Min(insns.Count, MaxInstructions);
        var end = insns[0].IP + MaxWindowBytes;
        while (limit > 0 && insns[limit - 1].NextIP > end) limit--;
        for (var k = 0; k < limit; k++)
        {
            var ins = insns[k];
            if (forwardSnapshots is not null)
            {
                var hasIncomingBranch = forwardSnapshots.Remove(ins.IP, out var incoming);
                if (needsEntry)
                {
                    if (!hasIncomingBranch) continue;
                    rsp = incoming!.Rsp;
                    regs.Clear();
                    foreach (var (reg, val) in incoming.Regs) regs[reg] = val;
                    frame.Clear();
                    foreach (var (off, val) in incoming.Frame) frame[off] = val;
                    needsEntry = false;
                    segmentStart = k;
                }
                else if (hasIncomingBranch)
                {
                    if (rsp != incoming!.Rsp)
                    {
                        regs.Clear();
                        frame.Clear();
                    }
                    else
                    {
                        foreach (var (reg, val) in regs.ToList())
                            if (!incoming.Regs.TryGetValue(reg, out var other) || other != val)
                                regs.Remove(reg);
                        foreach (var (off, val) in frame.ToList())
                            if (!incoming.Frame.TryGetValue(off, out var other) || other != val)
                                frame.Remove(off);
                    }
                }
                if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    && ins.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64
                    && ins.NearBranchTarget >= ins.NextIP && ins.NearBranchTarget < end)
                {
                    if (forwardSnapshots.TryGetValue(ins.NearBranchTarget, out var existing))
                        existing.MergeFrom(rsp, regs, frame);
                    else
                        forwardSnapshots[ins.NearBranchTarget] = new ScanSnapshot(rsp, regs, frame);
                }
            }
            var before = previous;
            previous = ins;
            switch (ins.Mnemonic)
            {
                // `test r,r ; jne CACHED`: the arm that falls through is the unresolved one, where r is zero -- and
                // the compiler reuses that register as the constant 0 for the struct stores.
                case Mnemonic.Jne when before is { Mnemonic: Mnemonic.Test } t
                                       && t.Op0Kind == OpKind.Register && t.Op1Kind == OpKind.Register
                                       && t.Op0Register.GetFullRegister() == t.Op1Register.GetFullRegister():
                    regs[t.Op0Register.GetFullRegister()] = new Loc(Kind.Immediate, 0);
                    continue;

                case Mnemonic.Push:
                    rsp -= 8;
                    frame.Remove(rsp);
                    continue;

                case Mnemonic.Pop:
                    rsp += 8;
                    if (ins.Op0Kind == OpKind.Register) regs.Remove(ins.Op0Register.GetFullRegister());
                    continue;

                case Mnemonic.Sub or Mnemonic.Add when ins.Op0Kind == OpKind.Register
                                                      && ins.Op0Register.GetFullRegister() == Register.RSP:
                    if (!TryImmediate(ins, 1, out var delta)) return null;
                    rsp += ins.Mnemonic == Mnemonic.Add ? delta : -delta;
                    continue;

                case Mnemonic.Ret or Mnemonic.Jmp or Mnemonic.Int3 or Mnemonic.Ud2:
                    if (forwardSnapshots is null) continue;
                    if (forwardSnapshots.Count == 0) return first;
                    needsEntry = true;
                    previous = null;
                    regs.Clear();
                    frame.Clear();
                    rsp = 0;
                    continue;

                case Mnemonic.Call when ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32:
                    if (Resolver(reader, insns, k, segmentStart, limit, regs, frame, names, requireTail, tailArgumentMask, stackArrays,
                            out var callIndex, out var cell) is { } import)
                    {
                        first ??= import;
                        found.Add(new(ins.NearBranchTarget, ins.IP, insns[callIndex].IP, import, cell));
                    }
                    foreach (var r in Volatile) regs.Remove(r);
                    continue;

                case Mnemonic.Call:
                    regs.Clear();
                    frame.Clear();
                    continue;

                case Mnemonic.Lea when ins.Op0Kind == OpKind.Register:
                    Track(regs, ins.Op0Register.GetFullRegister(), MemoryLoc(ins, rsp, regs));
                    continue;

                case Mnemonic.Mov when ins.Op0Kind == OpKind.Register:
                    Track(regs, ins.Op0Register.GetFullRegister(), SourceLoc(ins, rsp, regs));
                    continue;

                case Mnemonic.Mov when ins.Op0Kind == OpKind.Memory:
                    Store(ins, rsp, regs, frame);
                    continue;

                case Mnemonic.Xor or Mnemonic.Sub when ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                                                      && ins.Op0Register.GetFullRegister() == ins.Op1Register.GetFullRegister():
                    regs[ins.Op0Register.GetFullRegister()] = new Loc(Kind.Immediate, 0);
                    continue;

                default:
                    // Anything else: forget what its destination is, and distrust the frame if it wrote memory
                    // through an address we do not model.
                    if (ins.Op0Kind == OpKind.Register) regs.Remove(ins.Op0Register.GetFullRegister());
                    else if (ins.Op0Kind == OpKind.Memory && MemoryLoc(ins, rsp, regs)?.Kind is not Kind.Pointer) frame.Clear();
                    continue;
            }
        }
        return first;
    }

    /// <summary>The call at <paramref name="k"/> if RCX addresses a complete <c>PInvokeArguments</c>.</summary>
    private static PInvokeImport? Resolver(VirtualReader reader, IReadOnlyList<Instruction> insns, int k, int start, int limit,
        Dictionary<Register, Loc> regs, Dictionary<long, (int Size, Loc Value)> frame, Func<ulong, string?>? names,
        bool requireTail, int tailArgumentMask, ulong stackArrays, out int callIndex, out ulong cell)
    {
        callIndex = -1;
        cell = 0;
        if (!regs.TryGetValue(Register.RCX, out var rcx) || rcx.Kind != Kind.Frame) return null;
        var values = new Loc[Fields.Length];
        for (var i = 0; i < Fields.Length; i++)
        {
            if (Field(frame, rcx.Value + Fields[i].Offset, Fields[i].Size) is not { } v) return null;
            values[i] = v;
        }
        var (moduleName, moduleLength, entryName, entryLength) = (values[0], values[1], values[2], values[3]);
        if (moduleName.Kind != Kind.Pointer || entryName.Kind != Kind.Pointer) return null;
        if (moduleLength.Kind != Kind.Immediate || entryLength.Kind != Kind.Immediate) return null;
        for (var i = 4; i < Fields.Length; i++)
            if (values[i].Kind != Kind.Immediate) return null;
        var callConvention = (int)values[4].Value;
        if (callConvention is < 0 or > 4) return null;   // 5 is vararg, which no DllImport member can spell
        var module = ReadWide(reader, (ulong)moduleName.Value, moduleLength.Value);
        var entry = ReadNarrow(reader, (ulong)entryName.Value, entryLength.Value);
        if (module is null || entry is null) return null;
        // The resolved pointer is cached in a RIP-relative cell right after the call; the compiler may first move it
        // to another register. Requiring that store is what distinguishes the resolver from any other stack-consuming
        // call in the same shape.
        if (!CachedStore(insns, k, out var storeIndex, out cell)) return null;
        // Everything past the native call is marshalling of the result and the epilogue. When the stub was inlined
        // into a method that has its own work to do -- a wrapper that also writes a field, builds an exception or
        // calls into the managed world -- that work sits there, and replacing the method with a declaration would
        // delete it. Only a stub body becomes an extern.
        var call = NativeCall(insns, k, limit, allowJump: !requireTail);
        if (call is null && tailArgumentMask >= 0)
            call = NativeTailJump(reader, insns, k, storeIndex, rcx.Value, tailArgumentMask, stackArrays);
        else if (call is not null && requireTail && !Tail(insns, call.Value + 1, names))
            return null;
        else if (call is not null && !requireTail && (start != 0 || insns[call.Value].Mnemonic == Mnemonic.Jmp)
                 && !InlinedTransferProof(insns, start, k, storeIndex, cell, call.Value))
            return null;
        if (call is not { } targetIndex) return null;
        callIndex = targetIndex;
        return new PInvokeImport(module, entry, callConvention, (int)values[5].Value, values[7].Value != 0);
    }

    /// <summary>The indirect call through the resolved pointer: <c>call rax</c> or <c>call qword [rip+CELL]</c>.</summary>
    private static int? NativeCall(IReadOnlyList<Instruction> insns, int k, int limit, bool allowJump)
    {
        for (var n = k + 1; n < Math.Min(limit, k + 20); n++)
        {
            var ins = insns[n];
            if (ins.Mnemonic is Mnemonic.Ret or Mnemonic.Int3 or Mnemonic.Ud2 || (!allowJump && ins.Mnemonic == Mnemonic.Jmp)) return null;
            if (ins.Mnemonic is not (Mnemonic.Call or Mnemonic.Jmp)) continue;
            if (ins.Op0Kind == OpKind.Register) return n;
            if (ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand && ins.MemorySize.GetSize() == 8) return n;
            return null;
        }
        return null;
    }

    /// <summary>
    /// Whether the instructions from <paramref name="from"/> are only the epilogue and touches of the return value:
    /// register moves, stack slots, the epilogue itself, and the widening a small return type goes through. A stub
    /// body never does more than that after its call.
    /// </summary>
    private static bool Tail(IReadOnlyList<Instruction> insns, int from, Func<ulong, string?>? names)
    {
        for (var n = from; n < insns.Count; n++)
        {
            var ins = insns[n];
            // Only IL2CPP's own marshalling helpers may be called: they live in the image and carry no managed name.
            // A call to a managed method is the wrapper's own work, and a call through a register has no target at all.
            if (ins.Mnemonic == Mnemonic.Call)
            {
                if (names is null || ins.Op0Kind != OpKind.NearBranch64) return false;
                if (names(ins.NearBranchTarget) is { } target && target.Contains("::", StringComparison.Ordinal))
                    return false;
                continue;
            }
            switch (ins.Mnemonic)
            {
                case Mnemonic.Ret: return true;
                case Mnemonic.Nop or Mnemonic.Leave or Mnemonic.Pop: continue;
                case Mnemonic.Add or Mnemonic.Sub when ins.Op0Kind == OpKind.Register
                                                      && ins.Op0Register.GetFullRegister() == Register.RSP: continue;
                case Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movd or Mnemonic.Movq
                    or Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Cvtss2sd or Mnemonic.Cvtsd2ss
                    or Mnemonic.Cvttss2si or Mnemonic.Cvttsd2si or Mnemonic.Cvtsi2ss or Mnemonic.Cvtsi2sd
                    or Mnemonic.Shl or Mnemonic.Sar or Mnemonic.And or Mnemonic.Setne or Mnemonic.Sete
                    or Mnemonic.Test or Mnemonic.Cmp or Mnemonic.Xor when IsRegisterOrStackAccess(ins): continue;
                default: return false;
            }
        }
        return false;
    }

    /// <summary>
    /// An instruction that only touches registers and the frame, or normalizes an immediate. A store through any other
    /// address -- an object field, a static -- is a method writing state, which a stub body never does.
    /// </summary>
    private static bool IsRegisterOrStackAccess(in Instruction ins)
    {
        if (ins.Op0Kind == OpKind.Memory) return IsFrameMemory(ins);
        if (ins.Op0Kind != OpKind.Register) return false;
        return ins.Op1Kind != OpKind.Memory || IsFrameMemory(ins);
    }

    /// <summary>An access to a slot of the stub's own frame.</summary>
    private static bool IsFrameMemory(in Instruction ins) =>
        ins.MemoryIndex == Register.None && ins.MemoryBase.GetFullRegister() == Register.RSP;

    private static bool CachedStore(IReadOnlyList<Instruction> insns, int k, out int storeIndex, out ulong cell)
    {
        storeIndex = -1;
        cell = 0;
        for (var n = k + 1; n < Math.Min(insns.Count, k + 4); n++)
        {
            var ins = insns[n];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand
                && ins.Op1Kind == OpKind.Register && ins.Op1Register.GetFullRegister() == Register.RAX
                && ins.MemorySize.GetSize() == 8)
            {
                storeIndex = n;
                cell = ins.IPRelativeMemoryAddress;
                return true;
            }
            if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Register || ins.Op1Kind != OpKind.Register
                || ins.Op1Register.GetFullRegister() != Register.RAX)
                return false;
        }
        return false;
    }

    /// <summary>Collect-mode proof for a call on an alternate path or an inlined tail jump:
    /// the same cell is probe-loaded before the resolver and branched to
    /// just past the cached store, no other RIP-relative cell is written between probe and resolver, and
    /// between the store and the jump there is only epilogue/argument marshalling with RAX still holding
    /// the resolved pointer. The pure-stub path keeps its stricter argument-forwarding proof
    /// (<see cref="NativeTailJump"/>); this gate exists because <c>FindInlined</c> has no parameter mask.</summary>
    private static bool InlinedTransferProof(IReadOnlyList<Instruction> insns, int start, int resolver, int store, ulong cell, int transfer)
    {
        var target = insns[transfer];
        var operandOk = target.Op0Kind == OpKind.Register && target.Op0Register == Register.RAX
            || target.Op0Kind == OpKind.Memory && IsCell(target) && target.IPRelativeMemoryAddress == cell;
        if (!operandOk) return false;
        var load = -1;
        var joined = false;
        for (var i = start; i < resolver; i++)
        {
            var ins = insns[i];
            if (load < 0 && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && IsCell(ins) && ins.IPRelativeMemoryAddress == cell)
                load = i;
            if (ins.Mnemonic == Mnemonic.Jne && ins.NearBranchTarget == insns[store].NextIP)
            {
                if (start == 0) joined = true;
                else if (load >= 0 && i > load + 1 && i - load <= ProbeLookback)
                {
                    var probe = insns[load].Op0Register;
                    var test = insns[i - 1];
                    if (target.Op0Kind == OpKind.Register && probe != target.Op0Register
                        || test.Mnemonic != Mnemonic.Test || test.Op0Register != probe || test.Op1Register != probe)
                        return false;
                    for (var step = load + 1; step < i - 1; step++)
                    {
                        var between = insns[step];
                        if (between.FlowControl != FlowControl.Next || between.Op0Kind == OpKind.Register
                            && between.Op0Register.GetFullRegister() == probe) return false;
                    }
                    joined = true;
                }
            }
        }
        if (load < 0 || !joined) return false;
        for (var i = load + 1; i < resolver; i++)
        {
            var ins = insns[i];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand)
                return false;
        }
        for (var i = store + 1; i < transfer; i++)
        {
            var ins = insns[i];
            if (ins.FlowControl != FlowControl.Next)
                return false;
            if (ins.Op0Kind == OpKind.Register && ins.Op0Register.GetFullRegister() == Register.RAX
                && !(ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand
                    && ins.IPRelativeMemoryAddress == cell))
                return false;
            if (!IsTailClean(ins)) return false;
        }
        return true;
    }

    /// <summary>An instruction allowed between the cached store and an inlined tail jump: epilogue and
    /// argument marshalling only — register/frame touches (as in <see cref="Tail"/>) plus the marshalling
    /// forms a call target would need (index-free data loads, <c>lea</c>, conditional move).</summary>
    private static bool IsTailClean(in Instruction ins)
    {
        if (IsRegisterOrStackAccess(ins)) return true;
        if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Leave) return true;
        if (ins.Mnemonic is Mnemonic.Cmove && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register) return true;
        if (ins.Mnemonic is Mnemonic.Test && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register) return true;
        return ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Lea
            && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Memory && ins.MemoryIndex == Register.None
            && ins.SegmentPrefix == Register.None && !ins.IsIPRelativeMemoryOperand;
    }

    private static void Store(Instruction ins, long rsp, Dictionary<Register, Loc> regs,
        Dictionary<long, (int Size, Loc Value)> frame)
    {
        var size = ins.MemorySize.GetSize();
        var at = MemoryLoc(ins, rsp, regs);
        if (at is not { } dst) { frame.Clear(); return; }
        if (dst.Kind == Kind.Pointer) return;                     // a static, which the frame model does not track
        if (dst.Kind != Kind.Frame || size == 0) { frame.Clear(); return; }
        foreach (var off in frame.Keys.Where(o => o < dst.Value + size && dst.Value < o + frame[o].Size).ToList())
            frame.Remove(off);
        var value = ValueLoc(ins, rsp, regs, size);
        if (value is { } v) frame[dst.Value] = (size, v);
    }

    /// <summary>The value a store writes: an immediate masked to the store width, or an 8-byte pointer.</summary>
    private static Loc? ValueLoc(Instruction ins, long rsp, Dictionary<Register, Loc> regs, int size)
    {
        if (ins.Op1Kind == OpKind.Register)
        {
            if (!regs.TryGetValue(ins.Op1Register.GetFullRegister(), out var r)) return null;
            return r.Kind switch
            {
                Kind.Immediate => new Loc(Kind.Immediate, Mask(r.Value, size)),
                Kind.Pointer when size == 8 => r,
                _ => null,
            };
        }
        if (ins.Op1Kind == OpKind.Memory) return null;
        return TryImmediate(ins, 1, out var imm) ? new Loc(Kind.Immediate, Mask(imm, size)) : null;
    }

    /// <summary>The value a register is loaded with, or null when it is not one the model can name.</summary>
    private static Loc? SourceLoc(Instruction ins, long rsp, Dictionary<Register, Loc> regs)
    {
        if (ins.Op1Kind == OpKind.Register)
        {
            var src = ins.Op1Register.GetFullRegister();
            if (src == Register.RSP) return new Loc(Kind.Frame, rsp);
            return regs.TryGetValue(src, out var v) ? v : null;
        }
        if (TryImmediate(ins, 1, out var imm)) return new Loc(Kind.Immediate, imm);
        return ins.Op1Kind == OpKind.Memory ? MemoryLoc(ins, rsp, regs) : null;
    }

    private static void Track(Dictionary<Register, Loc> regs, Register dst, Loc? value)
    {
        if (value is { } v) regs[dst] = v;
        else regs.Remove(dst);
    }

    /// <summary>
    /// The address a memory operand names: absolute for RIP-relative and absolute-displacement forms, an entry-RSP
    /// offset for RSP-relative and for a register holding one, and null when the base is untracked.
    /// </summary>
    private static Loc? MemoryLoc(Instruction ins, long rsp, Dictionary<Register, Loc> regs)
    {
        if (ins.MemoryIndex != Register.None) return null;
        var disp = ins.IsIPRelativeMemoryOperand ? (long)ins.IPRelativeMemoryAddress : (long)ins.MemoryDisplacement64;
        var b = ins.MemoryBase;
        if (b == Register.None || b == Register.RIP) return new Loc(Kind.Pointer, disp);
        if (b == Register.RSP) return new Loc(Kind.Frame, rsp + disp);
        if (!regs.TryGetValue(b.GetFullRegister(), out var baseLoc)) return null;
        if (baseLoc.Kind == Kind.Frame) return new Loc(Kind.Frame, baseLoc.Value + disp);
        return baseLoc.Kind == Kind.Immediate ? null : new Loc(Kind.Pointer, baseLoc.Value + disp);
    }

    /// <summary>
    /// The value stored at <paramref name="off"/> as a field of <paramref name="want"/> bytes: an exact store, or a
    /// slice of a wider immediate store (the compiler fuses adjacent dword fields, <c>mov qword [rsp+44h],1</c>).
    /// </summary>
    private static Loc? Field(Dictionary<long, (int Size, Loc Value)> frame, long off, int want)
    {
        if (frame.TryGetValue(off, out var exact) && exact.Size == want) return exact.Value;
        foreach (var (o, (size, value)) in frame)
        {
            if (o > off || off + want > o + size || value.Kind != Kind.Immediate) continue;
            var shift = 8 * (int)(off - o);
            var slice = want >= 8 ? value.Value >> shift : (value.Value >> shift) & ((1L << (8 * want)) - 1);
            return new Loc(Kind.Immediate, slice);
        }
        return null;
    }

    /// <summary><paramref name="length"/> UTF-16LE characters at <paramref name="ptr"/>, NUL-terminated, printable ASCII.</summary>
    private static string? ReadWide(VirtualReader reader, ulong ptr, long length)
    {
        if (length is <= 0 or > 260) return null;
        var raw = reader.Slice(ptr, (int)(2 * length) + 2);
        if (raw.Length != 2 * length + 2 || raw[^1] != 0 || raw[^2] != 0) return null;
        var body = raw[..(int)(2 * length)];
        for (var i = 1; i < body.Length; i += 2)
            if (body[i] != 0) return null;
        return Printable(body[..], 2);
    }

    /// <summary><paramref name="length"/> ASCII bytes at <paramref name="ptr"/>, NUL-terminated, printable.</summary>
    private static string? ReadNarrow(VirtualReader reader, ulong ptr, long length)
    {
        if (length is <= 0 or > 512) return null;
        var raw = reader.Slice(ptr, (int)length + 1);
        return raw.Length == length + 1 && raw[^1] == 0 ? Printable(raw[..^1], 1) : null;
    }

    private static string? Printable(ReadOnlySpan<byte> bytes, int step)
    {
        var sb = new StringBuilder(bytes.Length / step);
        for (var i = 0; i < bytes.Length; i += step)
        {
            var c = bytes[i];
            if (c is < 0x20 or >= 0x7F) return null;
            sb.Append((char)c);
        }
        return sb.Length == 0 ? null : sb.ToString();
    }

    private static bool TryImmediate(in Instruction ins, int op, out long value)
    {
        value = ins.GetOpKind(op) switch
        {
            OpKind.Immediate8 or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate8to64 =>
                unchecked((sbyte)ins.GetImmediate(op)),
            OpKind.Immediate16 => unchecked((short)ins.GetImmediate(op)),
            OpKind.Immediate32 or OpKind.Immediate32to64 => unchecked((int)ins.GetImmediate(op)),
            OpKind.Immediate64 => unchecked((long)ins.GetImmediate(op)),
            _ => long.MinValue,
        };
        return value != long.MinValue;
    }

    private static long Mask(long value, int size) =>
        size >= 8 ? value : size <= 0 ? 0 : value & ((1L << (8 * size)) - 1);

    private sealed class ScanSnapshot(long rsp, Dictionary<Register, Loc> regs, Dictionary<long, (int Size, Loc Value)> frame)
    {
        public long Rsp = rsp;
        public readonly Dictionary<Register, Loc> Regs = new(regs);
        public readonly Dictionary<long, (int Size, Loc Value)> Frame = new(frame);

        public void MergeFrom(long rsp, Dictionary<Register, Loc> regs, Dictionary<long, (int Size, Loc Value)> frame)
        {
            if (Rsp != rsp)
            {
                Regs.Clear();
                Frame.Clear();
                return;
            }
            foreach (var (reg, val) in Regs.ToList())
                if (!regs.TryGetValue(reg, out var other) || other != val)
                    Regs.Remove(reg);
            foreach (var (off, val) in Frame.ToList())
                if (!frame.TryGetValue(off, out var other) || other != val)
                    Frame.Remove(off);
        }
    }

    /// <summary>Registers the x64 calling convention lets a call clobber.</summary>
    private static readonly Register[] Volatile =
        [Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10, Register.R11];
}
