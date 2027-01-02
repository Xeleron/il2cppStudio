using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Config;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>A basic block of native instructions.</summary>
public sealed class NativeBlock
{
    public int Start { get; init; }
    public int End { get; set; }
    public ulong Va { get; init; }
    public CilInstructionLabel Label { get; } = new();
    public List<NativeBlock> Successors { get; } = [];
    public List<NativeBlock> Predecessors { get; } = [];
    public HashSet<Register> Use { get; } = [];
    public HashSet<Register> Def { get; } = [];
    public HashSet<Register> LiveIn { get; } = [];
    public HashSet<Register> LiveOut { get; } = [];

    /// <summary>Block is `call ThrowHelper; int3` (NullCheck / bounds check failure path) — implicit in CIL.</summary>
    public bool IsTrap { get; set; }

    /// <summary>Block consists only of int3 alignment padding.</summary>
    public bool IsPadding { get; set; }

    /// <summary>False when proved unreachable from entry and the CFG has no unresolved indirect branch.</summary>
    public bool IsEntryReachable { get; set; } = true;
}

public sealed record X64JumpTable(Register IndexRegister, ulong[] Targets, ulong DefaultTargetVa);

/// <summary>
/// A proven interface dispatch entry at a join: the fast-path stub computes
/// <c>klass + vtable + (interface offset + slot) * entry size</c> while the
/// slow path returns the same entry from the interface lookup helper, so the
/// entry register holds the vtable entry for <paramref name="Slot"/> of
/// interface type <paramref name="InterfaceType"/> on the receiver in
/// <paramref name="ReceiverRegister"/> on both arms. Without this, provenance
/// is lost at the join and a tail jump through the entry declines.
/// </summary>
public sealed record InterfaceEntryJoin(Register EntryRegister, Register ReceiverRegister, int InterfaceType, int Slot);

/// <summary>
/// Control-flow graph of one native function: leaders, blocks, IL2CPP runtime plumbing detection and
/// backward register liveness (used to decide which registers must be spilled to locals at block ends).
/// </summary>
public sealed class BlockGraph
{
    public IReadOnlyList<Instruction> Instructions { get; }
    public List<NativeBlock> Blocks { get; } = [];
    public HashSet<int> Elided { get; } = [];
    public Dictionary<int, X64JumpTable> JumpTables { get; } = [];
    public Dictionary<int, TypeTestBranch> TypeTestBranches { get; } = [];
    public Dictionary<int, TypeTestResult> TypeTestResults { get; } = [];
    public Dictionary<int, TypeTestCast> TypeTestCasts { get; } = [];
    public Dictionary<int, Register> TypeTestCaptures { get; } = [];
    /// <summary>Proven interface dispatch entries keyed by the join instruction index.</summary>
    public Dictionary<int, InterfaceEntryJoin> InterfaceEntryJoins { get; } = [];
    public int ElidedGuards { get; private set; }
    internal bool HasUnresolvedIndirectBranch { get; private set; }
    internal IReadOnlyList<Register> ReturnRegs => _returnRegs;
    private readonly Dictionary<ulong, int> _indexOfVa = [];
    private readonly Dictionary<ulong, NativeBlock> _blockAt = [];
    private readonly HashSet<int> _elidedColdStarts = [];
    private readonly Func<ulong, Runtime.RuntimeHelperKind> _helperKind;
    private readonly Func<ulong, bool>? _isInterfaceLookup;
    private readonly Func<ulong, bool> _isManagedCall;
    private readonly bool _elideColdGuards;
    private readonly Register[] _returnRegs;
    private readonly Func<Instruction, Register[]> _callReads;
    private readonly IReadOnlyCollection<ulong>? _extraLeaderVas;

    public BlockGraph(IReadOnlyList<Instruction> instructions, Il2CppRegistration reg, Func<ulong, Runtime.RuntimeHelperKind>? helperKind = null,
        Register returnReg = Register.RAX, Func<Instruction, Register[]>? callReads = null, Register[]? returnRegs = null,
        Func<ulong, bool>? isManagedCall = null, bool elideColdGuards = true,
        IReadOnlySet<int>? preElided = null, int preElidedGuards = 0,
        Func<ulong, MetadataUsage?>? tryGetUsage = null,
        ulong typeHierarchyOffset = InlinedTypeTestRecovery.DefaultTypeHierarchyOffset,
        ulong typeHierarchyDepthOffset = InlinedTypeTestRecovery.DefaultTypeHierarchyDepthOffset,
        IReadOnlyCollection<ulong>? extraLeaderVas = null,
        Func<ulong, bool>? isInterfaceLookup = null,
        int elementClassOffset = MemoryResolver.ElementClassOffset64)
    {
        Instructions = instructions;
        _helperKind = helperKind ?? (_ => Runtime.RuntimeHelperKind.Unknown);
        _isManagedCall = isManagedCall ?? (_ => false);
        _elideColdGuards = elideColdGuards;
        _returnRegs = returnRegs ?? (returnReg == Register.None ? [] : [returnReg]);
        _callReads = callReads ?? (_ => CallArgs);
        _extraLeaderVas = extraLeaderVas;
        _isInterfaceLookup = isInterfaceLookup;
        for (var i = 0; i < instructions.Count; i++) _indexOfVa[instructions[i].IP] = i;
        if (preElided is { Count: > 0 })
        {
            Elided.UnionWith(preElided);
            ElidedGuards += preElidedGuards;
        }
        FindMetadataInitGuards(reg);
        CountInitFlagStores(reg);
        if (Diagnostics.ShapeCounters.Enabled) CountGlobalConsumerShapes(reg);
        ElideInlineClassInitGuards(reg);
        FindInterfaceOffsetLoops(reg, tryGetUsage);
        FindJumpTables(reg);
        if (tryGetUsage is not null && InlinedTypeTestRecovery.Recover(this, tryGetUsage, typeHierarchyOffset, typeHierarchyDepthOffset, IsTrapTargetVa) is > 0 and var typeTests)
            ElidedGuards += typeTests;
        if (InlinedTypeTestRecovery.RecoverInlinedStelemCovarianceChecks(this, elementClassOffset, typeHierarchyOffset, typeHierarchyDepthOffset, _helperKind, IsTrapTargetVa) is > 0 and var stelemChecks)
            ElidedGuards += stelemChecks;
        BuildFlowAndLiveness();
        if (ArgumentLocations.Abi == NativeAbi.Win64)
        {
            var barrierFlags = new HashSet<ulong>();
            var barrierTables = new HashSet<ulong>();
            for (var pass = 0; pass < 64; pass++)
            {
                var barriers = InlineWriteBarrier.Elide(this, reg.Reader, _helperKind, barrierFlags, barrierTables);
                if (barriers <= 0) break;
                ElidedGuards += barriers;
                Blocks.Clear();
                _blockAt.Clear();
                BuildFlowAndLiveness();
            }
            for (var pass = 0; pass < 8; pass++)
            {
                var deadLoads = InlineWriteBarrier.ElideDeadBarrierGlobals(this, barrierFlags, barrierTables);
                if (deadLoads <= 0) break;
                Blocks.Clear();
                _blockAt.Clear();
                BuildFlowAndLiveness();
            }
        }
    }

    private void BuildFlowAndLiveness()
    {
        HasUnresolvedIndirectBranch = BuildBlocks();
        MarkTraps();
        foreach (var b in Blocks)
            foreach (var s in b.Successors.Distinct())
                s.Predecessors.Add(b);
        if (_elideColdGuards)
            PruneUnreachableColdBlocks(skipAlignmentNops: !HasUnresolvedIndirectBranch);
        if (Diagnostics.ShapeCounters.Enabled) CountOrphanLayoutForms();
        ComputeLiveness();
    }

    /// <summary>
    /// Orphan-block predecessor evidence: for a reachable non-trap block
    /// with no recorded predecessor, what the layout-previous block ends
    /// with. A fallthrough-capable terminator (conditional branch, call,
    /// plain instruction) whose successor list omits the orphan means the
    /// predecessor edge was dropped by construction; a return/jump/trap
    /// terminator means entry really is from elsewhere (handler, indirect
    /// target) and no layout predecessor proof exists. Counts only.
    /// </summary>
    private void CountOrphanLayoutForms()
    {
        for (var i = 1; i < Blocks.Count; i++)
        {
            var block = Blocks[i];
            if (block.Predecessors.Count != 0 || !block.IsEntryReachable || block.IsTrap || block.IsPadding)
                continue;
            var prev = Blocks[i - 1];
            var last = prev.End > prev.Start ? Instructions[prev.End - 1] : default;
            var form = prev.IsTrap ? "prev-trap"
                : prev.IsPadding ? "prev-padding"
                : last.FlowControl switch
                {
                    FlowControl.ConditionalBranch => "prev-conditional",
                    FlowControl.UnconditionalBranch => "prev-jump",
                    FlowControl.IndirectBranch => "prev-indirect-jump",
                    FlowControl.Return => "prev-return",
                    FlowControl.Call or FlowControl.IndirectCall => "prev-call",
                    FlowControl.Interrupt => "prev-interrupt",
                    _ => "prev-fallthrough",
                };
            var adjacent = prev.End == block.Start;
            Diagnostics.ShapeCounters.Hit(
                $"orphan-layout:{form}:adjacent{(adjacent ? "yes" : "no")}"
                + $":prevsucc{Math.Min(prev.Successors.Count, 4)}"
                + $":succ{Math.Min(block.Successors.Count, 4)}");
        }
    }

    /// <summary>Registers a call instruction actually reads as arguments (signature-aware).</summary>
    internal Register[] CallReads(in Instruction ins) => _callReads(ins);

    private Runtime.RuntimeHelperKind CallKind(in Instruction ins) =>
        ins.FlowControl == FlowControl.Call && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 ? _helperKind(ins.NearBranchTarget) : Runtime.RuntimeHelperKind.Unknown;

    private bool IsNoReturnCall(in Instruction ins) => CallKind(ins) is Runtime.RuntimeHelperKind.Raise or Runtime.RuntimeHelperKind.ThrowHelper;

    /// <summary>Calls that only build/raise a runtime exception (no user-visible work).</summary>
    private bool IsRuntimeExceptionCall(in Instruction ins) => CallKind(ins) is Runtime.RuntimeHelperKind.Raise or Runtime.RuntimeHelperKind.ThrowHelper
        or Runtime.RuntimeHelperKind.ExceptionFactory or Runtime.RuntimeHelperKind.MetadataInit;

    public NativeBlock? BlockAt(ulong va) => _blockAt.GetValueOrDefault(va);

    /// <summary>True when <paramref name="candidate"/> lies on a cycle in the CFG (reachable back from its own successors).</summary>
    internal bool IsLoopHeader(NativeBlock candidate)
    {
        if (candidate.Predecessors.Count == 0 || candidate.Successors.Count == 0)
            return false;
        var visited = new HashSet<NativeBlock>();
        var stack = new Stack<NativeBlock>();
        foreach (var succ in candidate.Successors)
        {
            if (ReferenceEquals(succ, candidate)) return true;
            if (visited.Add(succ)) stack.Push(succ);
        }
        while (stack.Count > 0)
        {
            var cur = stack.Pop();
            foreach (var succ in cur.Successors)
            {
                if (ReferenceEquals(succ, candidate)) return true;
                if (visited.Add(succ)) stack.Push(succ);
            }
        }
        return false;
    }

    public bool TryIndexOf(ulong va, out int index) => _indexOfVa.TryGetValue(va, out index);

    /// <summary>
    /// <c>if (!s_Il2CppMethodInitialized) { il2cpp_codegen_initialize_runtime_metadata(&amp;X_var); s_Il2CppMethodInitialized = true; }</c>
    /// compiles to <c>cmp byte [rip+flag],0 / jcc / lea rcx,[usage] / call init / mov byte [rip+flag],1</c>.
    /// The compare, branch, init calls and flag store are runtime plumbing with no CIL counterpart.
    /// </summary>
    private static ulong DirectGlobalAddr(in Instruction ins)
    {
        if (ins.IsIPRelativeMemoryOperand) return ins.IPRelativeMemoryAddress;
        if (ArgumentLocations.PointerSize == 4 && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 != 0)
            return ins.MemoryDisplacement32;
        return 0;
    }

    private static bool IsMemoryFenceOrNop(in Instruction ins) =>
        ins.Mnemonic == Mnemonic.Nop
        // `lock or [rsp], 0` and the register form `lock or [rsp], reg` are the same
        // compiler memory-fence idiom: an atomic read-modify-write of the dead
        // top-of-stack scratch slot. The value ORed in is unobservable either way —
        // the slot is outgoing-argument scratch at this point — so the register
        // form needs no zero proof for the register. A non-locked OR, or any other
        // displacement, is a real store and declines.
        || (ins.Mnemonic == Mnemonic.Or && ins.HasLockPrefix && ins.Op0Kind == OpKind.Memory
            && ins.MemoryBase == Register.RSP && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 == 0
            && (ins.Op1Kind == OpKind.Register
                || ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 && ins.GetImmediate(1) == 0));

    private const RflagsBits ArithmeticFlags = RflagsBits.OF | RflagsBits.SF | RflagsBits.ZF
        | RflagsBits.AF | RflagsBits.CF | RflagsBits.PF;

    /// <summary>
    /// Instructions the compiler may interleave between a guard compare and its branch.
    /// They execute on both paths and are kept verbatim when the guard is elided, so the
    /// obligations are only: arithmetic flags (the compare result) are preserved, control
    /// falls through, and the flag cell itself is not touched (its value is the guard's
    /// own state; reading it here would observe the elided store). SSE arithmetic and
    /// shuffles satisfy this exactly like the SSE moves already allowed.
    /// </summary>
    private static bool CanSkipBetweenCmpAndBranch(in Instruction ins, ulong flag) =>
        (ins.RflagsModified & ArithmeticFlags) == 0
        && ins.FlowControl == FlowControl.Next
        && (flag == 0 || DirectGlobalAddr(ins) != flag)
        && ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd
            or Mnemonic.Lea or Mnemonic.Nop or Mnemonic.Push
            or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movss or Mnemonic.Movsd
            or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Movq or Mnemonic.Movd
            or Mnemonic.Unpcklps or Mnemonic.Unpckhps or Mnemonic.Shufps or Mnemonic.Pxor
            or Mnemonic.Xorps or Mnemonic.Xorpd
            or Mnemonic.Cvtdq2ps or Mnemonic.Cvtps2pd or Mnemonic.Cvtpd2ps
            or Mnemonic.Cvtss2sd or Mnemonic.Cvtsd2ss
            or Mnemonic.Addss or Mnemonic.Addsd or Mnemonic.Subss or Mnemonic.Subsd
            or Mnemonic.Mulss or Mnemonic.Mulsd or Mnemonic.Divss or Mnemonic.Divsd
            or Mnemonic.Minss or Mnemonic.Maxss or Mnemonic.Minsd or Mnemonic.Maxsd;

    private int FindBranchAfterCmp(int cmpIndex, ulong flag, Register flagReg = Register.None)
    {
        var limit = Math.Min(Instructions.Count, cmpIndex + 32);
        for (var b = cmpIndex + 1; b < limit; b++)
        {
            var ins = Instructions[b];
            if (ins.FlowControl == FlowControl.ConditionalBranch)
                return ins.Mnemonic is Mnemonic.Jne or Mnemonic.Je ? b : -1;
            if (!CanSkipBetweenCmpAndBranch(ins, flag))
                return -1;
            // Kept-verbatim interleaved instructions must not touch the
            // flag register: a write overwrites the proven value, a read
            // observes the elided load. The one exception is the
            // mov reg8, 1 definition, kept verbatim by design.
            if (flagReg != Register.None && InstructionTouchesReg(ins, flagReg)
                && !(ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                    && ins.Op0Register.GetFullRegister() == flagReg
                    && ins.GetOpKind(1) is OpKind.Immediate8 or OpKind.Immediate8to32
                    && ins.GetImmediate(1) == 1))
            {
                Diagnostics.ShapeCounters.Hit("init-guard-decline:interleaved-touch");
                return -1;
            }
        }
        return -1;
    }

    private void FindMetadataInitGuards(Il2CppRegistration reg)
    {
        for (var pass = 0; pass < 2; pass++)
        for (var i = 0; i + 1 < Instructions.Count; i++)
        {
            if (Elided.Contains(i)) continue;
            var c = Instructions[i];
            // Load-test spelling of the same guard: movzx reg, byte [flag] /
            // test reg, reg / jne skip / lea usage / call init / mov byte
            // [flag], 1. The flag cell, the tested register and the branch
            // target must all agree, and the branch-target proof below still
            // requires only usage/init pairs between branch and flag store.
            if (c.Mnemonic == Mnemonic.Movzx && c.MemorySize == MemorySize.UInt8
                && c.Op0Kind == OpKind.Register && c.Op1Kind == OpKind.Memory
                && DirectGlobalAddr(c) is var loadFlag and not 0)
            {
                var flagReg = c.Op0Register.GetFullRegister();
                var flagVolatile = ArgumentLocations.Abi == NativeAbi.Win32
                    ? flagReg is Register.RAX or Register.RCX or Register.RDX
                    : flagReg is Register.RAX or Register.RCX or Register.RDX or >= Register.R8 and <= Register.R11;
                var testIdx = -1;
                var scanEnd = Math.Min(Instructions.Count, i + 24);
                for (var t = i + 1; t < scanEnd; t++)
                {
                    var x = Instructions[t];
                    if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                        && x.Op0Register.GetFullRegister() == flagReg && x.Op1Register.GetFullRegister() == flagReg)
                    {
                        testIdx = t;
                        break;
                    }
                    if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                    {
                        if (flagVolatile) break;
                        continue;
                    }
                    if (x.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Return)
                        break;
                    if (DirectGlobalAddr(x) == loadFlag || InstructionTouchesReg(x, flagReg))
                        break;
                }
                if (testIdx >= 0)
                {
                    var loadBrIndex = FindBranchAfterCmp(testIdx, loadFlag, flagReg);
                    Diagnostics.ShapeCounters.Hit(
                        $"init-guard-loadtest:branch{(loadBrIndex >= 0 ? Instructions[loadBrIndex].Mnemonic.ToString() : "none")}");
                    if (loadBrIndex >= 0 && TryElideMetadataGuardToBranchTarget(reg, i, loadBrIndex, loadFlag))
                    {
                        Elided.Add(testIdx);
                        ElidedGuards++;
                    }
                    else if (loadBrIndex >= 0 && TryElidePairedInitFlagGuards(reg, i, testIdx, loadBrIndex, loadFlag))
                    {
                        ElidedGuards += 2;
                    }
                    continue;
                }
            }
            // Win32 MSVC register-cached flag load: mov bl, byte [flag]; ... (up to 8 unrelated insns) ... test bl, bl; jne skip
            if (ArgumentLocations.Abi == NativeAbi.Win32
                && c.Mnemonic == Mnemonic.Mov && c.MemorySize == MemorySize.UInt8
                && c.Op0Kind == OpKind.Register && c.Op0Register.IsGPR8() && c.Op1Kind == OpKind.Memory
                && DirectGlobalAddr(c) is var w32Flag and not 0)
            {
                var flagReg = c.Op0Register.GetFullRegister();
                var flagVolatile = flagReg is Register.RAX or Register.RCX or Register.RDX;
                var testIdx = -1;
                var scanEnd = Math.Min(Instructions.Count, i + 24);
                for (var t = i + 1; t < scanEnd; t++)
                {
                    var x = Instructions[t];
                    if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                    {
                        if (flagVolatile) break;
                        continue;
                    }
                    if (x.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Return)
                        break;
                    if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                        && x.Op0Register.GetFullRegister() == flagReg && x.Op1Register.GetFullRegister() == flagReg)
                    {
                        testIdx = t;
                        break;
                    }
                    if (InstructionTouchesReg(x, flagReg)) break;
                }
                if (testIdx >= 0 && FindBranchAfterCmp(testIdx, w32Flag) is >= 0 and var w32Br
                    && Instructions[w32Br].Mnemonic == Mnemonic.Jne
                    && _indexOfVa.TryGetValue(Instructions[w32Br].NearBranchTarget, out var w32End)
                    && w32End > w32Br + 3
                    && TryElideWin32MetadataGuard(reg, testIdx, w32Br, w32End, w32Flag, i))
                {
                    ElidedGuards++;
                    continue;
                }
            }
            if (c.Mnemonic == Mnemonic.Movzx && c.MemorySize == MemorySize.UInt8
                && c.Op0Kind == OpKind.Register && c.Op1Kind == OpKind.Memory
                && DirectGlobalAddr(c) != 0)
                Diagnostics.ShapeCounters.Hit(
                    $"init-guard-loadtest-decline:next={Instructions[i + 1].Mnemonic}"
                    + $":next2={(i + 2 < Instructions.Count ? Instructions[i + 2].Mnemonic.ToString() : "end")}");
            if (c.Mnemonic != Mnemonic.Cmp || c.MemorySize != MemorySize.UInt8 || c.Op0Kind != OpKind.Memory)
                continue;
            var flag = DirectGlobalAddr(c);
            if (flag == 0) continue;
            var brIndex = FindBranchAfterCmp(i, flag);
            if (brIndex < 0) continue;
            if (c.Op1Kind == OpKind.Register && c.Op1Register.IsGPR8())
            {
                if (TryElideMetadataGuardToBranchTarget(reg, i, brIndex, flag))
                    ElidedGuards++;
                continue;
            }
            if (c.Op1Kind != OpKind.Immediate8 || c.Immediate8 != 0) continue;
            // A large method can initialize more metadata cells than fit in the legacy look-ahead window.
            if (ArgumentLocations.Abi == NativeAbi.Win64 && TryElideMetadataGuardToBranchTarget(reg, i, brIndex, flag))
            {
                ElidedGuards++;
                continue;
            }
            var br = Instructions[brIndex];
            if (_elideColdGuards && br.Mnemonic == Mnemonic.Je && _indexOfVa.TryGetValue(br.NearBranchTarget, out var coldStart) && coldStart > brIndex)
            {
                if (TryElideColdMetadataGuard(i, brIndex, coldStart, flag))
                    ElidedGuards++;
                continue;
            }
            if (br.Mnemonic != Mnemonic.Jne) continue;
            if (ArgumentLocations.Abi == NativeAbi.Win32
                && _indexOfVa.TryGetValue(br.NearBranchTarget, out var w32SkipEnd)
                && w32SkipEnd > brIndex + 3
                && TryElideWin32MetadataGuard(reg, i, brIndex, w32SkipEnd, flag))
            {
                ElidedGuards++;
                continue;
            }
            var limit = Math.Min(Instructions.Count, brIndex + 64);
            if (_indexOfVa.TryGetValue(br.NearBranchTarget, out var skipEnd) && skipEnd > brIndex)
                limit = Math.Min(limit, skipEnd);
            for (var j = brIndex + 1; j < limit; j++)
            {
                var s = Instructions[j];
                if (s.Mnemonic != Mnemonic.Mov || DirectGlobalAddr(s) != flag || s.Op0Kind != OpKind.Memory)
                    continue;
                Elided.Add(i);
                Elided.Add(brIndex);
                Elided.Add(j);
                for (var k = brIndex + 1; k < j; k++)
                {
                    var x = Instructions[k];
                    var ga = DirectGlobalAddr(x);
                    if (ga == 0 && ArgumentLocations.PointerSize == 4 && x.Mnemonic == Mnemonic.Push
                        && x.Op0Kind is OpKind.Immediate32 or OpKind.Immediate8to32)
                        ga = unchecked((uint)x.GetImmediate(0));
                    var isUsageLea = ga != 0 && reg.MetadataUsages.ContainsKey(ga)
                        && (x.Mnemonic == Mnemonic.Lea || ArgumentLocations.PointerSize == 4 && x.Mnemonic is Mnemonic.Push or Mnemonic.Mov);
                    if (isUsageLea || IsMemoryFenceOrNop(x) || x.FlowControl is FlowControl.ConditionalBranch or FlowControl.Call
                        || ArgumentLocations.PointerSize == 4 && x.Mnemonic == Mnemonic.Add && x.Op0Kind == OpKind.Register && x.Op0Register == Register.ESP)
                        Elided.Add(k);
                }
                ElidedGuards++;
                break;
            }
        }
    }

    /// <summary>
    /// Ceiling instrument for init-flag stores the guard elision did not claim:
    /// a byte store of 1 to a direct global, classified by whether a compare/test
    /// of the same cell, a conditional branch, a metadata-usage lea and an init
    /// call appear in the preceding window. Generic shapes only; a store is
    /// elidable only when the guard proof (same flag tested, init helper called)
    /// is complete, so this sizes which proof element is missing.
    /// </summary>
    private void CountInitFlagStores(Il2CppRegistration reg)
    {
        if (!Diagnostics.ShapeCounters.Enabled) return;
        for (var i = 0; i < Instructions.Count; i++)
        {
            if (Elided.Contains(i)) continue;
            var s = Instructions[i];
            if (s.Mnemonic != Mnemonic.Mov || s.Op0Kind != OpKind.Memory
                || s.MemorySize != MemorySize.UInt8 || s.Op1Kind != OpKind.Immediate8 || s.Immediate8 != 1)
                continue;
            var flag = DirectGlobalAddr(s);
            if (flag == 0) continue;
            var test = "none";
            var branch = "none";
            var branchIndex = -1;
            var loadForm = "none";
            var initCall = false;
            var usageLea = false;
            var managedCall = false;
            for (var j = i - 1; j >= 0 && j >= i - 256; j--)
            {
                var x = Instructions[j];
                if (DirectGlobalAddr(x) == flag && x.Op0Kind == OpKind.Memory
                    && x.Mnemonic is Mnemonic.Cmp or Mnemonic.Test)
                    test = x.Mnemonic == Mnemonic.Cmp
                        ? x.Op1Kind == OpKind.Register ? "cmp-reg" : "cmp-imm" : "test";
                if (DirectGlobalAddr(x) == flag && x.Op1Kind == OpKind.Memory
                    && x.Mnemonic is Mnemonic.Movzx or Mnemonic.Mov)
                    loadForm = x.Mnemonic.ToString();
                if (branch == "none" && x.FlowControl == FlowControl.ConditionalBranch)
                {
                    branch = x.Mnemonic.ToString();
                    branchIndex = j;
                }
                if (x.FlowControl == FlowControl.Call)
                {
                    if (CallKind(x) == Runtime.RuntimeHelperKind.MetadataInit) initCall = true;
                    else if (x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                             && _isManagedCall(x.NearBranchTarget)) managedCall = true;
                }
                if (x.Mnemonic == Mnemonic.Lea && reg.MetadataUsages.ContainsKey(DirectGlobalAddr(x)))
                    usageLea = true;
            }
            var targetRelation = "none";
            if (branchIndex >= 0 && _indexOfVa.TryGetValue(Instructions[branchIndex].NearBranchTarget, out var target))
                targetRelation = target == i + 1 ? "store+1" : target > i + 1 ? "after-store" : target == i ? "at-store" : "before-store";
            Diagnostics.ShapeCounters.Hit(
                $"init-flag-store:test={test}:load={loadForm}:branch={branch}:target={targetRelation}"
                + $":dist{(branchIndex < 0 ? "none" : i - branchIndex <= 16 ? "near" : i - branchIndex <= 64 ? "mid" : "far")}"
                + $":initcall{(initCall ? "yes" : "no")}"
                + $":usagelea{(usageLea ? "yes" : "no")}:managedcall{(managedCall ? "yes" : "no")}");
        }
    }

    /// <summary>
    /// Consumer shapes of declined global cells (writable, not a recovered
    /// metadata-usage slot): what the surrounding code does with the cell.
    /// A guard compare feeding a branch and an init call is boilerplate with
    /// a proof path; a value flowing into arithmetic or a call argument is
    /// runtime state with no managed identity and declines. Generic
    /// categories only; no cell address leaves this method.
    /// </summary>
    private void CountGlobalConsumerShapes(Il2CppRegistration reg)
    {
        var cells = new Dictionary<ulong, HashSet<int>>();
        for (var i = 0; i < Instructions.Count; i++)
        {
            if (Elided.Contains(i)) continue;
            var ins = Instructions[i];
            var va = DirectGlobalAddr(ins);
            if (va == 0 || reg.MetadataUsages.ContainsKey(va)) continue;
            var reader = reg.Reader;
            if (!reader.IsWritableData(va) || reader.IsMapped(va)) continue;
            var size = ins.MemorySize.GetSize();
            if (size is not (4 or 8)) continue;
            if (!cells.TryGetValue(va, out var sizes)) cells[va] = sizes = [];
            sizes.Add(size);

            var other = ins.OpCount < 2 ? "none"
                : ins.GetOpKind(0) == OpKind.Memory && ins.GetOpKind(1) == OpKind.Register ? "store-reg"
                : ins.GetOpKind(1) is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
                    or OpKind.Immediate32to64 or OpKind.Immediate64
                    ? ins.GetImmediate(1) == 0 ? "imm0" : "imm"
                : ins.GetOpKind(0) == OpKind.Register ? "load-reg"
                : "other";
            var next = i + 1 < Instructions.Count ? Instructions[i + 1].Mnemonic.ToString() : "end";
            var windowCall = "none";
            var windowBranch = "none";
            for (var j = i + 1; j < Instructions.Count && j <= i + 8; j++)
            {
                var x = Instructions[j];
                if (windowBranch == "none" && x.FlowControl == FlowControl.ConditionalBranch)
                    windowBranch = x.Mnemonic.ToString();
                if (windowCall == "none" && x.FlowControl == FlowControl.Call)
                    windowCall = x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
                        ? _isManagedCall(x.NearBranchTarget) ? "managed" : CallKind(x).ToString()
                        : "indirect";
                if (x.FlowControl is FlowControl.Return or FlowControl.UnconditionalBranch) break;
            }
            Diagnostics.ShapeCounters.Hit(
                $"global-consumer:{ins.Mnemonic}:size{size}:other={other}:next={next}"
                + $":call={windowCall}:branch={windowBranch}");
            // Whole-program pairing aggregation: a store writes the cell
            // (memory destination), anything else reads it. Method identity
            // is the entry address, internal to the aggregation only.
            var isStore = ins.Op0Kind == OpKind.Memory
                && ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movups or Mnemonic.Movaps
                    or Mnemonic.Xchg or Mnemonic.Inc or Mnemonic.Dec or Mnemonic.Add
                    or Mnemonic.Sub or Mnemonic.And or Mnemonic.Or or Mnemonic.Xor;
            if (Instructions.Count > 0)
                GlobalCellPairing.Record(va, Instructions[0].IP, isStore, size, other,
                    isStore ? StoredValueShape(reg, i, ins, other) : "",
                    isStore ? "" : $"next{next}:call{windowCall}:branch{windowBranch}");
        }
        if (cells.Count > 0)
        {
            var sizeSet = string.Join("+", cells.Values.SelectMany(s => s).Distinct().Order());
            Diagnostics.ShapeCounters.Hit(
                $"global-method:cells{Math.Min(cells.Count, 4)}:sizes{sizeSet}");
        }
    }

    /// <summary>
    /// Generic shape of the value a declined-global store writes, traced
    /// back through register moves within a short window: a constant, a
    /// metadata-usage address or load, a field/slot load, a call result, an
    /// entry argument register, or an unnamed definition. Pairing this with
    /// each reader's use is the stored-value typing step; the shape alone
    /// proves no cell identity.
    /// </summary>
    private string StoredValueShape(Il2CppRegistration reg, int storeIndex, in Instruction store, string other)
    {
        if (other is "imm0" or "imm") return other == "imm0" ? "const-zero" : "const";
        if (store.OpCount < 2 || store.GetOpKind(1) != OpKind.Register)
            return $"store-{store.Mnemonic}";
        var wanted = store.Op1Register.GetFullRegister();
        for (var depth = 0; depth < 4; depth++)
        {
            var found = false;
            for (var j = storeIndex - 1; j >= 0 && j >= storeIndex - 32; j--)
            {
                if (Elided.Contains(j)) continue;
                var x = Instructions[j];
                if (x.FlowControl == FlowControl.Call)
                {
                    if (wanted == Register.RAX)
                        return _isManagedCall(x.NearBranchTarget)
                            ? "call-result:managed" : $"call-result:{CallKind(x)}";
                    continue;
                }
                if (x.Op0Kind != OpKind.Register
                    || x.Op0Register.GetFullRegister() != wanted) continue;
                found = true;
                switch (x.Mnemonic)
                {
                    case Mnemonic.Xor when x.Op1Kind == OpKind.Register
                        && x.Op1Register.GetFullRegister() == wanted:
                        return "const-zero";
                    case Mnemonic.Mov when x.GetOpKind(1) is OpKind.Immediate8
                        or OpKind.Immediate8to32 or OpKind.Immediate32
                        or OpKind.Immediate32to64 or OpKind.Immediate64:
                        return x.GetImmediate(1) == 0 ? "const-zero" : "const";
                    case Mnemonic.Lea when x.IsIPRelativeMemoryOperand:
                        return reg.MetadataUsages.TryGetValue(x.IPRelativeMemoryAddress, out var leaUsage)
                            ? $"lea-usage:{leaUsage.Kind}" : "lea-global";
                    case Mnemonic.Lea:
                        return x.MemoryBase is Register.RSP or Register.RBP
                            ? "lea-slot" : "lea-field";
                    case Mnemonic.Mov when x.Op1Kind == OpKind.Register:
                        wanted = x.Op1Register.GetFullRegister();
                        storeIndex = j;
                        break;
                    case Mnemonic.Mov when x.Op1Kind == OpKind.Memory && x.IsIPRelativeMemoryOperand:
                        return reg.MetadataUsages.TryGetValue(x.IPRelativeMemoryAddress, out var loadUsage)
                            ? $"load-usage:{loadUsage.Kind}" : "load-global";
                    case Mnemonic.Mov when x.Op1Kind == OpKind.Memory:
                        return x.MemoryBase is Register.RSP or Register.RBP
                            ? "load-slot" : "load-field";
                    default:
                        return $"def:{x.Mnemonic}";
                }
                break;
            }
            if (!found)
                return wanted is Register.RCX or Register.RDX or Register.R8 or Register.R9
                    ? "entry-arg-reg" : "entry-other-reg";
        }
        return "reg-chain";
    }

    private bool TryElideColdMetadataGuard(int guardIndex, int brIndex, int coldStart, ulong flag)
    {
        var coldLimit = Math.Min(Instructions.Count, coldStart + 128);
        var flagStore = -1;
        for (var j = coldStart; j < coldLimit; j++)
        {
            var s = Instructions[j];
            if (s.Mnemonic == Mnemonic.Mov && DirectGlobalAddr(s) == flag && s.Op0Kind == OpKind.Memory)
            {
                flagStore = j;
                break;
            }
        }
        if (flagStore < 0) return false;

        // Scan the cold stub before eliding anything: the guard may only be dropped when the stub
        // is pure init plumbing ending in a jump back into the hot body. A managed call in the stub
        // (e.g. a base-constructor call) is real work — eliding the guard would make the stub
        // unreachable and PruneUnreachableColdBlocks would delete the call.
        var tailLimit = Math.Min(Instructions.Count, flagStore + 12);
        var coldEnd = -1;
        for (var t = coldStart; t < tailLimit; t++)
        {
            var x = Instructions[t];
            if (x.FlowControl == FlowControl.Call)
            {
                if (x.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32) || _isManagedCall(x.NearBranchTarget))
                    return false;
                continue;
            }
            if (x.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (_indexOfVa.TryGetValue(x.NearBranchTarget, out var back) && back > brIndex && back < coldStart)
                    coldEnd = t;
                break;
            }
            if (x.FlowControl == FlowControl.ConditionalBranch)
            {
                if (!_indexOfVa.TryGetValue(x.NearBranchTarget, out var back) || back <= brIndex || back >= coldStart)
                    return false;
                continue;
            }
            if (x.FlowControl != FlowControl.Next) return false;
        }
        if (coldEnd < coldStart) return false;
        Elided.Add(guardIndex);
        Elided.Add(brIndex);
        _elidedColdStarts.Add(coldStart);
        for (var k = coldStart; k <= coldEnd; k++) Elided.Add(k);
        return true;
    }

    private bool TryElideMetadataGuardToBranchTarget(Il2CppRegistration reg, int start, int brIndex, ulong flag)
    {
        var branch = Instructions[brIndex];
        if (branch.Mnemonic != Mnemonic.Jne || !_indexOfVa.TryGetValue(branch.NearBranchTarget, out var end)
            || end < brIndex + 4)
            return false;
        var store = Instructions[end - 1];
        if (store.Mnemonic != Mnemonic.Mov || store.Op0Kind != OpKind.Memory || store.MemorySize != MemorySize.UInt8
            || DirectGlobalAddr(store) != flag)
            return false;
        // The flag store writes 1 either as an immediate or through a byte
        // register the guard itself set to 1 (interleaved between compare
        // and branch, where it is kept, or inside the arm, where it is
        // elided with the store). A register form declines unless that
        // definition is the nearest write, no call clobbers it on the way
        // to the store, and nothing reads it after the join before a
        // rewrite — otherwise the value stored is not proven to be 1, or
        // eliding its definition would be observable.
        var flagDef = -1;
        if (store.Op1Kind == OpKind.Register)
        {
            if (!TryProveFlagRegisterOne(store.Op1Register.GetFullRegister(), start, end, out flagDef))
                return false;
            Diagnostics.ShapeCounters.Hit("init-guard:register-flag-store");
        }
        else if (store.Op1Kind != OpKind.Immediate8 || store.Immediate8 != 1)
            return false;

        var pairs = 0;
        var keep = new List<int>();
        var i = brIndex + 1;
        while (i < end - 1)
        {
            if (i == flagDef || IsMemoryFenceOrNop(Instructions[i]))
            {
                i++;
                continue;
            }
            var load = Instructions[i];
            // A load of the just-initialized usage cell into a register is
            // the value the guarded path exists to produce: keep the load
            // unconditional (the cell is initialized on every path once the
            // guard is elided) and elide only guard, init pairs and store.
            if (load.Mnemonic == Mnemonic.Mov && load.Op0Kind == OpKind.Register
                && load.Op1Kind == OpKind.Memory && load.IsIPRelativeMemoryOperand
                && reg.MetadataUsages.ContainsKey(DirectGlobalAddr(load)))
            {
                if (store.Op1Kind == OpKind.Register
                    && load.Op0Register.GetFullRegister() == store.Op1Register.GetFullRegister())
                {
                    Diagnostics.ShapeCounters.Hit("init-guard-decline:usage-load-clobber");
                    return false;
                }
                keep.Add(i);
                i++;
                continue;
            }
            if (i + 1 >= end - 1 || load.Mnemonic != Mnemonic.Lea || load.Op0Kind != OpKind.Register
                || load.Op0Register != ArgumentLocations.FirstIntRegister || !reg.MetadataUsages.ContainsKey(DirectGlobalAddr(load))
                || CallKind(Instructions[i + 1]) != Runtime.RuntimeHelperKind.MetadataInit)
            {
                Diagnostics.ShapeCounters.Hit(
                    $"init-guard-decline:at={load.Mnemonic}:next={(i + 1 < end - 1 ? Instructions[i + 1].Mnemonic.ToString() : "store")}"
                    + $":pairs{pairs}:span{end - brIndex}");
                var ga = DirectGlobalAddr(load);
                Diagnostics.ShapeCounters.Hit(
                    $"init-guard-decline-detail:at={load.Mnemonic}:op0={load.Op0Kind}:op1={load.Op1Kind}"
                    + $":size{load.MemorySize}:global={(ga == 0 ? "none" : ga == flag ? "flag" : reg.MetadataUsages.ContainsKey(ga) ? "usage" : "other")}"
                    + $":iprel{(load.IsIPRelativeMemoryOperand ? "yes" : "no")}");
                return false;
            }
            pairs++;
            i += 2;
        }
        if (pairs == 0) return false;
        Elided.Add(start);
        Elided.Add(brIndex);
        for (var k = brIndex + 1; k < end; k++)
            if (!keep.Contains(k)) Elided.Add(k);
        return true;
    }

    /// <summary>
    /// Elides a paired init-flag guard where the compiler hoists one byte load
    /// (<c>movzx reg, byte [flag]</c>), runs Guard #1 (writing <c>mov reg8, 1; mov [flag], reg8</c>),
    /// and reuses <c>reg</c> in Guard #2 (<c>test reg8, reg8; jne L2; ...; mov byte [flag], 1</c>)
    /// before <c>reg</c> is dead or overwritten. Both guard arms must pass the strict pure-init-guard
    /// proof (only usage leas, MetadataInit calls, optional usage loads kept unconditional, fences/nops,
    /// and the flag store — never managed calls or side effects).
    /// </summary>
    private bool TryElidePairedInitFlagGuards(Il2CppRegistration reg, int loadIndex, int test1Index, int br1Index, ulong flag)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoPairedInitGuard)) return false;
        var load = Instructions[loadIndex];
        var fullReg = load.Op0Register.GetFullRegister();
        var br1 = Instructions[br1Index];
        if (br1.Mnemonic != Mnemonic.Jne || !_indexOfVa.TryGetValue(br1.NearBranchTarget, out var end1)
            || end1 < br1Index + 4)
            return false;
        // Guard #1 must end with mov [flag], reg8 where reg8 was set to 1 inside the arm.
        var store1 = Instructions[end1 - 1];
        if (store1.Mnemonic != Mnemonic.Mov || store1.Op0Kind != OpKind.Memory || store1.MemorySize != MemorySize.UInt8
            || DirectGlobalAddr(store1) != flag || store1.Op1Kind != OpKind.Register
            || store1.Op1Register.GetFullRegister() != fullReg)
            return false;
        if (!TryProveFlagRegisterOneNoLiveness(fullReg, loadIndex, end1, out var flagDef1))
            return false;
        var keep1 = new List<int>();
        if (!TryProvePureInitArm(reg, br1Index + 1, end1 - 1, flagDef1, flag, keep1, fullReg))
            return false;

        // Scan forward from end1 (bounded window) for Guard #2 testing the same unmodified register.
        var volatileReg = fullReg is Register.RAX or Register.RCX or Register.RDX
            or Register.R8 or Register.R9 or Register.R10 or Register.R11;
        var scanLimit = Math.Min(Instructions.Count, end1 + 24);
        var test2Index = -1;
        for (var j = end1; j < scanLimit; j++)
        {
            var x = Instructions[j];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (volatileReg) return false;
                continue;
            }
            if (x.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Return)
                return false;
            if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                && x.Op0Register.GetFullRegister() == fullReg && x.Op1Register.GetFullRegister() == fullReg)
            {
                test2Index = j;
                break;
            }
            // Any read or write of fullReg between Guard #1 and Guard #2 disqualifies pairing.
            if (InstructionTouchesReg(x, fullReg)) return false;
        }
        if (test2Index < 0) return false;

        var br2Index = FindBranchAfterCmp(test2Index, flag, fullReg);
        if (br2Index < 0) return false;
        var br2 = Instructions[br2Index];
        if (br2.Mnemonic != Mnemonic.Jne || !_indexOfVa.TryGetValue(br2.NearBranchTarget, out var end2)
            || end2 < br2Index + 4)
            return false;
        var store2 = Instructions[end2 - 1];
        if (store2.Mnemonic != Mnemonic.Mov || store2.Op0Kind != OpKind.Memory || store2.MemorySize != MemorySize.UInt8
            || DirectGlobalAddr(store2) != flag)
            return false;
        var flagDef2 = -1;
        if (store2.Op1Kind == OpKind.Register)
        {
            if (!TryProveFlagRegisterOneNoLiveness(store2.Op1Register.GetFullRegister(), test2Index, end2, out flagDef2))
                return false;
        }
        else if (store2.Op1Kind != OpKind.Immediate8 || store2.Immediate8 != 1)
            return false;

        var keep2 = new List<int>();
        if (!TryProvePureInitArm(reg, br2Index + 1, end2 - 1, flagDef2, flag, keep2, fullReg))
            return false;

        // Require fullReg to be dead (overwritten before read, or clobbered by a call if volatile) after end2.
        if (!IsRegDeadFrom(fullReg, end2))
            return false;

        Elided.Add(loadIndex);
        Elided.Add(test1Index);
        Elided.Add(br1Index);
        for (var k = br1Index + 1; k < end1; k++)
            if (!keep1.Contains(k)) Elided.Add(k);
        Elided.Add(test2Index);
        Elided.Add(br2Index);
        for (var k = br2Index + 1; k < end2; k++)
            if (!keep2.Contains(k)) Elided.Add(k);
        return true;
    }

    private bool TryProvePureInitArm(Il2CppRegistration reg, int from, int toExclusive, int flagDef, ulong flag, List<int> keep, Register flagReg = Register.None)
    {
        var pairs = 0;
        var i = from;
        while (i < toExclusive)
        {
            if (i == flagDef || IsMemoryFenceOrNop(Instructions[i]))
            {
                i++;
                continue;
            }
            var load = Instructions[i];
            if (load.Mnemonic == Mnemonic.Mov && load.Op0Kind == OpKind.Register
                && load.Op1Kind == OpKind.Memory && load.IsIPRelativeMemoryOperand
                && reg.MetadataUsages.ContainsKey(DirectGlobalAddr(load)))
            {
                // A kept load into the flag register clobbers the proven
                // 1 before the flag store / second guard test.
                if (flagReg != Register.None && load.Op0Register.GetFullRegister() == flagReg)
                {
                    Diagnostics.ShapeCounters.Hit("init-guard-decline:usage-load-clobber");
                    return false;
                }
                keep.Add(i);
                i++;
                continue;
            }
            if (i + 1 >= toExclusive || load.Mnemonic != Mnemonic.Lea || load.Op0Kind != OpKind.Register
                || load.Op0Register != ArgumentLocations.FirstIntRegister || !reg.MetadataUsages.ContainsKey(DirectGlobalAddr(load))
                || CallKind(Instructions[i + 1]) != Runtime.RuntimeHelperKind.MetadataInit)
                return false;
            pairs++;
            i += 2;
        }
        return pairs > 0;
    }

    private bool TryProveFlagRegisterOneNoLiveness(Register full, int start, int end, out int defIndex)
    {
        defIndex = -1;
        var volatileReg = full is Register.RAX or Register.RCX or Register.RDX
            or Register.R8 or Register.R9 or Register.R10 or Register.R11;
        for (var j = end - 2; j >= start; j--)
        {
            var x = Instructions[j];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (volatileReg) return false;
                continue;
            }
            if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != full)
                continue;
            if (x.Mnemonic != Mnemonic.Mov || x.GetOpKind(1) is not (OpKind.Immediate8
                    or OpKind.Immediate8to32 or OpKind.Immediate32 or OpKind.Immediate64)
                || x.GetImmediate(1) != 1)
                return false;
            defIndex = j;
            break;
        }
        return defIndex >= 0;
    }

    private static bool InstructionTouchesReg(in Instruction x, Register full)
    {
        for (var op = 0; op < x.OpCount; op++)
        {
            if (x.GetOpKind(op) == OpKind.Register && x.GetOpRegister(op).GetFullRegister() == full)
                return true;
            if (x.GetOpKind(op) == OpKind.Memory
                && (x.MemoryBase.GetFullRegister() == full || x.MemoryIndex.GetFullRegister() == full))
                return true;
        }
        return false;
    }

    private bool IsRegDeadFrom(Register full, int startIndex)
    {
        var volatileReg = full is Register.RAX or Register.RCX or Register.RDX
            or Register.R8 or Register.R9 or Register.R10 or Register.R11;
        for (var j = startIndex; j < Instructions.Count; j++)
        {
            var x = Instructions[j];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // A call implicitly reads the argument registers (and
                // ECX as thiscall this on Win32): an elided definition
                // in one would leave a stale live argument.
                if (ArgumentLocations.AllArgRegisters(ArgumentLocations.Abi).Contains(full)
                    || (ArgumentLocations.Abi == NativeAbi.Win32 && full == Register.RCX))
                {
                    Diagnostics.ShapeCounters.Hit("init-guard-decline:arg-reg-live");
                    return false;
                }
                return volatileReg && !InstructionReadsReg(x, full);
            }
            if (x.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                return false;
            var reads = false;
            var writes = false;
            for (var op = 0; op < x.OpCount; op++)
            {
                if (x.GetOpKind(op) == OpKind.Register && x.GetOpRegister(op).GetFullRegister() == full)
                {
                    if (op == 0 && x.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx
                        or Mnemonic.Movsxd or Mnemonic.Lea or Mnemonic.Pop)
                        writes = true;
                    else
                        reads = true;
                }
                else if (x.GetOpKind(op) == OpKind.Memory
                    && (x.MemoryBase.GetFullRegister() == full || x.MemoryIndex.GetFullRegister() == full))
                    reads = true;
            }
            if (reads) return false;
            if (writes) return true;
            if (x.FlowControl == FlowControl.Return)
            {
                // RAX/XMM0 carry the return value.
                if (full is Register.RAX or Register.XMM0)
                {
                    Diagnostics.ShapeCounters.Hit("init-guard-decline:return-live");
                    return false;
                }
                return true;
            }
        }
        return true;
    }

    private static bool InstructionReadsReg(in Instruction x, Register full)
    {
        for (var op = 0; op < x.OpCount; op++)
        {
            if (x.GetOpKind(op) == OpKind.Register && x.GetOpRegister(op).GetFullRegister() == full)
            {
                if (op == 0 && x.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx
                    or Mnemonic.Movsxd or Mnemonic.Lea or Mnemonic.Pop)
                    continue;
                return true;
            }
            if (x.GetOpKind(op) == OpKind.Memory
                && (x.MemoryBase.GetFullRegister() == full || x.MemoryIndex.GetFullRegister() == full))
                return true;
        }
        return false;
    }

    /// <summary>
    /// Proves a byte-register flag store writes 1: the nearest write to the
    /// register at or after the guard compare is <c>mov reg, 1</c>, no call
    /// between that definition and the store clobbers a volatile register,
    /// and (when the definition sits inside the elided arm) no later
    /// instruction reads the register before rewriting it. Anything else
    /// declines and the store stays visible residue.
    /// </summary>
    private bool TryProveFlagRegisterOne(Register full, int start, int end, out int defIndex)
    {
        defIndex = -1;
        var volatileReg = full is Register.RAX or Register.RCX or Register.RDX
            or Register.R8 or Register.R9 or Register.R10 or Register.R11;
        for (var j = end - 2; j >= start; j--)
        {
            var x = Instructions[j];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (volatileReg) return false;
                continue;
            }
            if (x.Op0Kind != OpKind.Register || x.Op0Register.GetFullRegister() != full)
                continue;
            if (x.Mnemonic != Mnemonic.Mov || x.GetOpKind(1) is not (OpKind.Immediate8
                    or OpKind.Immediate8to32 or OpKind.Immediate32 or OpKind.Immediate64)
                || x.GetImmediate(1) != 1)
                return false;
            defIndex = j;
            break;
        }
        if (defIndex < 0) return false;
        // A definition before the branch is kept verbatim, so its value
        // remains observable exactly as written; only an arm definition
        // needs the after-join liveness check.
        var branchIndex = -1;
        for (var j = start; j < end; j++)
            if (Instructions[j].FlowControl == FlowControl.ConditionalBranch) { branchIndex = j; break; }
        if (defIndex < branchIndex) return true;
        for (var j = end; j < Instructions.Count; j++)
        {
            if (Elided.Contains(j)) continue;
            var x = Instructions[j];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // A call reads the argument registers and clobbers the
                // volatile ones; either way the elided definition would
                // have been observable through it.
                if (volatileReg) return false;
                continue;
            }
            var reads = false;
            var writes = false;
            for (var op = 0; op < x.OpCount; op++)
            {
                if (x.GetOpKind(op) == OpKind.Register
                    && x.GetOpRegister(op).GetFullRegister() == full)
                {
                    if (op == 0 && x.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx
                        or Mnemonic.Movsxd or Mnemonic.Lea or Mnemonic.Pop)
                        writes = true;
                    else
                        reads = true;
                }
                else if (x.GetOpKind(op) == OpKind.Memory
                    && (x.MemoryBase.GetFullRegister() == full
                        || x.MemoryIndex.GetFullRegister() == full))
                    reads = true;
            }
            if (reads) return false;
            if (writes) return true;
            if (x.FlowControl == FlowControl.Return)
            {
                // RAX/XMM0 carry the return value.
                if (full is Register.RAX or Register.XMM0)
                {
                    Diagnostics.ShapeCounters.Hit("init-guard-decline:return-live");
                    return false;
                }
                return true;
            }
            // A branch before any rewrite can reach a read this linear
            // scan would order after a fallthrough rewrite: decline.
            if (x.FlowControl is FlowControl.ConditionalBranch
                or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch)
                return false;
        }
        return true;
    }

    /// <summary>
    /// Elides inline Il2CppClass init/RGCTX guards:
    /// <c>test byte [reg+135h], 1 / jne skip / [mov rcx, reg] / call init</c> and
    /// <c>cmp dword [reg+0E4h|70h], 0 / jne skip / [mov rcx, reg] / call cctor</c>.
    /// </summary>
    private void ElideInlineClassInitGuards(Il2CppRegistration reg)
    {
        for (var i = 0; i + 2 < Instructions.Count; i++)
        {
            if (Elided.Contains(i)) continue;
            var c = Instructions[i];
            var isRgctxTest = c.Mnemonic == Mnemonic.Test && c.MemorySize == MemorySize.UInt8
                && c.Op0Kind == OpKind.Memory && !c.IsIPRelativeMemoryOperand && c.MemoryIndex == Register.None
                && (long)c.MemoryDisplacement64 is 0x135 or 0xBD && c.Op1Kind is OpKind.Immediate8 && c.Immediate8 == 1;
            var isCctorImmZero = c.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32 && c.GetImmediate(1) == 0;
            var isCctorRegZero = ArgumentLocations.Abi == NativeAbi.Win32
                && c.Op1Kind == OpKind.Register
                && Normalize(c.Op1Register) != Normalize(c.MemoryBase);
            var isCctorCmp = c.Mnemonic == Mnemonic.Cmp && c.MemorySize == MemorySize.UInt32
                && c.Op0Kind == OpKind.Memory && !c.IsIPRelativeMemoryOperand && c.MemoryIndex == Register.None
                && (long)c.MemoryDisplacement64 is 0x70 or 0x74 or 0xE0 or 0xE4 or 0xE8 or 0xEC
                && (isCctorImmZero || isCctorRegZero);
            if (!isRgctxTest && !isCctorCmp) continue;

            var brIndex = FindBranchAfterCmp(i, 0);
            if (brIndex < 0) continue;
            var baseReg = Normalize(c.MemoryBase);
            var baseOverwritten = false;
            for (var k = i + 1; k < brIndex; k++)
            {
                var mid = Instructions[k];
                if (mid.Op0Kind == OpKind.Register && Normalize(mid.Op0Register) == baseReg
                    && mid.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                { baseOverwritten = true; break; }
            }
            if (baseOverwritten) continue;

            var br = Instructions[brIndex];
            if (_elideColdGuards && br.Mnemonic == Mnemonic.Je && _indexOfVa.TryGetValue(br.NearBranchTarget, out var cold) && cold > brIndex)
            {
                if (TryElideColdClassInitGuard(i, brIndex, cold, isCctorCmp, baseReg))
                    ElidedGuards++;
                continue;
            }
            if (br.Mnemonic != Mnemonic.Jne || !_indexOfVa.TryGetValue(br.NearBranchTarget, out var target)) continue;
            var gap = target - (brIndex + 1);
            if (gap is < 1 or > 4) continue;

            var callIdx = -1;
            if (gap == 1)
            {
                callIdx = brIndex + 1;
            }
            else if (Instructions[brIndex + 1].Mnemonic == Mnemonic.Mov && Instructions[brIndex + 1].Op0Kind == OpKind.Register && Instructions[brIndex + 1].Op1Kind == OpKind.Register
                && (Normalize(Instructions[brIndex + 1].Op0Register) == Register.RCX || Normalize(Instructions[brIndex + 1].Op0Register) == Normalize(ArgumentLocations.FirstIntRegister))
                && Normalize(Instructions[brIndex + 1].Op1Register) == baseReg && gap == 2)
            {
                callIdx = brIndex + 2;
            }
            else if (Instructions[brIndex + 1].Mnemonic == Mnemonic.Push && Instructions[brIndex + 1].Op0Kind == OpKind.Register
                && Normalize(Instructions[brIndex + 1].Op0Register) == baseReg
                && (gap == 2
                    || (gap == 3 && Instructions[brIndex + 3].Mnemonic == Mnemonic.Add && Instructions[brIndex + 3].Op0Register == Register.ESP)
                    || (gap == 4
                        && ArgumentLocations.Abi == NativeAbi.Win32
                        && isCctorCmp
                        && Instructions[brIndex + 3].Mnemonic == Mnemonic.Mov
                        && Instructions[brIndex + 3].Op0Kind == OpKind.Register && Normalize(Instructions[brIndex + 3].Op0Register) == baseReg
                        && Instructions[brIndex + 3].Op1Kind == OpKind.Memory && DirectGlobalAddr(Instructions[brIndex + 3]) is var gVa and not 0
                        && Instructions[brIndex + 4].Mnemonic == Mnemonic.Add && Instructions[brIndex + 4].Op0Register == Register.ESP
                        && HasWin32ClassInitReloadSource(reg, i, baseReg, gVa))))
            {
                callIdx = brIndex + 2;
            }
            if (callIdx < 0) continue;
            var callIns = Instructions[callIdx];
            if (callIns.FlowControl != FlowControl.Call || callIns.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
            var kind = CallKind(callIns);
            if (isCctorCmp)
            {
                if (isCctorRegZero)
                {
                    if (kind != Runtime.RuntimeHelperKind.ClassInit) continue;
                }
                else if (kind is not (Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.MetadataInit))
                    continue;
            }
            else if (kind is not (Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.Unknown)
                || _isManagedCall(callIns.NearBranchTarget))
            {
                continue;
            }
            Elided.Add(i);
            for (var k = brIndex; k < target; k++) Elided.Add(k);
            if (isCctorCmp) TryElideDeadClassInitGlobalLoad(i, target, baseReg);
            ElidedGuards++;
        }
    }

    private bool HasWin32ClassInitReloadSource(Il2CppRegistration reg, int cmpIdx, Register baseReg, ulong reloadVa)
    {
        if (reg.MetadataUsages.TryGetValue(reloadVa, out var usage) && usage.Kind == Registration.MetadataUsageKind.TypeInfo)
            return true;
        for (var k = cmpIdx - 1; k >= Math.Max(0, cmpIdx - 16); k--)
        {
            if (Elided.Contains(k)) continue;
            var x = Instructions[k];
            if (x.FlowControl != FlowControl.Next) break;
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == baseReg)
                return x.Op1Kind == OpKind.Memory && DirectGlobalAddr(x) == reloadVa;
            if (x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == baseReg
                && x.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                break;
        }
        return false;
    }

    private void TryElideDeadClassInitGlobalLoad(int cmpIdx, int afterGuardIdx, Register baseReg)
    {
        var loadIdx = -1;
        for (var k = cmpIdx - 1; k >= Math.Max(0, cmpIdx - 8); k--)
        {
            if (Elided.Contains(k)) continue;
            var x = Instructions[k];
            if (x.FlowControl != FlowControl.Next) break;
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == baseReg
                && x.Op1Kind == OpKind.Memory && x.MemorySize is MemorySize.UInt32 or MemorySize.UInt64
                && DirectGlobalAddr(x) != 0)
            {
                loadIdx = k;
                break;
            }
            if (x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == baseReg
                && x.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test))
                break;
        }
        if (loadIdx < 0) return;

        var factory = new InstructionInfoFactory();
        for (var k = loadIdx + 1; k < afterGuardIdx; k++)
        {
            if (Elided.Contains(k)) continue;
            var info = factory.GetInfo(Instructions[k]);
            if (info.GetUsedRegisters().Any(u => Normalize(u.Register) == baseReg
                    && u.Access != OpAccess.Write && u.Access != OpAccess.CondWrite && u.Access != OpAccess.NoMemAccess))
                return;
        }

        var isVolatile = baseReg is Register.RAX or Register.RCX or Register.RDX
            || (ArgumentLocations.PointerSize == 8 && baseReg is >= Register.R8 and <= Register.R11);
        for (var k = afterGuardIdx; k < Math.Min(Instructions.Count, afterGuardIdx + 32); k++)
        {
            if (Elided.Contains(k)) continue;
            var x = Instructions[k];
            var info = factory.GetInfo(x);
            if (info.GetUsedRegisters().Any(u => Normalize(u.Register) == baseReg
                    && u.Access != OpAccess.Write && u.Access != OpAccess.CondWrite && u.Access != OpAccess.NoMemAccess))
                return;
            if (info.GetUsedRegisters().Any(u => Normalize(u.Register) == baseReg
                    && u.Access is OpAccess.Write or OpAccess.ReadWrite))
            {
                Elided.Add(loadIdx);
                return;
            }
            if (x.FlowControl == FlowControl.Return)
            {
                if (baseReg != Register.RAX) Elided.Add(loadIdx);
                return;
            }
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (isVolatile) Elided.Add(loadIdx);
                return;
            }
            if (x.FlowControl != FlowControl.Next) return;
        }
    }

    private bool TryElideColdClassInitGuard(int cmpIdx, int brIndex, int cold, bool isCctorCmp, Register baseReg)
    {
        var pos = cold;
        if (pos + 1 >= Instructions.Count) return false;
        if (Instructions[pos].Mnemonic == Mnemonic.Mov && Instructions[pos].Op0Kind == OpKind.Register
            && Instructions[pos].Op1Kind == OpKind.Register
            && (Normalize(Instructions[pos].Op0Register) == Register.RCX || Normalize(Instructions[pos].Op0Register) == Normalize(ArgumentLocations.FirstIntRegister))
            && Normalize(Instructions[pos].Op1Register) == baseReg)
        {
            pos++;
        }
        if (pos + 1 >= Instructions.Count) return false;
        var callIns = Instructions[pos];
        if (callIns.FlowControl != FlowControl.Call || callIns.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32))
            return false;
        var kind = CallKind(callIns);
        if (isCctorCmp)
        {
            if (kind is not (Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.MetadataInit))
                return false;
        }
        else if (kind is not (Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.Unknown)
                 || _isManagedCall(callIns.NearBranchTarget))
        {
            return false;
        }
        var jmpIns = Instructions[pos + 1];
        if (jmpIns.FlowControl != FlowControl.UnconditionalBranch
            || !_indexOfVa.TryGetValue(jmpIns.NearBranchTarget, out var back)
            || back != brIndex + 1)
            return false;

        Elided.Add(cmpIdx);
        Elided.Add(brIndex);
        _elidedColdStarts.Add(cold);
        for (var k = cold; k <= pos + 1; k++) Elided.Add(k);
        return true;
    }

    /// <summary>
    /// Elides inlined <c>InterfaceFuncInvoker</c> interface-offset table loops (<c>movzx reg, word ptr [klass+12Eh] … jb</c>)
    /// that precede <c>GetInterfaceInvokeDataFromVTableSlowPath</c>, plus their out-of-line fast-path index stubs.
    /// </summary>
    private void FindInterfaceOffsetLoops(Il2CppRegistration reg, Func<ulong, MetadataUsage?>? tryGetUsage)
    {
        var ifaceCountOff = reg.Ptr == 4 ? 0xB6 : 0x12E;
        for (var i = 0; i < Instructions.Count; i++)
        {
            var ins = Instructions[i];
            // Older 64-bit klass layouts place interfaces_count four bytes earlier;
            // that offset is accepted only when the loop also loads the
            // interface-offset table ([klass+0xB0]) from the same klass register.
            var countDisp = (long)ins.MemoryDisplacement64;
            if (ins.Mnemonic != Mnemonic.Movzx || ins.Op1Kind != OpKind.Memory
                || countDisp != ifaceCountOff && !(reg.Ptr == 8 && countDisp == 0x12A)) continue;
            if (reg.Ptr == 8 && countDisp == 0x12A
                && !Instructions.Skip(i).Take(20).Any(x => x.Mnemonic == Mnemonic.Mov
                    && x.Op1Kind == OpKind.Memory && !x.IsIPRelativeMemoryOperand
                    && x.MemoryIndex == Register.None && (long)x.MemoryDisplacement64 == 0xB0
                    && Normalize(x.MemoryBase) == Normalize(ins.MemoryBase)))
                continue;
            for (var j = i + 1; j < Math.Min(Instructions.Count, i + 20); j++)
            {
                if (Instructions[j].Mnemonic != Mnemonic.Jb) continue;
                var fastStart = -1;
                for (var k = i; k <= j; k++)
                {
                    if (Instructions[k].Mnemonic == Mnemonic.Je && _indexOfVa.TryGetValue(Instructions[k].NearBranchTarget, out var fast))
                    {
                        fastStart = fast;
                        for (var f = fast; f < Math.Min(Instructions.Count, fast + 10); f++)
                        {
                            Elided.Add(f);
                            if (Instructions[f].FlowControl == FlowControl.UnconditionalBranch) break;
                        }
                    }
                    Elided.Add(k);
                }
                ElidedGuards++;
                if (reg.Ptr == 8 && tryGetUsage is not null && fastStart >= 0)
                    TryProveInterfaceEntryJoin(reg, tryGetUsage, i, j, fastStart);
                break;
            }
        }
    }

    /// <summary>
    /// Proves the dispatch entry at the join after an interface offset loop.
    /// Every leg must agree, otherwise nothing is recorded and the transfer
    /// declines as before: the loop compares the interface klass global
    /// against the receiver klass's interface table; the fast stub forms
    /// <c>klass + vtable offset + slot * 16 + interface offset * 16</c>; the
    /// slow path calls the identified interface lookup helper with the same
    /// receiver, interface and slot and falls through to the stub's join.
    /// </summary>
    private void TryProveInterfaceEntryJoin(Il2CppRegistration reg, Func<ulong, MetadataUsage?> tryGetUsage,
        int loopStart, int loopEnd, int fastStart)
    {
        Diagnostics.ShapeCounters.Hit("iface-entry-join:attempt");
        var countLoad = Instructions[loopStart];
        var klassReg = Normalize(countLoad.MemoryBase);
        if (!klassReg.IsGPR64()) return;

        // Loop body: mov Rifaces, [Rklass+0xB0]; cmp Riface, [Rifaces+Ridx*8]; je stub.
        var ifacesReg = Register.None;
        var ifaceReg = Register.None;
        var indexReg = Register.None;
        for (var k = loopStart; k <= loopEnd; k++)
        {
            var x = Instructions[k];
            if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && Normalize(x.MemoryBase) == klassReg && (long)x.MemoryDisplacement64 == 0xB0 && x.MemoryIndex == Register.None)
                ifacesReg = Normalize(x.Op0Register);
            if (x is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && x.MemoryIndexScale == 8 && (long)x.MemoryDisplacement64 == 0)
            {
                ifaceReg = Normalize(x.Op0Register);
                indexReg = Normalize(x.MemoryIndex);
                if (Normalize(x.MemoryBase) != ifacesReg) return;
            }
        }
        if (ifacesReg == Register.None || ifaceReg == Register.None || indexReg == Register.None) return;

        // Before the loop: mov Riface, [rip+global] naming a TypeInfo usage.
        var ifaceType = -1;
        for (var k = loopStart - 1; k >= Math.Max(0, loopStart - 8); k--)
        {
            var x = Instructions[k];
            if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && Normalize(x.Op0Register) == ifaceReg && x.IsIPRelativeMemoryOperand)
            {
                if (tryGetUsage(x.IPRelativeMemoryAddress) is not { Kind: MetadataUsageKind.TypeInfo } usage)
                    return;
                // Resolve the interface definition when registration data is
                // available; an unresolved type declines at emission.
                if (reg.TryGetType(usage.Index, out var type))
                {
                    if (type.Type is not (Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType)) return;
                    ifaceType = reg.TypeDefIndexOf(type);
                }
                else ifaceType = -2;
                break;
            }
            if (x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == ifaceReg) return;
        }
        if (ifaceType == -1) return;

        // Fast stub: add Ridx,Ridx; movsxd Rentry,[Rifaces+Ridx*8+8]; shl Rentry,4;
        // add Rentry, vtableOffset + slot*16; add Rentry,Rklass; jmp join.
        var stub = new List<Instruction>();
        var joinIndex = -1;
        for (var f = fastStart; f < Math.Min(Instructions.Count, fastStart + 10); f++)
        {
            var x = Instructions[f];
            if (x.Mnemonic == Mnemonic.Nop) continue;
            if (x.FlowControl == FlowControl.UnconditionalBranch && x.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
            {
                if (!_indexOfVa.TryGetValue(x.NearBranchTarget, out joinIndex)) return;
                break;
            }
            stub.Add(x);
        }
        if (joinIndex < 0 || stub.Count != 5) return;
        var entryReg = Normalize(stub[1].Op0Register);
        var stubIndexReg = Normalize(stub[0].Op0Register);
        // The stub index and the loop compare index are copies of the same
        // loop counter (movzx Rstub, Rcounter; mov Rcmp, Rstub, or the
        // reverse copy order); without that link the stub offset does not
        // provably belong to the matched interface.
        var indexLinked = stubIndexReg == indexReg;
        for (var k = loopStart; k <= loopEnd && !indexLinked; k++)
        {
            var x = Instructions[k];
            if (x is not { Mnemonic: Mnemonic.Mov or Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register })
                continue;
            var dst = Normalize(x.Op0Register);
            var src = Normalize(x.Op1Register);
            if (dst == indexReg && src == stubIndexReg) indexLinked = true;
            if (dst == stubIndexReg)
                for (var m = loopStart; m <= loopEnd; m++)
                {
                    var y = Instructions[m];
                    if (y is { Mnemonic: Mnemonic.Mov or Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                        && Normalize(y.Op0Register) == indexReg && Normalize(y.Op1Register) == src)
                        indexLinked = true;
                }
        }
        if (!indexLinked
            || stub[0] is not { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || Normalize(stub[0].Op1Register) != stubIndexReg
            || stub[1] is not { Mnemonic: Mnemonic.Movsxd, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            || Normalize(stub[1].MemoryBase) != ifacesReg || Normalize(stub[1].MemoryIndex) != stubIndexReg
            || stub[1].MemoryIndexScale != 8 || (long)stub[1].MemoryDisplacement64 != 8
            || stub[2] is not { Mnemonic: Mnemonic.Shl, Op0Kind: OpKind.Register }
            || Normalize(stub[2].Op0Register) != entryReg || stub[2].GetImmediate(1) != 4
            || stub[3] is not { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register }
            || Normalize(stub[3].Op0Register) != entryReg
            || stub[3].Op1Kind is not (OpKind.Immediate8to32 or OpKind.Immediate32 or OpKind.Immediate8to64 or OpKind.Immediate32to64)
            || stub[4] is not { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || Normalize(stub[4].Op0Register) != entryReg || Normalize(stub[4].Op1Register) != klassReg)
            return;
        var stubDisp = unchecked((long)stub[3].GetImmediate(1));
        var slot = (stubDisp - 0x138) % 16 == 0 ? (stubDisp - 0x138) / 16
            : (stubDisp - 0x130) % 16 == 0 ? (stubDisp - 0x130) / 16 : -1;
        if (slot is < 0 or > ushort.MaxValue) return;

        // Slow path after the loop: mov r8d,slot (xor for 0); mov rdx,Riface;
        // mov rcx,Rreceiver; call interface-lookup; fall through to the join.
        var receiverReg = Register.None;
        var slowSlot = -1L;
        var sawIfaceArg = false;
        for (var k = loopEnd + 1; k < Math.Min(Instructions.Count, loopEnd + 8); k++)
        {
            var x = Instructions[k];
            if (x.FlowControl == FlowControl.Call)
            {
                if (k + 1 != joinIndex || receiverReg == Register.None || !sawIfaceArg || slowSlot != slot
                    || x.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                    || _helperKind(x.NearBranchTarget) != Runtime.RuntimeHelperKind.InterfaceLookup
                    && _isInterfaceLookup?.Invoke(x.NearBranchTarget) != true)
                    return;
                Diagnostics.ShapeCounters.Hit("iface-entry-join:proven");
                InterfaceEntryJoins[joinIndex] = new InterfaceEntryJoin(entryReg, receiverReg, ifaceType, (int)slot);
                return;
            }
            if (x.FlowControl != FlowControl.Next) return;
            if (x is { Mnemonic: Mnemonic.Mov, Op0Register: Register.R8D, Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 })
                slowSlot = unchecked((long)x.GetImmediate(1));
            else if (x is { Mnemonic: Mnemonic.Xor, Op0Register: Register.R8D, Op1Register: Register.R8D })
                slowSlot = 0;
            else if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                     && Normalize(x.Op0Register) == Register.RDX && Normalize(x.Op1Register) == ifaceReg)
                sawIfaceArg = true;
            else if (x is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                     && Normalize(x.Op0Register) == Register.RCX)
                receiverReg = Normalize(x.Op1Register);
        }
    }

    private void FindJumpTables(Il2CppRegistration reg)
    {
        var singleIndirectJump = -1;
        for (var i = 0; i < Instructions.Count; i++)
        {
            var ins = Instructions[i];
            if (ins.FlowControl != FlowControl.IndirectBranch) continue;
            singleIndirectJump = singleIndirectJump == -1 ? i : -2;
            if (Elided.Contains(i)) continue;
            if (reg.Ptr == 4 && ins.Op0Kind == OpKind.Memory && ins.MemoryBase == Register.None
                && ins.MemoryIndex != Register.None && ins.MemoryIndexScale == 4 && ins.MemoryDisplacement32 != 0)
            {
                TryFindWin32JumpTable(reg, i, ins);
                continue;
            }
            if (ins.Op0Kind != OpKind.Register) continue;
            var targetReg = Normalize(ins.Op0Register);
            if (!targetReg.IsGPR64()) continue;

            var addIdx = -1;
            var baseReg = Register.None;
            for (var j = i - 1; j >= 0 && i - j <= 4; j--)
            {
                if (Elided.Contains(j)) continue;
                var x = Instructions[j];
                if (x.FlowControl != FlowControl.Next) break;
                if (x.Mnemonic == Mnemonic.Add && x.OpCount == 2 && x.Op0Kind == OpKind.Register && x.Op1Kind == OpKind.Register
                    && Normalize(x.Op0Register) == targetReg)
                {
                    addIdx = j;
                    baseReg = Normalize(x.Op1Register);
                    break;
                }
            }
            if (addIdx < 0 || !baseReg.IsGPR64()) continue;

            var loadIdx = -1;
            var indexReg = Register.None;
            var tableDisp = 0L;
            var signExtendEntries = false;
            for (var j = addIdx - 1; j >= 0 && addIdx - j <= 4; j--)
            {
                if (Elided.Contains(j)) continue;
                var x = Instructions[j];
                if (x.FlowControl != FlowControl.Next) break;
                if (x.Mnemonic is Mnemonic.Mov or Mnemonic.Movsxd && x.Op0Kind == OpKind.Register
                    && Normalize(x.Op0Register) == targetReg && x.Op1Kind == OpKind.Memory
                    && x.MemoryIndexScale == 4 && x.MemoryIndex != Register.None
                    && Normalize(x.MemoryBase) == baseReg)
                {
                    loadIdx = j;
                    indexReg = Normalize(x.MemoryIndex);
                    tableDisp = unchecked((long)x.MemoryDisplacement64);
                    signExtendEntries = x.Mnemonic == Mnemonic.Movsxd;
                    break;
                }
            }
            if (loadIdx < 0 || !indexReg.IsGPR64()) continue;

            // Two-level table: movsxd Ridx, Rorig; movzx Ridx, byte [Rbase+Ridx+byteDisp];
            // mov Rtarget, [Rbase+Ridx*4+tableDisp]. The switch index is the
            // original register, preserved across the remap; each case reads
            // its entry through the byte table.
            var byteIdx = -1;
            var extendIdx = -1;
            var byteDisp = 0L;
            var switchIndexReg = indexReg;
            if (loadIdx >= 2
                && Instructions[loadIdx - 1] is { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory } byteLoad
                && Normalize(byteLoad.Op0Register) == indexReg && Normalize(byteLoad.MemoryBase) == baseReg
                && Normalize(byteLoad.MemoryIndex) == indexReg && byteLoad.MemoryIndexScale == 1
                && byteLoad.MemorySize.GetSize() == 1
                && Instructions[loadIdx - 2] is { Mnemonic: Mnemonic.Movsxd or Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } extend
                && Normalize(extend.Op0Register) == indexReg
                && Normalize(extend.Op1Register) is var origReg
                && origReg != indexReg && origReg != baseReg && origReg != targetReg && origReg.IsGPR64())
            {
                byteIdx = loadIdx - 1;
                extendIdx = loadIdx - 2;
                byteDisp = unchecked((long)byteLoad.MemoryDisplacement64);
                switchIndexReg = origReg;
            }

            var leaIdx = -1;
            var baseVa = 0UL;
            for (var j = loadIdx - 1; j >= 0 && loadIdx - j <= 12; j--)
            {
                if (Elided.Contains(j)) continue;
                var x = Instructions[j];
                if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return
                    or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch) break;
                if (x.Mnemonic == Mnemonic.Lea && x.Op0Kind == OpKind.Register
                    && Normalize(x.Op0Register) == baseReg && x.IsIPRelativeMemoryOperand)
                {
                    leaIdx = j;
                    baseVa = x.IPRelativeMemoryAddress;
                    break;
                }
                if (x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == baseReg && x.FlowControl == FlowControl.Next)
                    break;
            }
            var hoistedLea = false;
            if (leaIdx < 0)
            {
                // Hoisted base: a callee-saved register loaded once with the
                // image base and reused by later tables. Proven only when
                // every path to the load passes through that lea with no
                // redefinition of the base register in between.
                if (baseReg is not (Register.RBX or Register.RBP or Register.RSI or Register.RDI
                        or >= Register.R12 and <= Register.R15))
                    continue;
                for (var j = loadIdx - 1; j >= 0 && leaIdx < 0; j--)
                {
                    var x = Instructions[j];
                    if (x.Mnemonic == Mnemonic.Lea && x.Op0Kind == OpKind.Register
                        && Normalize(x.Op0Register) == baseReg && x.IsIPRelativeMemoryOperand
                        && BaseLeaDominatesLoad(j, loadIdx, baseReg, i))
                    {
                        leaIdx = j;
                        baseVa = x.IPRelativeMemoryAddress;
                        hoistedLea = true;
                    }
                }
            }
            if (leaIdx < 0 || baseVa == 0) continue;

            var defaultVa = 0UL;
            var count = 0;
            var guardIdx = -1;
            for (var j = loadIdx - 1; j >= 0 && loadIdx - j <= 16; j--)
            {
                if (Elided.Contains(j) || j == leaIdx) continue;
                var x = Instructions[j];
                if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return
                    or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch) break;
                if (x.Mnemonic is Mnemonic.Ja or Mnemonic.Jae && j > 0 && Instructions[j - 1].Mnemonic == Mnemonic.Cmp
                    && Instructions[j - 1].Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32 or OpKind.Immediate8to64)
                {
                    // The bound must compare the switch index itself or the
                    // register the table index is extended/copied from;
                    // an unrelated compare bounds nothing here.
                    var cmpReg = Instructions[j - 1].Op0Kind == OpKind.Register
                        ? Normalize(Instructions[j - 1].Op0Register) : Register.None;
                    var related = cmpReg == indexReg || cmpReg == switchIndexReg;
                    for (var k = j + 1; !related && k < loadIdx; k++)
                    {
                        var y = Instructions[k];
                        related = y.Mnemonic is Mnemonic.Movsxd or Mnemonic.Mov or Mnemonic.Lea
                            && y.Op0Kind == OpKind.Register && Normalize(y.Op0Register) == indexReg
                            && (y.Op1Kind == OpKind.Register && Normalize(y.Op1Register) == cmpReg
                                || y.Op1Kind == OpKind.Memory && Normalize(y.MemoryBase) == cmpReg
                                    && y.MemoryIndex == Register.None);
                    }
                    if (!related && (hoistedLea || byteIdx >= 0)) continue;
                    var bound = unchecked((long)Instructions[j - 1].GetImmediate(1));
                    var c = x.Mnemonic == Mnemonic.Ja ? bound + 1 : bound;
                    if (c is >= 2 and <= 512)
                    {
                        count = (int)c;
                        defaultVa = x.NearBranchTarget;
                        guardIdx = j;
                    }
                    break;
                }
            }
            if (count == 0) continue;

            var tableVa = unchecked((ulong)((long)baseVa + tableDisp));
            var byteTableVa = unchecked((ulong)((long)baseVa + byteDisp));
            var targets = new ulong[count];
            var ok = true;
            for (var k = 0; k < count; k++)
            {
                var entryIndex = k;
                if (byteIdx >= 0)
                {
                    var byteAddr = byteTableVa + (ulong)k;
                    var slice = reg.Reader.Slice(byteAddr, 1);
                    if (slice.Length == 0) { ok = false; break; }
                    entryIndex = slice[0];
                }
                var entryAddr = tableVa + (ulong)(entryIndex * 4);
                if (!reg.Reader.IsMapped(entryAddr)) { ok = false; break; }
                var targetVa = signExtendEntries
                    ? unchecked((ulong)((long)baseVa + reg.Reader.ReadI32(entryAddr)))
                    : baseVa + reg.Reader.ReadU32(entryAddr);
                if (!_indexOfVa.ContainsKey(targetVa)) { ok = false; break; }
                targets[k] = targetVa;
            }
            if (!ok) continue;
            if (hoistedLea || byteIdx >= 0)
            {
                // New-proof tables additionally require the bound guard to
                // dominate the load (no bypass path with an unbounded
                // index), no case entering the elided setup, and the
                // target register/flags dead at every case.
                if (guardIdx < 0 || !GuardDominatesLoad(guardIdx, loadIdx, i)
                    || targets.Any(va => _indexOfVa[va] >= guardIdx && _indexOfVa[va] <= i)
                    || !HoistedJumpTableRecovery.TemporariesAreDead(Instructions, _indexOfVa, targets,
                        targetReg, Instructions[addIdx].RflagsModified, _callReads,
                        ins => CallKind(ins), _returnRegs, new InstructionInfoFactory()))
                    continue;
            }

            JumpTables[i] = new X64JumpTable(switchIndexReg, targets, defaultVa);
            Elided.Add(loadIdx);
            Elided.Add(addIdx);
            if (byteIdx >= 0)
            {
                Elided.Add(byteIdx);
                Elided.Add(extendIdx);
            }
            var baseUsedBetween = false;
            for (var k = leaIdx + 1; k < loadIdx; k++)
            {
                var mid = Instructions[k];
                if (mid.Op0Kind == OpKind.Register && Normalize(mid.Op0Register) == baseReg
                    || mid.Op1Kind == OpKind.Register && Normalize(mid.Op1Register) == baseReg
                    || mid.Op0Kind == OpKind.Memory && (Normalize(mid.MemoryBase) == baseReg || Normalize(mid.MemoryIndex) == baseReg)
                    || mid.Op1Kind == OpKind.Memory && (Normalize(mid.MemoryBase) == baseReg || Normalize(mid.MemoryIndex) == baseReg))
                {
                    baseUsedBetween = true;
                    break;
                }
            }
            var baseUsedElsewhere = baseUsedBetween;
            if (!baseUsedElsewhere)
            {
                for (var k = i + 1; k < Instructions.Count; k++)
                {
                    var later = Instructions[k];
                    if (later.Op0Kind == OpKind.Register && Normalize(later.Op0Register) == baseReg
                        && later.Mnemonic is Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Xor or Mnemonic.Pop)
                        break;
                    if (later.Op0Kind == OpKind.Register && Normalize(later.Op0Register) == baseReg
                        || later.Op1Kind == OpKind.Register && Normalize(later.Op1Register) == baseReg
                        || later.Op0Kind == OpKind.Memory && (Normalize(later.MemoryBase) == baseReg || Normalize(later.MemoryIndex) == baseReg)
                        || later.Op1Kind == OpKind.Memory && (Normalize(later.MemoryBase) == baseReg || Normalize(later.MemoryIndex) == baseReg))
                    {
                        baseUsedElsewhere = true;
                        break;
                    }
                }
            }
            // A hoisted base may serve later tables or a loop back-edge the
            // forward scan cannot see; keep its lea visible.
            if (!baseUsedElsewhere && !hoistedLea) Elided.Add(leaIdx);
        }
        if (JumpTables.Count == 0 && singleIndirectJump >= 0
            && HoistedJumpTableRecovery.Match(Instructions, _indexOfVa, Elided, reg.Reader, singleIndirectJump,
                _callReads, ins => CallKind(ins), _returnRegs) is { } hoisted)
        {
            JumpTables[singleIndirectJump] = hoisted;
            Elided.Add(singleIndirectJump - 2);
            Elided.Add(singleIndirectJump - 1);
        }
    }

    /// <summary>
    /// Whether every path from function entry to <paramref name="loadIdx"/>
    /// passes through the lea at <paramref name="leaIdx"/> without writing
    /// <paramref name="baseReg"/> afterwards, so the base register provably
    /// still holds the lea value at the table load. Any other indirect
    /// branch (whose targets are unknown) or an internal call edge declines.
    /// </summary>
    private bool BaseLeaDominatesLoad(int leaIdx, int loadIdx, Register baseReg, int jmpIdx) =>
        DominatesLoad(leaIdx, loadIdx, jmpIdx, baseReg);

    /// <summary>Whether every path to the load passes through the bound guard branch.</summary>
    private bool GuardDominatesLoad(int guardIdx, int loadIdx, int jmpIdx) =>
        DominatesLoad(guardIdx, loadIdx, jmpIdx, Register.None);

    private bool DominatesLoad(int stopIdx, int loadIdx, int jmpIdx, Register protectedReg)
    {
        for (var k = 0; k < Instructions.Count; k++)
        {
            if (k == jmpIdx || JumpTables.ContainsKey(k)) continue;
            if (Instructions[k].FlowControl == FlowControl.IndirectBranch) return false;
        }
        var predecessors = new Dictionary<int, List<int>>();
        for (var k = 0; k < Instructions.Count; k++)
        {
            var x = Instructions[k];
            if (x.FlowControl is not (FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    or FlowControl.Call)
                || x.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                || !_indexOfVa.TryGetValue(x.NearBranchTarget, out var destination))
                continue;
            if (!predecessors.TryGetValue(destination, out var list))
                predecessors[destination] = list = [];
            list.Add(k);
        }
        var info = new InstructionInfoFactory();
        var visited = new HashSet<int>();
        var work = new Stack<int>();
        work.Push(loadIdx);
        while (work.TryPop(out var index))
        {
            if (index == stopIdx) continue;
            if (index == 0) return false;   // function entry reaches here without the stop instruction
            if (!visited.Add(index)) continue;
            if (visited.Count > 8192) return false;
            var ins = Instructions[index];
            if (index != loadIdx && protectedReg != Register.None)
            {
                foreach (var use in info.GetInfo(ins).GetUsedRegisters())
                    if (Normalize(use.Register) == protectedReg
                        && use.Access is OpAccess.Write or OpAccess.ReadWrite
                            or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        return false;
            }
            var hasPredecessor = false;
            if (index > 0)
            {
                var previous = Instructions[index - 1];
                if (previous.NextIP == ins.IP && previous.FlowControl is FlowControl.Next
                        or FlowControl.ConditionalBranch or FlowControl.Call or FlowControl.IndirectCall)
                {
                    work.Push(index - 1);
                    hasPredecessor = true;
                }
            }
            if (predecessors.TryGetValue(index, out var explicitPredecessors))
                foreach (var predecessor in explicitPredecessors)
                {
                    if (Instructions[predecessor].FlowControl == FlowControl.Call) return false;
                    work.Push(predecessor);
                    hasPredecessor = true;
                }
            if (!hasPredecessor) return false;
        }
        return true;
    }

    private void TryFindWin32JumpTable(Il2CppRegistration reg, int jmpIdx, in Instruction ins)
    {
        var tableReg = Normalize(ins.MemoryIndex);
        if (!tableReg.IsGPR64()) return;
        var tableVa = (ulong)ins.MemoryDisplacement32;

        // Optional byte-index lookup table: movzx tableReg, byte ptr [boundReg + byteTableVa]
        var boundReg = tableReg;
        var movzxIdx = -1;
        var byteTableVa = 0UL;
        for (var j = jmpIdx - 1; j >= 0 && jmpIdx - j <= 4; j--)
        {
            var x = Instructions[j];
            if (x.FlowControl != FlowControl.Next) break;
            if (x.Mnemonic == Mnemonic.Movzx && x.Op0Kind == OpKind.Register && Normalize(x.Op0Register) == tableReg
                && x.Op1Kind == OpKind.Memory && x.MemoryIndex == Register.None && x.MemorySize.GetSize() == 1
                && x.MemoryBase != Register.None && x.MemoryDisplacement32 != 0)
            {
                boundReg = Normalize(x.MemoryBase);
                byteTableVa = x.MemoryDisplacement32;
                movzxIdx = j;
                break;
            }
        }

        var defaultVa = 0UL;
        var count = 0;
        for (var j = jmpIdx - 1; j >= 0 && jmpIdx - j <= 16; j--)
        {
            if (Elided.Contains(j) || j == movzxIdx) continue;
            var x = Instructions[j];
            if (x.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return
                or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch) break;
            if (x.Mnemonic is Mnemonic.Ja or Mnemonic.Jae && j > 0 && Instructions[j - 1].Mnemonic == Mnemonic.Cmp
                && Instructions[j - 1].Op0Kind == OpKind.Register && Normalize(Instructions[j - 1].Op0Register) == boundReg
                && Instructions[j - 1].Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32)
            {
                var bound = unchecked((long)Instructions[j - 1].GetImmediate(1));
                var c = x.Mnemonic == Mnemonic.Ja ? bound + 1 : bound;
                if (c is >= 2 and <= 512)
                {
                    count = (int)c;
                    defaultVa = x.NearBranchTarget;
                }
                break;
            }
        }
        if (count == 0) return;

        var targets = new ulong[count];
        for (var k = 0; k < count; k++)
        {
            uint entryIdx = (uint)k;
            if (movzxIdx >= 0)
            {
                var idxAddr = byteTableVa + (ulong)k;
                var idxSlice = reg.Reader.Slice(idxAddr, 1);
                if (idxSlice.Length == 0) return;
                entryIdx = idxSlice[0];
            }
            var entryAddr = tableVa + entryIdx * 4;
            if (!reg.Reader.IsMapped(entryAddr)) return;
            var targetVa = (ulong)reg.Reader.ReadU32(entryAddr);
            if (!_indexOfVa.ContainsKey(targetVa)) return;
            targets[k] = targetVa;
        }
        JumpTables[jmpIdx] = new X64JumpTable(boundReg, targets, defaultVa);
        if (movzxIdx >= 0) Elided.Add(movzxIdx);
    }

    internal bool IsTrapTargetVa(ulong va)
    {
        if (!_indexOfVa.TryGetValue(va, out var t)) return false;
        for (var skip = 0; skip <= 3 && t < Instructions.Count; skip++, t++)
        {
            if (Instructions[t].FlowControl == FlowControl.Call
                && ((t + 1 < Instructions.Count && Instructions[t + 1].Mnemonic == Mnemonic.Int3)
                    || IsRuntimeExceptionCall(Instructions[t])))
                return true;
            if (Instructions[t].Mnemonic is not (Mnemonic.Push or Mnemonic.Mov or Mnemonic.Xor)) break;
        }
        return false;
    }

    private bool BuildBlocks()
    {
        // Branches to trap blocks (call ThrowHelper; int3, optionally with Win32 `push`) are NullCheck / bounds
        // checks: they do not split blocks, so symbolic state flows straight through the guarded code.
        bool IsTrapTarget(ulong va) => IsTrapTargetVa(va);

        var leaders = new SortedSet<int> { 0 };
        // Protected-range boundaries of a proven catch region split blocks
        // so the try region aligns with whole blocks; the split is a plain
        // fallthrough edge and changes no semantics by itself.
        if (_extraLeaderVas is not null)
            foreach (var leaderVa in _extraLeaderVas)
                if (_indexOfVa.TryGetValue(leaderVa, out var leaderIndex))
                    leaders.Add(leaderIndex);
        for (var i = 0; i < Instructions.Count; i++)
        {
            if (Elided.Contains(i) || TypeTestCasts.ContainsKey(i)) continue;
            var ins = Instructions[i];
            if (ins.FlowControl == FlowControl.ConditionalBranch && IsTrapTarget(ins.NearBranchTarget)) continue;
            if (IsNoReturnCall(ins) && i + 1 < Instructions.Count) { leaders.Add(i + 1); continue; }
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
            {
                if (_indexOfVa.TryGetValue(ins.NearBranchTarget, out var t)) leaders.Add(t);
                if (i + 1 < Instructions.Count) leaders.Add(i + 1);
            }
            else if (ins.FlowControl is FlowControl.Return or FlowControl.IndirectBranch && i + 1 < Instructions.Count)
                leaders.Add(i + 1);
            else if (ins.FlowControl == FlowControl.Interrupt && i + 1 < Instructions.Count && Instructions[i + 1].Mnemonic != Mnemonic.Int3)
                leaders.Add(i + 1);
        }

        var list = leaders.ToList();
        foreach (var jt in JumpTables.Values)
        {
            foreach (var tva in jt.Targets)
                if (_indexOfVa.TryGetValue(tva, out var idx)) leaders.Add(idx);
            if (jt.DefaultTargetVa != 0 && _indexOfVa.TryGetValue(jt.DefaultTargetVa, out var defIdx))
                leaders.Add(defIdx);
        }
        list = leaders.ToList();
        for (var n = 0; n < list.Count; n++)
        {
            var start = list[n];
            var end = n + 1 < list.Count ? list[n + 1] : Instructions.Count;
            var b = new NativeBlock { Start = start, End = end, Va = Instructions[start].IP };
            Blocks.Add(b);
            _blockAt[b.Va] = b;
        }

        var hasUnresolvedIndirectBranch = false;
        for (var bi = 0; bi < Blocks.Count; bi++)
        {
            var b = Blocks[bi];
            var last = LastLive(b);
            if (last < 0) { AddFallthrough(bi, b); continue; }
            var ins = Instructions[last];
            if (IsNoReturnCall(ins)) continue;   // never falls through
            switch (ins.FlowControl)
            {
                case FlowControl.ConditionalBranch:
                    if (_blockAt.TryGetValue(ins.NearBranchTarget, out var t)) b.Successors.Add(t);
                    AddFallthrough(bi, b);
                    break;
                case FlowControl.UnconditionalBranch:
                    if (_blockAt.TryGetValue(ins.NearBranchTarget, out var u)) b.Successors.Add(u);
                    break;
                case FlowControl.IndirectBranch when JumpTables.TryGetValue(last, out var jt):
                    foreach (var tva in jt.Targets.Distinct())
                        if (_blockAt.TryGetValue(tva, out var tb)) b.Successors.Add(tb);
                    if (jt.DefaultTargetVa != 0 && _blockAt.TryGetValue(jt.DefaultTargetVa, out var db) && !b.Successors.Contains(db))
                        b.Successors.Add(db);
                    break;
                case FlowControl.IndirectBranch:
                    hasUnresolvedIndirectBranch = true;
                    break;
                case FlowControl.Return or FlowControl.Interrupt:
                    break;
                default:
                    AddFallthrough(bi, b);
                    break;
            }
        }
        return hasUnresolvedIndirectBranch;
    }

    private void AddFallthrough(int idx, NativeBlock b)
    {
        if (idx + 1 < Blocks.Count) b.Successors.Add(Blocks[idx + 1]);
    }

    /// <summary>Index of the last non-elided instruction of a block, or -1.</summary>
    public int LastLive(NativeBlock b)
    {
        for (var i = b.End - 1; i >= b.Start; i--) if (!Elided.Contains(i)) return i;
        return -1;
    }

    internal bool HasIncomingStoresToSameScalarSlot(NativeBlock block)
    {
        if (ArgumentLocations.PointerSize != 8) return false;
        var stores = new HashSet<(Register Base, ulong Offset)>();
        foreach (var predecessor in block.Predecessors)
        {
            var i = LastLive(predecessor);
            if (i < 0) continue;
            if (Instructions[i].FlowControl == FlowControl.UnconditionalBranch)
                do { i--; } while (i >= predecessor.Start && Elided.Contains(i));
            if (i < predecessor.Start) continue;
            var store = Instructions[i];
            if (store.Mnemonic == Mnemonic.Mov && store.Op0Kind == OpKind.Memory
                && store.MemoryBase is Register.RSP or Register.RBP && store.MemoryIndex == Register.None
                && store.Op1Kind == OpKind.Register && store.Op1Register.IsGPR32()
                && !stores.Add((store.MemoryBase, store.MemoryDisplacement64)))
                return true;
        }
        return false;
    }

    /// <summary>Trap = the block's only real work is a call (with optional arg push) followed by int3 padding.</summary>
    private void MarkTraps()
    {
        foreach (var b in Blocks)
        {
            var live = Enumerable.Range(b.Start, b.End - b.Start).Where(i => !Elided.Contains(i)).ToList();
            if (IsPushCallInt3Trap(live, b.End))
            {
                b.IsTrap = true;
                b.Successors.Clear();
            }
            else if (live.Count >= 1 && live.All(i => Instructions[i].Mnemonic == Mnemonic.Int3))
            {
                b.IsTrap = true;
                b.IsPadding = true;
                b.Successors.Clear();
            }
            else if (live.Any(i => IsNoReturnCall(Instructions[i]))
                     && live.Where(i => Instructions[i].FlowControl == FlowControl.Call).All(i => IsRuntimeExceptionCall(Instructions[i])))
            {
                // Runtime-raised exception (failed cast, bounds, null): only exception factories/raise calls — implicit in CIL.
                // An indirect call/branch in the same block is real work (e.g. a
                // delegate invoke merged with a trailing trap stub); marking the
                // block trap would silently drop it, so decline and count.
                if (live.Any(i => Instructions[i].FlowControl is FlowControl.IndirectCall or FlowControl.IndirectBranch))
                    Diagnostics.ShapeCounters.Hit("trap-mark:indirect-call-in-block");
                else
                {
                    b.IsTrap = true;
                    b.Successors.Clear();
                }
            }
        }
    }

    private void PruneUnreachableColdBlocks(bool skipAlignmentNops)
    {
        if (Blocks.Count == 0) return;
        var reachable = new HashSet<NativeBlock> { Blocks[0] };
        var queue = new Queue<NativeBlock>();
        queue.Enqueue(Blocks[0]);
        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            foreach (var succ in cur.Successors)
                if (reachable.Add(succ)) queue.Enqueue(succ);
        }
        foreach (var b in Blocks)
        {
            if (reachable.Contains(b)) continue;
            if (skipAlignmentNops)
                b.IsEntryReachable = false;
            if (LastLive(b) < 0 || _elidedColdStarts.Contains(b.Start)
                || (skipAlignmentNops && b.Predecessors.Count == 0 && b.End == b.Start + 1
                    && Instructions[b.Start].Mnemonic == Mnemonic.Nop))
            {
                foreach (var successor in b.Successors)
                    successor.Predecessors.Remove(b);
                b.Successors.Clear();
                b.IsPadding = true;
            }
        }
    }

    private bool IsPushCallInt3Trap(List<int> live, int blockEnd)
    {
        if (live.Count == 0) return false;
        var pos = 0;
        while (pos < live.Count && pos < 2 && Instructions[live[pos]].Mnemonic is Mnemonic.Push or Mnemonic.Mov or Mnemonic.Xor) pos++;
        if (pos >= live.Count || Instructions[live[pos]].FlowControl != FlowControl.Call) return false;
        if (pos + 1 == live.Count)
            return blockEnd == Instructions.Count || Instructions[blockEnd].Mnemonic == Mnemonic.Int3;
        return live.Skip(pos + 1).All(i => Instructions[i].Mnemonic == Mnemonic.Int3);
    }

    // ------------------------------------------------------------------ liveness

    private static Register[] CallArgs => ArgumentLocations.AllArgRegisters(ArgumentLocations.Abi);
    private static Register[] CallClobbers => CallEmitter.Volatile;
    private Register[][]? _reads, _writes;

    private bool IsTailCall(int i, in Instruction ins) =>
        (ins.FlowControl == FlowControl.UnconditionalBranch
            && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
            && !_indexOfVa.ContainsKey(ins.NearBranchTarget))
        || (ins.FlowControl == FlowControl.IndirectBranch
            && !JumpTables.ContainsKey(i)
            && (ins.Op0Kind == OpKind.Memory || IsRegisterTailCandidate(i)));

    // A register jump in an epilogue may forward the incoming arguments without first reading them
    // explicitly. Preserve those values for the dispatcher, which still has to prove the call target.
    internal bool IsRegisterTailCandidate(int index)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || index <= 0 || JumpTables.ContainsKey(index)
            || Instructions[index] is not { FlowControl: FlowControl.IndirectBranch, Op0Kind: OpKind.Register })
            return false;
        // Epilogues can restore callee-saved registers before the frame adjustment:
        // add rsp,20h; pop rbx; jmp rax (or pop rbx; add rsp,20h; jmp rax).
        var k = index - 1;
        for (var pops = 0; k >= 0 && pops < 8; k--, pops++)
        {
            var ins = Instructions[k];
            if (ins is { Mnemonic: Mnemonic.Pop, Op0Kind: OpKind.Register }
                && IsCalleeSavedRegister(ins.Op0Register))
                continue;
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                && IsCalleeSavedRegister(ins.Op0Register)
                && BlockGraph.Normalize(ins.MemoryBase) == Register.RSP
                && ins.MemoryIndex == Register.None)
                continue;
            return ins is { Mnemonic: Mnemonic.Add, Op0Register: Register.RSP,
                    Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 } restore
                && (long)restore.GetImmediate(1) > 0;
        }
        return false;

        static bool IsCalleeSavedRegister(Register r) => BlockGraph.Normalize(r) is
            Register.RBX or Register.RBP or Register.RSI or Register.RDI
            or (>= Register.R12 and <= Register.R15);
    }

    private bool TryElideWin32MetadataGuard(Il2CppRegistration reg, int cmpIdx, int brIndex, int skipEnd, ulong flag, int flagLoadIdx = -1)
    {
        var store = Instructions[skipEnd - 1];
        if (store.Mnemonic != Mnemonic.Mov || store.Op0Kind != OpKind.Memory
            || store.MemorySize != MemorySize.UInt8 || DirectGlobalAddr(store) != flag)
            return false;
        var flagDefIdx = -1;
        if (store.Op1Kind == OpKind.Register && store.Op1Register.IsGPR8())
        {
            if (!TryProveFlagRegisterOneNoLiveness(store.Op1Register.GetFullRegister(), brIndex + 1, skipEnd, out flagDefIdx))
                return false;
        }
        else if (store.Op1Kind != OpKind.Immediate8 || store.Immediate8 != 1)
        {
            return false;
        }

        var usageRegs = new HashSet<Register>();
        var initCalls = 0;
        for (var k = brIndex + 1; k < skipEnd - 1; k++)
        {
            if (k == flagDefIdx) continue;
            var x = Instructions[k];
            if (IsMemoryFenceOrNop(x)) continue;
            if (x.Mnemonic == Mnemonic.Push)
            {
                if (x.Op0Kind is OpKind.Immediate32 or OpKind.Immediate8to32
                    && reg.MetadataUsages.ContainsKey(unchecked((uint)x.GetImmediate(0))))
                    continue;
                if (x.Op0Kind == OpKind.Register && usageRegs.Contains(Normalize(x.Op0Register)))
                    continue;
                return false;
            }
            if (x.Mnemonic == Mnemonic.Mov && x.Op0Kind == OpKind.Register
                && x.Op1Kind is OpKind.Immediate32 or OpKind.Immediate8to32
                && reg.MetadataUsages.ContainsKey(unchecked((uint)x.GetImmediate(1))))
            {
                usageRegs.Add(Normalize(x.Op0Register));
                continue;
            }
            if (x.Mnemonic == Mnemonic.Add && x.Op0Kind == OpKind.Register && x.Op0Register == Register.ESP
                && x.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32)
                continue;
            if (x.FlowControl == FlowControl.Call && CallKind(x) == Runtime.RuntimeHelperKind.MetadataInit)
            {
                initCalls++;
                usageRegs.Remove(Register.RAX);
                usageRegs.Remove(Register.RCX);
                usageRegs.Remove(Register.RDX);
                continue;
            }
            return false;
        }
        if (initCalls == 0) return false;
        if (flagLoadIdx >= 0)
        {
            var flagReg = Instructions[flagLoadIdx].Op0Register.GetFullRegister();
            // Keep the load if a later paired guard tests flagReg again — wait for dead-check only when flagReg is unused outside.
            if (!IsRegDeadFrom(flagReg, skipEnd))
            {
                // Still safe to elide if only a subsequent pure Win32 flag guard reads flagReg before it's overwritten.
                var nextCheckOnly = false;
                var scanEnd = Math.Min(Instructions.Count, skipEnd + 24);
                for (var j = skipEnd; j < scanEnd; j++)
                {
                    var y = Instructions[j];
                    if (y.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Return) break;
                    if (y.Mnemonic == Mnemonic.Test && y.Op0Kind == OpKind.Register && y.Op1Kind == OpKind.Register
                        && y.Op0Register.GetFullRegister() == flagReg && y.Op1Register.GetFullRegister() == flagReg
                        && FindBranchAfterCmp(j, flag) is >= 0 and var br2
                        && Instructions[br2].Mnemonic == Mnemonic.Jne
                        && _indexOfVa.TryGetValue(Instructions[br2].NearBranchTarget, out var end2)
                        && end2 > br2 + 3
                        && TryElideWin32MetadataGuard(reg, j, br2, end2, flag))
                    {
                        nextCheckOnly = true;
                        ElidedGuards++;
                        break;
                    }
                    if (InstructionTouchesReg(y, flagReg)) break;
                }
                if (!nextCheckOnly) return false;
            }
            Elided.Add(flagLoadIdx);
        }
        Elided.Add(cmpIdx);
        Elided.Add(brIndex);
        for (var k = brIndex + 1; k < skipEnd; k++) Elided.Add(k);
        return true;
    }

    /// <summary>
    /// Detects MSVC Win32 x86 dummy 1-byte <c>push ecx/eax/edx</c> instructions used as a shorter
    /// encoding of <c>sub esp, 4</c> either immediately after the frame setup or right before a
    /// 4-byte store overwrites <c>[esp]</c> without reading the pushed value.
    /// </summary>
    internal bool IsWin32DummySlotPush(int index)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win32) return false;
        var ins = Instructions[index];
        if (ins.Mnemonic != Mnemonic.Push || ins.Op0Kind != OpKind.Register
            || ins.Op0Register is not (Register.ECX or Register.EAX or Register.EDX))
            return false;
        var pushedFull = Normalize(ins.Op0Register);

        // Case (a): prologue dummy push right after `mov ebp, esp` (with only optional prior dummy pushes).
        if (index <= 4)
        {
            var sawMovEbpEsp = false;
            var clean = true;
            for (var k = index - 1; k >= 0; k--)
            {
                if (Elided.Contains(k)) continue;
                var prev = Instructions[k];
                if (prev.Mnemonic == Mnemonic.Mov && prev.Op0Kind == OpKind.Register && prev.Op0Register == Register.EBP
                    && prev.Op1Kind == OpKind.Register && prev.Op1Register == Register.ESP)
                {
                    sawMovEbpEsp = true;
                    break;
                }
                if (prev.Mnemonic == Mnemonic.Push && prev.Op0Kind == OpKind.Register
                    && prev.Op0Register is Register.ECX or Register.EAX or Register.EDX)
                    continue;
                clean = false;
                break;
            }
            if (sawMovEbpEsp && clean) return true;
        }

        // Case (b): followed within 1..4 straight-line instructions by a 4-byte overwrite of [esp].
        var steps = 0;
        for (var k = index + 1; k < Instructions.Count && steps < 4; k++)
        {
            if (Elided.Contains(k)) continue;
            steps++;
            var next = Instructions[k];
            if (next.FlowControl != FlowControl.Next) return false;

            if (next.Op0Kind == OpKind.Memory
                && next.MemoryBase == Register.ESP
                && next.MemoryIndex == Register.None
                && next.MemoryDisplacement64 == 0
                && next.Mnemonic is Mnemonic.Mov or Mnemonic.Movss or Mnemonic.Fstp or Mnemonic.Fst or Mnemonic.Movd
                && next.MemorySize is MemorySize.UInt32 or MemorySize.Int32 or MemorySize.Float32)
            {
                // Reject if the stored value reads the pushed register itself.
                if (next.OpCount >= 2 && next.Op1Kind == OpKind.Register && Normalize(next.Op1Register) == pushedFull)
                    return false;
                return true;
            }

            // Reject if any intervening instruction changes esp or accesses [esp].
            if (next.Mnemonic is Mnemonic.Push or Mnemonic.Pop) return false;
            if (next.OpCount > 0 && next.Op0Kind == OpKind.Register && Normalize(next.Op0Register) == Register.RSP)
                return false;
            if (next.Op0Kind == OpKind.Memory && next.MemoryBase == Register.ESP) return false;
            if (next.OpCount >= 2 && next.Op1Kind == OpKind.Memory && next.MemoryBase == Register.ESP) return false;
        }
        return false;
    }

    private void RecordInstructionRegisters(int index, in Instruction ins, InstructionInfo info, NativeBlock block)
    {
        _reads ??= new Register[Instructions.Count][];
        _writes ??= new Register[Instructions.Count][];
        var zeroIdiom = ins.Mnemonic is Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor or Mnemonic.Xorpd or Mnemonic.Sbb
            && ins.OpCount == 2 && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register;
        var dummyPushReg = IsWin32DummySlotPush(index) ? Normalize(ins.Op0Register) : Register.None;
        var jumpTable = ins.FlowControl == FlowControl.IndirectBranch ? JumpTables.GetValueOrDefault(index) : null;
        var reads = new List<Register>();
        var writes = new List<Register>();
        foreach (var u in info.GetUsedRegisters())
        {
            var r = Normalize(u.Register);
            if (!IsTracked(r)) continue;
            if (r != dummyPushReg && jumpTable is null && !zeroIdiom && u.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite)
                reads.Add(r);
            if (u.Access is OpAccess.Write or OpAccess.ReadWrite) writes.Add(r);
        }
        if (jumpTable is not null) reads.Add(jumpTable.IndexRegister);
        if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall || (jumpTable is null && IsTailCall(index, ins)))
        {
            reads.AddRange(_callReads(ins));
            if (CallKind(ins) != Runtime.RuntimeHelperKind.Win64StackProbe)
                writes.AddRange(CallClobbers);
        }
        if (ins.FlowControl == FlowControl.Return) reads.AddRange(_returnRegs);
        foreach (var register in reads)
            if (!block.Def.Contains(register)) block.Use.Add(register);
        block.Def.UnionWith(writes);
        _reads[index] = [.. reads];
        _writes[index] = [.. writes];
    }

    /// <summary>
    /// Whether register <paramref name="r"/> still holds a needed value after instruction <paramref name="index"/>
    /// (read before being overwritten later in the block, or live out of it). The instruction's own writes count.
    /// </summary>
    public bool IsLiveAfter(NativeBlock b, int index, Register r)
    {
        if (_writes?[index] is { } w && w.Contains(r)) return false;
        for (var k = index + 1; k < b.End; k++)
        {
            if (Elided.Contains(k) || _reads?[k] is not { } rd) continue;
            if (rd.Contains(r)) return true;
            if (_writes![k].Contains(r)) return false;
        }
        return b.LiveOut.Contains(r);
    }

    /// <summary>
    /// Whether the value written to <paramref name="r"/> by instruction <paramref name="index"/> is read before being
    /// overwritten later in the block or live out of it.
    /// </summary>
    internal bool IsDefLiveAfter(NativeBlock b, int index, Register r)
    {
        for (var k = index + 1; k < b.End; k++)
        {
            if (Elided.Contains(k) || _reads?[k] is not { } rd) continue;
            if (rd.Contains(r)) return true;
            if (_writes![k].Contains(r)) return false;
        }
        return b.LiveOut.Contains(r);
    }

    public static Register Normalize(Register r)
    {
        if (r == Register.None) return r;
        if (r is >= Register.ST0 and <= Register.ST7) return r;
        if (r.IsXMM() || r.IsYMM() || r.IsZMM()) return Register.XMM0 + (r.GetNumber() & 15);
        if (r.IsGPR()) return r.GetFullRegister();
        return Register.None;
    }

    public static bool IsTracked(Register r) =>
        r != Register.None && r != Register.RSP && r != Register.RIP && (r.IsGPR64() || r.IsXMM() || r is >= Register.ST0 and <= Register.ST7);

    private void ComputeLiveness()
    {
        var factory = new InstructionInfoFactory();
        foreach (var b in Blocks)
        {
            for (var i = b.Start; i < b.End; i++)
            {
                if (Elided.Contains(i)) continue;
                var ins = Instructions[i];
                RecordInstructionRegisters(i, ins, factory.GetInfo(ins), b);
            }
        }

        bool changed;
        do
        {
            changed = false;
            for (var n = Blocks.Count - 1; n >= 0; n--)
            {
                var b = Blocks[n];
                foreach (var s in b.Successors)
                    foreach (var r in s.LiveIn)
                        changed |= b.LiveOut.Add(r);
                foreach (var r in b.Use) changed |= b.LiveIn.Add(r);
                foreach (var r in b.LiveOut)
                    if (!b.Def.Contains(r)) changed |= b.LiveIn.Add(r);
            }
        } while (changed);
    }
}
