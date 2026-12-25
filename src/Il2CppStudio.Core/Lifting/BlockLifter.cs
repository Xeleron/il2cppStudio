using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Per-instruction dispatch inside one basic block; returns true when the block was terminated.</summary>
public sealed class BlockLifter(
    BlockGraph graph, RegisterTracker regs, InstructionTranslators arith, BranchTranslator branch,
    CallDispatcher calls, ReturnEmitter returns, Func<NativeBlock, bool> isInitPath,
    LoadMaterializer? loads = null, Func<ulong, Runtime.RuntimeHelperKind>? helperKind = null,
    IReadOnlySet<NativeBlock>? inlineJoinBlocks = null,
    Dictionary<NativeBlock, Register>? knownZeroOnEntry = null,
    Func<MetadataUsage, TypeSignature?>? resolveTypeSig = null)
{
    private const RflagsBits IntegerFlags = RflagsBits.OF | RflagsBits.SF | RflagsBits.ZF | RflagsBits.AF | RflagsBits.CF | RflagsBits.PF;
    private NativeRegisterZeroProof? _zeroProof;
    private readonly Dictionary<int, Expr> _capturedTypeTestObjects = [];

    public int Unsupported { get; private set; }

    /// <summary>Native instruction indices with no translation rule, for the provenance ledger.</summary>
    public List<int> UnsupportedIndices { get; } = [];

    /// <summary>
    /// Native instruction indices the lifter actually processed (including ranges folded into a
    /// recovered pair). Anything outside this set and outside the elided/trap sets is booked as
    /// unaccounted in the provenance ledger rather than claimed as reconstructed.
    /// </summary>
    public HashSet<int> VisitedIndices { get; } = [];

    /// <summary>
    /// Elides the <c>mov [frame+8], rbx</c> / <c>mov rbx, [rsp+70h]</c> pair that saves and restores a callee-saved
    /// register around a method body. They are pure ABI plumbing: without elision the epilogue loads surface as
    /// <c>stack[...]</c> reads (and the saved register looks like a live stack value at every join, so those reads can
    /// never be resolved). The ARM64 lifter already elides the same prologue/epilogue pattern.
    /// </summary>
    private bool TryElideCalleeSave(in Instruction ins, NativeBlock block)
    {
        if (!CalleeSaveElision.TryMatch(ins, out var reg, out var isStore)) return false;
        var disp = unchecked((long)ins.MemoryDisplacement64);
        long? key = ins.MemoryBase is Register.RSP or Register.ESP ? regs.SlotKey(disp)
            : regs.Get(ins.MemoryBase) is StackAddrPlaceholder p ? p.Key + disp
            : null;
        if (key is not { } k || !CalleeSaveElision.IsSaveSlot(k)) return false;
        if (isStore)
        {
            if (regs.Get(reg) is not NativeExpr) return false;   // a genuine value spill, not a register save
            regs.NoteCalleeSave(k, reg);
            return true;
        }
        return regs.IsCalleeSaveRestore(k, reg) && !block.LiveOut.Contains(reg);
    }

    /// <summary>Helper calls that cannot modify managed fields (no need to pin earlier loads).</summary>
    private bool IsPureHelperCall(in Instruction ins) =>
        ins.FlowControl == FlowControl.Call && helperKind is not null && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32
        && helperKind(ins.NearBranchTarget) is Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.MetadataInit
            or Runtime.RuntimeHelperKind.ObjectNew or Runtime.RuntimeHelperKind.ArrayNew or Runtime.RuntimeHelperKind.Box or Runtime.RuntimeHelperKind.Cast
            or Runtime.RuntimeHelperKind.Unbox or Runtime.RuntimeHelperKind.InterfaceLookup or Runtime.RuntimeHelperKind.ScopeCleanup
            or Runtime.RuntimeHelperKind.Win64StackProbe or Runtime.RuntimeHelperKind.NullCheck;

    /// <summary>True when the call's result is null-tested right away (`test rax,rax`) — isinst rather than castclass.</summary>
    private bool NextTestsRax(NativeBlock block, int i)
    {
        for (var k = i + 1; k < Math.Min(graph.Instructions.Count, i + 4); k++)
        {
            var x = graph.Instructions[k];
            if (x.Mnemonic == Mnemonic.Test && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX) return true;
            if (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX) return false;   // rax overwritten
        }
        return false;
    }

    public bool Lift(EmitContext ctx, NativeBlock block, NativeBlock? next, int depth = 0)
    {
        for (var i = block.Start; i < block.End; i++)
        {
            VisitedIndices.Add(i);
            if (graph.Elided.Contains(i)) continue;
            var ins = graph.Instructions[i];
            if (graph.TypeTestCaptures.TryGetValue(i, out var capReg))
                _capturedTypeTestObjects[i] = regs.Get(capReg);
            if (TryElideCalleeSave(ins, block)) continue;
            if (branch.Observe(ins)) continue;
            if (loads is not null && LoadMaterializer.WritesMemory(ins) && !IsPureHelperCall(ins)) loads.BeforeMemoryWrite(ctx, block, i);

            switch (ins.FlowControl)
            {
                case FlowControl.Call or FlowControl.IndirectCall:
                {
                    if (calls.TryEmitDelegateAllocation(ctx, graph, block, i) is var delegateConstructor && delegateConstructor > i)
                    {
                        for (var k = i; k <= delegateConstructor; k++) VisitedIndices.Add(k);
                        i = delegateConstructor;
                        continue;
                    }
                    if (calls.TryEmitInterfaceInvokePair(ctx, graph, block, i) is var indirect && indirect > i)
                    {
                        for (var k = i; k <= indirect; k++) VisitedIndices.Add(k);
                        i = indirect;
                        continue;
                    }
                    if (calls.TryEmitInterfaceDelegate(ctx, graph, block, i) is var constructor && constructor > i)
                    {
                        for (var k = i; k <= constructor; k++) VisitedIndices.Add(k);
                        i = constructor;
                        continue;
                    }
                    var (retUsed, expRet) = InspectReturnUsage(block, i);
                    if (calls.Handle(ctx, ins, (r, _) => regs.Get(r), NextTestsRax(block, i), retUsed, expRet)) return true;   // no-return helper emitted a throw
                    continue;
                }
                case FlowControl.Return:
                    returns.Emit(ctx);
                    return true;
                case FlowControl.ConditionalBranch:
                    if (graph.BlockAt(ins.NearBranchTarget) is { } t)
                    {
                        if (graph.TypeTestBranches.TryGetValue(i, out var ttb)
                            && resolveTypeSig?.Invoke(ttb.Target) is { } targetSig)
                        {
                            var objExpr = ttb.CaptureIndex >= 0 && _capturedTypeTestObjects.TryGetValue(ttb.CaptureIndex, out var captured)
                                ? captured : regs.Get(ttb.Object);
                            if (!t.IsTrap)
                            {
                                branch.BeforeSpill();
                                regs.SpillLiveOut(ctx, block);
                                branch.AfterSpill();
                            }
                            new IsInstExpr(objExpr, targetSig).Emit(ctx);
                            ctx.IL.Add(ttb.BranchOnSuccess ? CilOpCodes.Brtrue : CilOpCodes.Brfalse, t.Label);
                            continue;
                        }
                        var provenUntaken = !t.IsTrap && ins.ConditionCode == ConditionCode.ne
                            && i > block.Start && !graph.Elided.Contains(i - 1) && branch.HasUnwitnessedZeroTest
                            && graph.Instructions[i - 1] is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } test
                            && test.Op0Register == test.Op1Register && test.Op0Register == branch.ZeroTestRegister
                            && (_zeroProof ??= new(graph)).IsZeroBefore(i - 1, test.Op0Register);
                        if (!t.IsTrap)
                        {
                            branch.BeforeSpill();
                            regs.SpillLiveOut(ctx, block);
                            branch.AfterSpill();
                        }
                        if (!provenUntaken) branch.EmitConditional(ctx, ins, t, next, isInitPath);
                        if (knownZeroOnEntry is not null && branch.ZeroTestRegister != Register.None && !t.IsTrap)
                        {
                            if (ins.Mnemonic == Mnemonic.Jne && next is { Predecessors.Count: 1 })
                                knownZeroOnEntry[next] = branch.ZeroTestRegister;
                            else if (ins.Mnemonic == Mnemonic.Je && t.Predecessors.Count == 1)
                                knownZeroOnEntry[t] = branch.ZeroTestRegister;
                        }
                    }
                    continue;
                case FlowControl.UnconditionalBranch:
                    if (graph.BlockAt(ins.NearBranchTarget) is null && !graph.TryIndexOf(ins.NearBranchTarget, out _))
                    {
                        // Tail call (jmp to another function): call it, then return its result.
                        // On Win32, the caller's return address still occupies [esp], so stack args sit 4 bytes higher.
                        if (EmitTailCall(ctx, ins)) return true;
                        returns.Emit(ctx);
                        return true;
                    }
                    if (graph.BlockAt(ins.NearBranchTarget) is { } dup && !dup.IsTrap && depth < 2
                        && ((inlineJoinBlocks is not null && inlineJoinBlocks.Contains(dup))
                            || (dup.Predecessors.Count > 1 && dup.End - dup.Start <= 25
                                && !graph.HasIncomingStoresToSameScalarSlot(dup)
                                && dup.LiveIn.Any(r => r is not (Register.RSP or Register.RBP) && regs.TryGet(r, out var v) && !RegisterTracker.IsStorable(v)))))
                    {
                        var dupNext = graph.BlockAt(graph.Instructions[dup.End - 1].NextIP);
                        var dupFirst = ctx.IL.Count;
                        regs.NoteInlineEdge(block, dup);
                        if (!Lift(ctx, dup, dupNext, depth + 1) && dupNext is { IsTrap: false })
                            ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, dupNext.Label);
                        AnchorInlinedLabel(ctx, dup, dupFirst);
                        return true;
                    }
                    regs.SpillLiveOut(ctx, block);
                    if (graph.BlockAt(ins.NearBranchTarget) is { } u && !u.IsTrap) ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, u.Label);
                    return true;
                case FlowControl.IndirectBranch when graph.JumpTables.TryGetValue(i, out var jt):
                {
                    regs.SpillLiveOut(ctx, block);
                    Expr.EmitAs(ctx, regs.Get(jt.IndexRegister), ctx.Module.CorLibTypeFactory.Int32);
                    var labels = jt.Targets.Select(va => graph.BlockAt(va)!.Label).ToArray();
                    ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Switch, labels);
                    var def = jt.DefaultTargetVa != 0 ? graph.BlockAt(jt.DefaultTargetVa) : null;
                    if (def is not null && !def.IsTrap)
                        ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, def.Label);
                    else
                        ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, labels[0]);
                    return true;
                }
                case FlowControl.IndirectBranch when calls.TryEmitInternalCallTail(ctx, ins, returns.ReturnType):
                    returns.Emit(ctx);
                    return true;
                case FlowControl.IndirectBranch when ins.Op0Kind == OpKind.Memory && ins.MemoryIndex == Register.None
                    || ins.Op0Kind == OpKind.Register && regs.Get(ins.Op0Register) is MarkerExpr { Marker: MarkerKind.VTableEntry }:
                    // Tail call through a vtable / function pointer (jmp [rax+398h]); jump tables use jmp reg / [base+index*8].
                    if (EmitTailCall(ctx, ins)) return true;
                    returns.Emit(ctx);
                    return true;
                case FlowControl.IndirectBranch when graph.IsRegisterTailCandidate(i) && regs.RspDelta == 0
                    && (calls.TryEmitDelegateInvocation(ctx, ins, (r, _) => regs.Get(r), tailReturnType: returns.ReturnType)
                        || calls.TryEmitRgctxTailCall(ctx, ins, returns.ReturnType)
                        || calls.TryEmitInlinedPInvokeTail(ctx, ins, returns.ReturnType)):
                    returns.Emit(ctx);
                    return true;
                case FlowControl.Interrupt:
                    continue;   // int3 padding / after noreturn calls
            }

            var conditional = ins.ConditionCode != ConditionCode.None;
            if (conditional && ins.Mnemonic.ToString().StartsWith("Set", StringComparison.Ordinal)) { branch.EmitSet(ctx, ins); continue; }
            if (conditional && ins.Mnemonic.ToString().StartsWith("Cmov", StringComparison.Ordinal))
            {
                if (graph.TypeTestResults.TryGetValue(i, out var ttr)
                    && resolveTypeSig?.Invoke(ttr.Target) is { } cmovTargetSig)
                {
                    var objExpr = ttr.CaptureIndex >= 0 && _capturedTypeTestObjects.TryGetValue(ttr.CaptureIndex, out var captured)
                        ? captured : regs.Get(ttr.Object);
                    regs.Set(ttr.Destination, new IsInstExpr(objExpr, cmovTargetSig));
                    continue;
                }
                branch.EmitCmov(ctx, ins);
                branch.OnRegisterWritten(ins.Op0Register);
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Sbb && branch.EmitSbb(ctx, ins)) continue;
            if (ins.Mnemonic == Mnemonic.Adc && branch.EmitAdc(ctx, ins, arith.Writer)) continue;
            if (arith.Translate(ctx, ins))
            {
                if ((ins.RflagsModified & IntegerFlags) != 0) branch.NoteResult(ins.OpCount > 0 && ins.Op0Kind == OpKind.Register ? ins.Op0Register : Register.None);
                else if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Register) branch.OnRegisterWritten(ins.Op0Register);
                continue;
            }
            if (ins.Mnemonic is Mnemonic.Nop or Mnemonic.Int3 or Mnemonic.Prefetchw or Mnemonic.Prefetcht0) continue;
            Unsupported++;
            UnsupportedIndices.Add(i);
            ConversionLog.Record(ctx, $"unsupported instruction at 0x{ins.IP:X}: {ins}");
            if (ins.Op0Kind == OpKind.Register && ins.OpCount > 0) regs.Set(ins.Op0Register, new NativeExpr(ins.ToString()));
        }
        if (next is not null && !next.IsTrap && depth < 2 && inlineJoinBlocks is not null && inlineJoinBlocks.Contains(next))
        {
            var afterNext = graph.BlockAt(graph.Instructions[next.End - 1].NextIP);
            var nextFirst = ctx.IL.Count;
            regs.NoteInlineEdge(block, next);
            if (!Lift(ctx, next, afterNext, depth + 1) && afterNext is { IsTrap: false })
                ctx.IL.Add(AsmResolver.PE.DotNet.Cil.CilOpCodes.Br, afterNext.Label);
            AnchorInlinedLabel(ctx, next, nextFirst);
            return true;
        }
        regs.SpillLiveOut(ctx, block);
        return false;
    }

    /// <summary>
    /// Points an inlined join block's label at the copy just emitted. The block is skipped in the main loop, so its
    /// label would otherwise dangle; edges from paths that did not inline it (e.g. a tail branch to the block after
    /// an inlined predecessor) then reach the same code instead of a terminal throw.
    /// </summary>
    private static void AnchorInlinedLabel(EmitContext ctx, NativeBlock block, int firstInstruction)
    {
        if (block.Label.Instruction is null && ctx.IL.Count > firstInstruction)
            block.Label.Instruction = ctx.IL[firstInstruction];
    }

    /// <summary>Inspects the next few instructions after a call to see whether its return register is consumed.</summary>
    private (bool? ReturnUsed, ValueKind? ExpectedKind) InspectReturnUsage(NativeBlock block, int i)
    {
        for (var k = i + 1; k < Math.Min(block.End, i + 8); k++)
        {
            var x = graph.Instructions[k];
            if (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.ZMM0)
                return (true, ValueKind.R4);
            if (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.ZMM0
                && x.Mnemonic is Mnemonic.Ucomiss or Mnemonic.Ucomisd or Mnemonic.Comiss or Mnemonic.Comisd
                    or Mnemonic.Addss or Mnemonic.Addsd or Mnemonic.Subss or Mnemonic.Subsd
                    or Mnemonic.Mulss or Mnemonic.Mulsd or Mnemonic.Divss or Mnemonic.Divsd)
                return (true, ValueKind.R4);

            var writesRax = x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX;
            var overwritesRax = writesRax && (
                (x.Mnemonic == Mnemonic.Xor && x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
                || (x.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Lea
                    && !(x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
                    && !(x.Op1Kind == OpKind.Memory && (x.MemoryBase.GetFullRegister() == Register.RAX || x.MemoryIndex.GetFullRegister() == Register.RAX))));
            if (overwritesRax)
                return (false, null);

            if ((x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX)
                || (x.Mnemonic == Mnemonic.Push && x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX)
                || (x.Mnemonic is Mnemonic.Test or Mnemonic.Cmp && (
                    (x.Op0Kind == OpKind.Register && x.Op0Register.GetFullRegister() == Register.RAX)
                    || (x.Op1Kind == OpKind.Register && x.Op1Register.GetFullRegister() == Register.RAX))))
                return (true, ValueKind.I8);

            if (x.Mnemonic is Mnemonic.Call or Mnemonic.Jmp or Mnemonic.Ret or Mnemonic.Retf)
                break;
        }
        return (null, null);
    }

    private bool EmitTailCall(EmitContext ctx, in Instruction ins)
    {
        if (ins.FlowControl == FlowControl.IndirectBranch
            && calls.TryEmitDelegateInvocation(ctx, ins, (r, _) => regs.Get(r), tailReturnType: returns.ReturnType))
            return false;
        if (ArgumentLocations.Abi != NativeAbi.Win32)
            return calls.Handle(ctx, ins, (r, _) => regs.Get(r), tailFloatKind: returns.ScalarFloatKind);
        regs.RspDelta -= 4;
        try { return calls.Handle(ctx, ins, (r, _) => regs.Get(r), tailFloatKind: returns.ScalarFloatKind); }
        finally { regs.RspDelta += 4; }
    }
}
