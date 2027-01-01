using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Core.Lifting;

/// <summary>One proven handler-body operation over a parent-frame slot or a register.</summary>
public sealed record HandlerOp(
    string Kind,
    long Displacement,
    int Size,
    long Immediate,
    Register Register,
    Register SourceRegister);

/// <summary>
/// Emission plan for the narrowest proven exception region: one catch
/// clause (of however many try blocks the method carries; other regions
/// stay unemitted exactly as they are today, never flattened or dropped
/// into this one) whose typing dispatch is proven (single assignable
/// test, catch slot read, rethrow on no match), one continuation, and a
/// handler body inside the funclet made only of parent-frame slot and
/// register operations this analyzer can name exactly. Anything wider
/// declines with a generic reason: multiple clauses, a conditional branch
/// or call inside the handler body (a filter or a condition the region
/// form cannot yet prove — filters are never flattened into a plain
/// catch), an unproven frame form, or protected ranges that are open
/// ended or outside the method. A decline keeps the current lifted body
/// untouched; in particular a proven dispatch alone never licenses a
/// catch clause over a gap, which would swallow the handler body.
/// </summary>
public sealed record HandlerEmissionPlan(
    string DeclineReason,
    IReadOnlyList<HandlerOp> Ops,
    IReadOnlyList<(uint StartRva, uint EndRva)> ProtectedRanges,
    uint ContinuationRva,
    MetadataUsage? CatchTypeUsage,
    string FrameForm,
    long FrameDisplacement)
{
    public bool IsProven => DeclineReason == "none";

    // Independent, closed proof for a typed builder call. The slot-only
    // analyzer below continues to reject all calls.
    internal AsyncHandler? Async { get; init; }
}

public static class HandlerEmission
{
    public static HandlerEmissionPlan Analyze(
        X64ExceptionInfo eh,
        X64TryBlock tryBlock,
        X64CatchClause clause,
        IReadOnlyList<Instruction> funclet,
        Func<ulong, MetadataUsage?> tryGetUsage,
        Func<ulong, RuntimeHelperKind> helperKind,
        ulong imageBase,
        uint methodRva,
        uint methodEndRva)
    {
        HandlerEmissionPlan Decline(string reason, string frameForm = "unknown", long frameDisp = 0)
        {
            ShapeCounters.Hit($"eh-handler-plan:decline={reason}");
            return new HandlerEmissionPlan(reason, [], [], 0, null, frameForm, frameDisp);
        }

        // A clause beside sibling clauses in the same try block shares its
        // dispatch funclet sequence; emitting one clause of a multi-clause
        // dispatch would swallow the siblings' matching, so it declines.
        if (tryBlock.Catches.Count != 1) return Decline("multi-catch-clause");
        if (clause.ContinuationRvas is not { Count: 1 } continuations)
            return Decline("continuation-count");
        var continuationRva = continuations[0];
        if (continuationRva < methodRva || methodEndRva != 0 && continuationRva >= methodEndRva)
            return Decline("continuation-outside-method");

        var ranges = eh.ProtectedRanges(tryBlock);
        if (ranges.Count == 0) return Decline("no-protected-range");
        foreach (var (start, end) in ranges)
        {
            if (end <= start) return Decline("protected-range-open-ended");
            if (start < methodRva || methodEndRva != 0 && end > methodEndRva)
                return Decline("protected-range-outside-method");
            if (continuationRva >= start && continuationRva < end)
                return Decline("continuation-inside-try");
        }

        var evidence = ExceptionDispatchRecovery.Analyze(
            funclet, clause, tryGetUsage, helperKind, imageBase);
        if (!evidence.IsProvenSingleCatch)
            return Decline($"dispatch:{evidence.DeclineReason}");

        // The dispatch branch: the conditional branch the assignable test
        // feeds. Only the fallthrough-is-handler form (branch on no match
        // to the rethrow path) is proven here; the inverted form declines
        // until its own segment proof exists.
        var branchIndex = -1;
        for (var i = 0; i < funclet.Count && branchIndex < 0; i++)
        {
            if (funclet[i].FlowControl != FlowControl.Call
                || funclet[i].Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)) continue;
            for (var t = i + 1; t < funclet.Count && t <= i + 3 && branchIndex < 0; t++)
            {
                if (funclet[t].Mnemonic != Mnemonic.Test) continue;
                for (var b = t + 1; b < funclet.Count && b <= t + 4; b++)
                    if (funclet[b].FlowControl == FlowControl.ConditionalBranch)
                    {
                        branchIndex = b;
                        break;
                    }
            }
        }
        if (branchIndex < 0) return Decline("dispatch-branch-missing");
        var branch = funclet[branchIndex];
        if (branch.Mnemonic is not (Mnemonic.Je))
            return Decline($"dispatch-branch-form:{branch.Mnemonic}");
        var rethrowIndex = IndexOfIp(funclet, branch.NearBranchTarget);
        if (rethrowIndex <= branchIndex) return Decline("rethrow-segment-order");

        // Parent-frame register: the funclet receives the establisher frame
        // in RDX and mirrors the parent frame pointer from it, or accesses
        // the parent frame through RDX directly. The displacement added by
        // a lea is part of every parent-slot address that follows.
        var frameReg = Register.None;
        var frameForm = "direct-rdx";
        long frameDisp = 0;
        for (var i = 0; i < branchIndex; i++)
        {
            var ins = funclet[i];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && ins.Op1Kind == OpKind.Register && ins.Op1Register == Register.RDX)
            {
                frameReg = ins.Op0Register;
                frameForm = "mov-rdx";
                frameDisp = 0;
            }
            else if (ins.Mnemonic == Mnemonic.Lea && ins.Op0Kind == OpKind.Register
                && ins.MemoryBase == Register.RDX && ins.MemoryIndex == Register.None)
            {
                frameReg = ins.Op0Register;
                frameForm = "lea-rdx";
                frameDisp = (long)ins.MemoryDisplacement64;
            }
        }
        if (frameReg == Register.None) frameReg = Register.RDX;

        // Handler body: fallthrough of the dispatch branch up to the jump
        // into the funclet epilogue (which returns the continuation to the
        // runtime). A call or conditional branch inside is work this slice
        // cannot yet lift with parent-frame locals, so it declines rather
        // than emitting a catch that drops it.
        var ops = new List<HandlerOp>();
        var i2 = branchIndex + 1;
        var terminated = false;
        for (; i2 < funclet.Count; i2++)
        {
            var ins = funclet[i2];
            if (ins.FlowControl == FlowControl.UnconditionalBranch
                && ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32)
            {
                var target = IndexOfIp(funclet, ins.NearBranchTarget);
                if (target <= i2) return Decline("handler-jump-backward", frameForm, frameDisp);
                // Everything from the jump target on must be epilogue or
                // the rethrow segment; a second body would be dropped.
                for (var j = target; j < funclet.Count; j++)
                {
                    if (j >= rethrowIndex) break;
                    if (funclet[j].Mnemonic is not (Mnemonic.Add or Mnemonic.Pop
                        or Mnemonic.Ret or Mnemonic.Nop or Mnemonic.Mov))
                        return Decline($"handler-epilogue-form:{funclet[j].Mnemonic}", frameForm, frameDisp);
                }
                terminated = true;
                break;
            }
            if (ins.FlowControl == FlowControl.Call)
                return Decline($"handler-call:{helperKind(ins.NearBranchTarget)}", frameForm, frameDisp);
            if (ins.FlowControl == FlowControl.ConditionalBranch
                || ins.Mnemonic is Mnemonic.Test or Mnemonic.Cmp)
                return Decline("handler-conditional-branch", frameForm, frameDisp);
            if (ins.Mnemonic == Mnemonic.Ret) { terminated = true; break; }
            if (ins.Mnemonic == Mnemonic.Nop) continue;

            var memBase = ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory
                ? ins.MemoryBase : Register.None;
            var isParentSlot = memBase == frameReg && ins.MemoryIndex == Register.None;
            var isIndexedParentSlot = memBase == frameReg
                && ins.MemoryIndex != Register.None;
            var disp = isParentSlot ? (long)ins.MemoryDisplacement64 + frameDisp : 0;
            var size = ins.MemorySize.GetSize();
            switch (ins.Mnemonic)
            {
                case Mnemonic.Inc when isParentSlot && ins.OpCount == 1:
                    ops.Add(new HandlerOp("inc-slot", disp, size, 1, Register.None, Register.None));
                    break;
                case Mnemonic.Dec when isParentSlot && ins.OpCount == 1:
                    ops.Add(new HandlerOp("dec-slot", disp, size, -1, Register.None, Register.None));
                    break;
                case Mnemonic.Add or Mnemonic.Sub when isParentSlot && ins.OpCount == 2
                    && ins.GetOpKind(1) is OpKind.Immediate8 or OpKind.Immediate8to32
                        or OpKind.Immediate32 or OpKind.Immediate32to64:
                    var imm = (long)ins.GetImmediate(1);
                    ops.Add(new HandlerOp("add-slot-imm", disp, size,
                        ins.Mnemonic == Mnemonic.Sub ? -imm : imm, Register.None, Register.None));
                    break;
                case Mnemonic.Mov when isParentSlot && ins.Op0Kind == OpKind.Memory
                    && ins.GetOpKind(1) is OpKind.Immediate8 or OpKind.Immediate8to32
                        or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64:
                    ops.Add(new HandlerOp("store-slot-imm", disp, size, (long)ins.GetImmediate(1),
                        Register.None, Register.None));
                    break;
                case Mnemonic.Mov when isParentSlot && ins.Op0Kind == OpKind.Memory
                    && ins.Op1Kind == OpKind.Register:
                    ops.Add(new HandlerOp("store-slot-reg", disp, size, 0,
                        Register.None, ins.Op1Register));
                    break;
                case Mnemonic.Mov when isIndexedParentSlot && ins.Op0Kind == OpKind.Memory
                    && ins.Op1Kind == OpKind.Register:
                    // Buffer element store: parent-frame base plus a scaled
                    // index register. Named exactly so the emitter can size
                    // the buffer-identity proof; it never emits on shape
                    // alone (the buffer may be a stack array with no local
                    // identity in the lifted body).
                    ops.Add(new HandlerOp("store-indexed-slot-reg",
                        (long)ins.MemoryDisplacement64 + frameDisp, size,
                        ins.MemoryIndexScale, ins.MemoryIndex, ins.Op1Register));
                    break;
                case Mnemonic.Mov or Mnemonic.Movsxd or Mnemonic.Movzx or Mnemonic.Movsx
                    when isParentSlot && ins.Op0Kind == OpKind.Register:
                    ops.Add(new HandlerOp(
                        ins.Mnemonic == Mnemonic.Mov ? "load-slot" : "load-slot-extend",
                        disp, size, 0, ins.Op0Register, Register.None));
                    break;
                case Mnemonic.Mov when ins.Op0Kind == OpKind.Register
                    && ins.GetOpKind(1) is OpKind.Immediate8 or OpKind.Immediate8to32
                        or OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64:
                    ops.Add(new HandlerOp("mov-reg-imm", 0, ins.Op0Register.GetSize(),
                        (long)ins.GetImmediate(1), ins.Op0Register, Register.None));
                    break;
                case Mnemonic.Mov when ins.Op0Kind == OpKind.Register
                    && ins.Op1Kind == OpKind.Register:
                    ops.Add(new HandlerOp("mov-reg-reg", 0, ins.Op0Register.GetSize(), 0,
                        ins.Op0Register, ins.Op1Register));
                    break;
                case Mnemonic.Lea when ins.Op0Kind == OpKind.Register
                    && ins.IsIPRelativeMemoryOperand:
                    var targetRva = ins.IPRelativeMemoryAddress - imageBase;
                    ops.Add(new HandlerOp(
                        targetRva == continuationRva ? "lea-continuation" : "lea-global",
                        0, 8, (long)targetRva, ins.Op0Register, Register.None));
                    break;
                default:
                    // Name the accepted prefix and the following handler
                    // shape so an indexed parent-slot body (buffer element
                    // store plus counter work) is sized before it is
                    // proven; the decline itself is unchanged.
                    var prefix = ops.Count == 0 ? "none"
                        : string.Join("-", ops.Select(o => o.Kind).Take(4));
                    var following = new List<string>();
                    for (var j = i2 + 1; j < funclet.Count && following.Count < 6; j++)
                    {
                        if (funclet[j].FlowControl is FlowControl.UnconditionalBranch
                            or FlowControl.ConditionalBranch or FlowControl.Call
                            || funclet[j].Mnemonic == Mnemonic.Ret) break;
                        following.Add(funclet[j].Mnemonic.ToString());
                    }
                    return Decline(
                        $"handler-op:{ins.Mnemonic}:{(memBase == Register.None ? "nomem" : memBase == frameReg ? "parent" : "otherbase")}"
                        + $":op0{ins.Op0Kind}:op1{(ins.OpCount > 1 ? ins.GetOpKind(1).ToString() : "none")}:size{size}:index{ins.MemoryIndex}:scale{ins.MemoryIndexScale}"
                        + $":prefix{prefix}:following{(following.Count == 0 ? "none" : string.Join("-", following))}",
                        frameForm, frameDisp);
            }
        }
        if (!terminated) return Decline("handler-unterminated", frameForm, frameDisp);
        if (ops.Count == 0) return Decline("handler-empty", frameForm, frameDisp);

        if (ShapeCounters.Enabled)
        {
            var tokens = string.Join("-", ops.Select(op =>
                $"{op.Kind}:size{op.Size}"
                + (op.Kind == "store-indexed-slot-reg"
                    ? $":index{op.Register}:scale{op.Immediate}:src{op.SourceRegister}"
                    : op.Kind.Contains("slot")
                    ? $":disp{(op.Displacement - frameDisp == clause.CatchObjectDisplacement ? "catchslot" : "other")}"
                    : op.Kind == "mov-reg-imm"
                        ? $":imm{(op.Immediate == continuationRva ? "continuation-rva" : op.Immediate == (long)continuationRva - methodRva ? "continuation-offset" : op.Immediate == 0 ? "zero" : "other")}:reg{op.Register}"
                        : $":reg{op.Register}")));
            ShapeCounters.Hit(
                $"eh-handler-ops:{tokens}:frame={frameForm}:ranges{Math.Min(ranges.Count, 4)}"
                + $":tryblocks{Math.Min(eh.TryBlocks.Count, 4)}");
        }
        ShapeCounters.Hit("eh-handler-plan:decline=none");
        return new HandlerEmissionPlan(
            "none", ops, ranges, continuationRva,
            evidence.CatchTypeUsages[0], frameForm, frameDisp);
    }

    private static int IndexOfIp(IReadOnlyList<Instruction> instructions, ulong ip)
    {
        for (var i = 0; i < instructions.Count; i++)
            if (instructions[i].IP == ip) return i;
        return -1;
    }
}
