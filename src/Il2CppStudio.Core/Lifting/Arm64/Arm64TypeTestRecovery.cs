using AsmArm64;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting.Arm64;

/// <summary>
/// A proven inlined class-hierarchy type test spanning two blocks: the
/// header block compares hierarchy depths and branches to the fail block
/// when the object's depth is below the target's; the second block loads
/// the hierarchy array, indexes it by target depth minus one, and
/// branches to the same fail block when that entry is not the target
/// descriptor. Together the two branches are exactly
/// <c>obj is Target</c> failing, so the translator may emit one
/// <c>isinst</c> branch at the header and skip the second stage. Any
/// deviation — a different fail target, an extra predecessor, a live
/// scratch register, an unproven object or target identity at emission
/// time — declines and the native shape stays visible residue.
/// </summary>
internal sealed record Arm64HierarchyTypeTest(
    int ObjReg, int TargetReg, int KlassReg, ulong FailVa,
    int HeaderBranchIdx, int SecondStartIdx, Arm64Block? FailBlock,
    int HierReg, int DepthTargetReg, Arm64Block? SuccessBlock);

internal static class Arm64TypeTestRecovery
{
    /// <summary>
    /// Annotates every exact two-stage hierarchy test in the function.
    /// Depth/hierarchy offsets come from the descriptor layout table for
    /// the binary's metadata version, never from the shape alone.
    /// Returns the number annotated; emission still re-proves object and
    /// target identity from the translator's expressions.
    /// </summary>
    internal static List<Arm64HierarchyTypeTest> Annotate(
        List<Arm64Insn> insns, List<Arm64Block> blocks,
        long depthOffset, long hierarchyOffset)
    {
        var tests = new List<Arm64HierarchyTypeTest>();
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_ARM64_TYPE_TEST") == "1")
            return tests;
        var byVa = new Dictionary<ulong, Arm64Block>();
        foreach (var b in blocks) byVa.TryAdd(b.Va, b);
        var blockStarts = blocks.Select(b => b.Start).ToHashSet();
        for (var branchIdx = 4; branchIdx + 5 < insns.Count; branchIdx++)
        {
            if (!TryMatchHeader(insns, branchIdx, depthOffset,
                    out var objReg, out var targetReg, out var klassReg,
                    out var depthTargetReg, out var failVa, out var shapeStart))
                continue;
            ShapeCounters.Hit("arm64-type-test:header-matched");
            // No branch may enter the shape mid-way: a block starting
            // inside it (other than at the second stage, the header
            // branch fallthrough) would reach the walk without the
            // depth stage, or the branch without the loads.
            var secondBlock = blocks.FirstOrDefault(b => b.Start == branchIdx + 1);
            if (Enumerable.Range(shapeStart + 1, branchIdx + 5 - shapeStart)
                    .Any(i => i != branchIdx + 1 && blockStarts.Contains(i))
                || (secondBlock is not null
                    && (secondBlock.Predecessors.Count != 1
                        || !(secondBlock.Predecessors[0].Start <= branchIdx
                             && branchIdx < secondBlock.Predecessors[0].End))))
            {
                ShapeCounters.Hit("arm64-type-test-decline:mid-shape-entry");
                continue;
            }
            if (!TryMatchSecond(insns, branchIdx + 1, klassReg, targetReg, depthTargetReg,
                    hierarchyOffset, failVa, out var hierReg, out var successVa))
            {
                ShapeCounters.Hit("arm64-type-test-decline:second-shape:"
                    + string.Join(",", Enumerable.Range(branchIdx + 1, 5)
                        .Select(i => insns[i].Ins.Mnemonic.ToString()))
                    + SecondShapeDetail(insns, branchIdx + 1, klassReg, targetReg, depthTargetReg));
                continue;
            }
            byVa.TryGetValue(failVa, out var fail);
            Arm64Block? success = null;
            if (successVa != 0 && !byVa.TryGetValue(successVa, out success))
            {
                ShapeCounters.Hit("arm64-type-test-decline:success-block");
                continue;
            }
            // Scratch values the walk computes must be dead on both
            // exits, or skipping it would delete a value a successor
            // still reads. The object and target registers are only
            // read by the recovered test, never written.
            var scratch = new[] { hierReg, depthTargetReg };
            var containing = blocks.LastOrDefault(b => b.Start <= branchIdx + 5 && branchIdx + 5 < b.End);
            var hierLiveOut = containing?.LiveOut.Contains(hierReg) ?? false;
            var depthLiveOut = containing?.LiveOut.Contains(depthTargetReg) ?? false;
            var failLiveIn = (fail?.LiveIn.Contains(hierReg) ?? false)
                || (fail?.LiveIn.Contains(depthTargetReg) ?? false);
            var depthReadsAfter = ReadsScratchAfter(
                insns, containing, branchIdx + 6, [depthTargetReg]);
            // A live hierarchy register that is the descriptor register
            // is recoverable: on the success path its value is exactly
            // the target descriptor, which the translator restores. A
            // live depth, a fail-path read, or a hierarchy register
            // distinct from the descriptor declines.
            if (failLiveIn || (depthLiveOut && depthTargetReg != hierReg)
                || (depthReadsAfter && depthTargetReg != hierReg)
                || (hierLiveOut && hierReg != klassReg))
            {
                ShapeCounters.Hit("arm64-type-test-decline:scratch-live:"
                    + $"hierLiveOut{(hierLiveOut ? "yes" : "no")}"
                    + $":depthLiveOut{(depthLiveOut ? "yes" : "no")}"
                    + $":failLiveIn{(failLiveIn ? "yes" : "no")}"
                    + $":hierIsKlass{(hierReg == klassReg ? "yes" : "no")}");
                continue;
            }
            tests.Add(new Arm64HierarchyTypeTest(objReg, targetReg, klassReg, failVa,
                branchIdx, branchIdx + 1, fail, hierReg, depthTargetReg, success));
            ShapeCounters.Hit("arm64-type-test:annotated");
            branchIdx += 5;
        }
        return tests;
    }

    private static bool ReadsScratchAfter(
        List<Arm64Insn> insns, Arm64Block? containing, int start, int[] scratch)
    {
        if (containing is null) return true;
        var live = scratch.ToHashSet();
        var defs = new List<int>(2);
        var reads = new List<int>(4);
        for (var i = start; i < containing.End && live.Count > 0; i++)
        {
            defs.Clear();
            reads.Clear();
            Arm64Lifter.ClassifyOperands(insns[i].Ins, defs, reads);
            if (reads.Any(live.Contains)) return true;
            live.ExceptWith(defs);
        }
        return false;
    }

    /// <summary>
    /// Header stage, ending at the depth branch:
    /// <c>ldr klass,[obj]; ldrb dObj,[klass,#depth];
    /// ldrb dTarget,[target,#depth]; cmp dObj,dTarget; b.lo fail</c>
    /// with the two depth loads in either order and unrelated
    /// instructions allowed before the descriptor load. Nothing between
    /// the descriptor load and the branch may write the object, target
    /// or descriptor register, and no other branch may enter mid-shape.
    /// </summary>
    private static bool TryMatchHeader(
        List<Arm64Insn> insns, int branchIdx, long depthOffset,
        out int objReg, out int targetReg, out int klassReg,
        out int depthTargetReg, out ulong failVa, out int shapeStart)
    {
        objReg = targetReg = klassReg = depthTargetReg = -1;
        failVa = 0;
        shapeStart = branchIdx;
        var end = branchIdx + 1;
        var branch = insns[branchIdx];
        if (!IsCondBranch(branch.Ins, Arm64ConditionalKind.LO)) return false;
        ShapeCounters.Hit("arm64-type-test:lo-branch");
        failVa = Arm64Lifter.BranchTarget(branch.Address, branch.Ins, 1);
        if (failVa == 0 || failVa == branch.Address + 4) return false;

        var cmp = insns[end - 2].Ins;
        if (cmp.Mnemonic != Arm64Mnemonic.CMP || cmp.OperandCount < 2
            || cmp.GetOperand(0).Kind != Arm64OperandKind.Register
            || cmp.GetOperand(1).Kind != Arm64OperandKind.Register
            || !IsUnshifted(cmp, 2))
            return false;
        var depthObjReg = Arm64Lifter.RegKey((Arm64RegisterOperand)cmp.GetOperand(0));
        depthTargetReg = Arm64Lifter.RegKey((Arm64RegisterOperand)cmp.GetOperand(1));
        if (depthObjReg < 0 || depthTargetReg < 0 || depthObjReg == depthTargetReg)
            return false;
        ShapeCounters.Hit("arm64-type-test:depth-cmp");

        // The two depth loads immediately precede the compare, in
        // either order; identify object/target sides by which depth
        // register each load defines.
        var loadA = insns[end - 3].Ins;
        var loadB = insns[end - 4].Ins;
        if (!TryDepthLoad(loadA, depthOffset, out var dstA, out var baseA)
            || !TryDepthLoad(loadB, depthOffset, out var dstB, out var baseB))
            return false;
        if (dstA == depthObjReg && dstB == depthTargetReg)
        {
            klassReg = baseA;
            targetReg = baseB;
        }
        else if (dstB == depthObjReg && dstA == depthTargetReg)
        {
            klassReg = baseB;
            targetReg = baseA;
        }
        else return false;
        if (klassReg < 0 || targetReg < 0 || klassReg == targetReg
            || depthObjReg == klassReg || depthObjReg == targetReg
            || depthTargetReg == klassReg || depthTargetReg == targetReg)
            return false;
        ShapeCounters.Hit("arm64-type-test:depth-loads");

        // Descriptor load from the object header, shortly before the
        // depth loads, with no intervening write to object, target or
        // descriptor and no call in between.
        for (var i = end - 5; i >= Math.Max(0, end - 12); i--)
        {
            var ins = insns[i].Ins;
            if (TryDescriptorLoad(ins, klassReg, out objReg))
            {
                if (objReg < 0 || objReg == klassReg || objReg == targetReg
                    || objReg == depthObjReg || objReg == depthTargetReg)
                    return false;
                shapeStart = i;
                return !WritesAny(insns, i + 1, end - 4, objReg, klassReg);
            }
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                or Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.RET)
                return false;
            var defs = new List<int>(2);
            var reads = new List<int>(4);
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (defs.Contains(klassReg))
                return false;
        }
        return false;
    }

    /// <summary>
    /// Second stage, immediately after the header branch:
    /// <c>ldr hier,[klass,#hierarchy]; add hier,hier,dTarget,lsl #3;
    /// ldur hier,[hier,#-8]; cmp hier,target; b.ne fail</c>.
    /// </summary>
    private static bool TryMatchSecond(
        List<Arm64Insn> insns, int s, int klassReg, int targetReg,
        int depthTargetReg, long hierarchyOffset, ulong failVa,
        out int hierReg, out ulong successVa)
    {
        hierReg = -1;
        successVa = 0;
        if (s + 4 >= insns.Count) return false;

        var hierLoad = insns[s].Ins;
        if (hierLoad.Mnemonic != Arm64Mnemonic.LDR || hierLoad.OperandCount != 2
            || hierLoad.GetOperand(0).Kind != Arm64OperandKind.Register
            || hierLoad.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var hierLoadReg = Arm64Lifter.RegKey((Arm64RegisterOperand)hierLoad.GetOperand(0));
        var hierAcc = ((Arm64MemoryOperand)hierLoad.GetOperand(1)).Accessor;
        if (hierLoadReg < 0 || hierLoadReg == targetReg
            || Arm64Lifter.RawRegKey(hierAcc.BaseRegister) != klassReg
            || hierAcc.HasIndexRegister || hierAcc.IsPreIncrement
            || hierAcc.Immediate != hierarchyOffset)
            return false;

        var add = insns[s + 1].Ins;
        if (add.Mnemonic != Arm64Mnemonic.ADD || add.OperandCount < 3
            || add.GetOperand(0).Kind != Arm64OperandKind.Register
            || add.GetOperand(1).Kind != Arm64OperandKind.Register
            || add.GetOperand(2).Kind != Arm64OperandKind.Register)
            return false;
        hierReg = Arm64Lifter.RegKey((Arm64RegisterOperand)add.GetOperand(0));
        if (hierReg < 0 || hierReg == targetReg
            || Arm64Lifter.RegKey((Arm64RegisterOperand)add.GetOperand(1)) != hierLoadReg
            || Arm64Lifter.RegKey((Arm64RegisterOperand)add.GetOperand(2)) != depthTargetReg
            || !HasShift(add, 3, Arm64ShiftKind.LSL, 3))
            return false;

        var entryLoad = insns[s + 2].Ins;
        if (entryLoad.Mnemonic is not (Arm64Mnemonic.LDUR or Arm64Mnemonic.LDR)
            || entryLoad.OperandCount != 2
            || entryLoad.GetOperand(0).Kind != Arm64OperandKind.Register
            || entryLoad.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var entryAcc = ((Arm64MemoryOperand)entryLoad.GetOperand(1)).Accessor;
        if (Arm64Lifter.RegKey((Arm64RegisterOperand)entryLoad.GetOperand(0)) != hierReg
            || Arm64Lifter.RawRegKey(entryAcc.BaseRegister) != hierReg
            || entryAcc.HasIndexRegister || entryAcc.IsPreIncrement
            || entryAcc.Immediate != -8)
            return false;

        var cmp = insns[s + 3].Ins;
        if (cmp.Mnemonic != Arm64Mnemonic.CMP || cmp.OperandCount < 2
            || cmp.GetOperand(0).Kind != Arm64OperandKind.Register
            || cmp.GetOperand(1).Kind != Arm64OperandKind.Register
            || Arm64Lifter.RegKey((Arm64RegisterOperand)cmp.GetOperand(0)) != hierReg
            || Arm64Lifter.RegKey((Arm64RegisterOperand)cmp.GetOperand(1)) != targetReg
            || !IsUnshifted(cmp, 2))
            return false;

        var branch = insns[s + 4];
        if (IsCondBranch(branch.Ins, Arm64ConditionalKind.NE))
            return Arm64Lifter.BranchTarget(branch.Address, branch.Ins, 1) == failVa;
        // Success-branch form: b.eq success with the fail code as the
        // fallthrough after the walk. The header depth branch must
        // target that same fallthrough fail block.
        if (IsCondBranch(branch.Ins, Arm64ConditionalKind.EQ)
            && branch.Address + 4 == failVa)
        {
            successVa = Arm64Lifter.BranchTarget(branch.Address, branch.Ins, 1);
            return successVa != 0 && successVa != failVa;
        }
        return false;
    }

    private static string SecondShapeDetail(List<Arm64Insn> insns, int s,
        int klassReg, int targetReg, int depthTargetReg)
    {
        string Mem(int i) => insns[s + i].Ins.OperandCount >= 2
            && insns[s + i].Ins.GetOperand(1).Kind == Arm64OperandKind.Memory
            ? ((Arm64MemoryOperand)insns[s + i].Ins.GetOperand(1)).Accessor is var acc
                ? $"base{Arm64Lifter.RawRegKey(acc.BaseRegister)}:disp{acc.Immediate}"
                  + $":idx{(acc.HasIndexRegister ? Arm64Lifter.RawRegKey(acc.IndexRegister).ToString() : "no")}"
                : "?"
            : "nomem";
        string Reg(int i, int op) => insns[s + i].Ins.OperandCount > op
            && insns[s + i].Ins.GetOperand(op).Kind == Arm64OperandKind.Register
            ? Arm64Lifter.RegKey((Arm64RegisterOperand)insns[s + i].Ins.GetOperand(op)).ToString()
            : "?";
        var add = insns[s + 1].Ins;
        var shift = add.OperandCount > 3
            ? add.GetOperand(3).Kind.ToString() : "none";
        var branch = insns[s + 4].Ins;
        var cond = branch.Mnemonic == Arm64Mnemonic.B && branch.OperandCount == 2
            ? ((Arm64EnumOperand)branch.GetOperand(0)).AsConditional.ToString() : "?";
        return $":hier{Mem(0)}:add{Reg(1, 0)},{Reg(1, 1)},{Reg(1, 2)}/{shift}"
            + $":entry{Mem(2)}:cmp{Reg(3, 0)},{Reg(3, 1)}:cond{cond}"
            + $":klass{klassReg}:target{targetReg}:depth{depthTargetReg}";
    }

    private static bool IsCondBranch(in Arm64Instruction ins, Arm64ConditionalKind cond) =>
        ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 2
        && ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional == cond;

    private static bool TryDepthLoad(
        in Arm64Instruction ins, long depthOffset, out int dstReg, out int baseReg)
    {
        dstReg = baseReg = -1;
        if (ins.Mnemonic != Arm64Mnemonic.LDRB || ins.OperandCount != 2
            || ins.GetOperand(0).Kind != Arm64OperandKind.Register
            || ins.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        var acc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
        if (acc.HasIndexRegister || acc.IsPreIncrement || acc.Immediate != depthOffset)
            return false;
        dstReg = Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0));
        baseReg = Arm64Lifter.RawRegKey(acc.BaseRegister);
        return dstReg >= 0 && baseReg >= 0 && baseReg != 99;
    }

    private static bool TryDescriptorLoad(in Arm64Instruction ins, int klassReg, out int objReg)
    {
        objReg = -1;
        if (ins.Mnemonic != Arm64Mnemonic.LDR || ins.OperandCount != 2
            || ins.GetOperand(0).Kind != Arm64OperandKind.Register
            || ins.GetOperand(1).Kind != Arm64OperandKind.Memory)
            return false;
        if (Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) != klassReg)
            return false;
        var acc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
        if (acc.HasIndexRegister || acc.IsPreIncrement || acc.Immediate != 0)
            return false;
        objReg = Arm64Lifter.RawRegKey(acc.BaseRegister);
        return objReg >= 0 && objReg != 99;
    }

    /// <summary>True when no shift/extend operand alters the compare's
    /// second register (absent, or present with amount zero).</summary>
    private static bool IsUnshifted(in Arm64Instruction ins, int operandIndex)
    {
        if (ins.OperandCount <= operandIndex) return true;
        var op = ins.GetOperand(operandIndex);
        return op.Kind switch
        {
            Arm64OperandKind.Shift => ((Arm64ShiftOperand)op).Amount == 0,
            Arm64OperandKind.Extend => ((Arm64ExtendOperand)op).Amount == 0,
            _ => false,
        };
    }

    private static bool HasShift(in Arm64Instruction ins, int operandIndex,
        Arm64ShiftKind kind, int amount)
    {
        if (ins.OperandCount <= operandIndex) return false;
        var op = ins.GetOperand(operandIndex);
        if (op.Kind == Arm64OperandKind.Shift)
        {
            var shift = (Arm64ShiftOperand)op;
            return shift.ShiftKind == kind && shift.Amount == amount;
        }
        if (op.Kind == Arm64OperandKind.Extend)
        {
            var extend = (Arm64ExtendOperand)op;
            return kind == Arm64ShiftKind.LSL && extend.Amount == amount;
        }
        return false;
    }

    private static bool WritesAny(List<Arm64Insn> insns, int start, int endExclusive,
        params int[] regs)
    {
        var defs = new List<int>(2);
        var reads = new List<int>(4);
        for (var i = start; i < endExclusive; i++)
        {
            var ins = insns[i].Ins;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR) return true;
            defs.Clear();
            reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (defs.Any(regs.Contains)) return true;
        }
        return false;
    }
}
