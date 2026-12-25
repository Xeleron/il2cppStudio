using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Recovered inlined class-hierarchy <c>isinst</c> branch replacing a raw depth/hierarchy check.</summary>
public sealed record TypeTestBranch(Register Object, int CaptureIndex, MetadataUsage Target, bool BranchOnSuccess);

/// <summary>Recovered inlined class-hierarchy <c>isinst</c> cmov diamond producing a typed reference directly.</summary>
public sealed record TypeTestResult(Register Destination, Register Object, int CaptureIndex, MetadataUsage Target);

/// <summary>
/// Recovers Win64 inlined class-hierarchy <c>isinst</c> sequences (target depth byte at <c>+0x130</c>,
/// type hierarchy array at <c>+0xC8</c>, indexed by <c>depth - 1</c>) before runtime-check elision can
/// fold the hierarchy branches to a constant or null.
/// </summary>
internal static class InlinedTypeTestRecovery
{
    internal const ulong DefaultTypeHierarchyDepthOffset = 0x130;
    internal const ulong DefaultTypeHierarchyOffset = 0xC8;
    private const int MaxBackwardSteps = 16;

    internal static int Recover(BlockGraph graph, Func<ulong, MetadataUsage?> tryGetUsage,
        ulong typeHierarchyOffset = DefaultTypeHierarchyOffset,
        ulong typeHierarchyDepthOffset = DefaultTypeHierarchyDepthOffset)
    {
        if (ArgumentLocations.Abi is not (NativeAbi.Win64 or NativeAbi.SysV)) return 0;
        var instructions = graph.Instructions;
        if (instructions.Count < 7) return 0;

        var indexOfVa = new Dictionary<ulong, int>(instructions.Count);
        for (var i = 0; i < instructions.Count; i++) indexOfVa[instructions[i].IP] = i;

        var incomingBranches = BuildIncomingBranches(instructions, graph.Elided, indexOfVa);
        var factory = new InstructionInfoFactory();
        NativeRegisterZeroProof? zeroProof = null;
        var recovered = 0;

        for (var i0 = 0; i0 + 6 < instructions.Count; i0++)
        {
            if (graph.Elided.Contains(i0)) continue;
            if (!TryMatchCore(instructions, graph.Elided, incomingBranches, i0,
                    typeHierarchyOffset, typeHierarchyDepthOffset,
                    out var targetReg, out var klassReg, out var depthReg, out var idxReg, out var hierReg, out var failTarget))
            {
                // Ceiling detail: a depth-byte compare is a type-test candidate
                // even when the surrounding core shape differs.
                if (instructions[i0] is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt8,
                        MemoryDisplacement64: var depthDisp } && depthDisp == typeHierarchyDepthOffset)
                {
                    ShapeCounters.Hit("type-test-decline:core-shape");
                    if (ShapeCounters.Enabled)
                        ShapeCounters.Hit(CoreShapeDetail(instructions, i0, typeHierarchyOffset, typeHierarchyDepthOffset));
                }
                continue;
            }
            ShapeCounters.Hit("type-test-core-matched");

            var i2 = i0 + 2;
            var i5 = i0 + 5;
            if (!TryResolveSources(instructions, graph.Elided, incomingBranches, factory, tryGetUsage, i0,
                    targetReg, klassReg, out var klassLoadIdx, out var objReg, out var usage))
            {
                ShapeCounters.Hit("type-test-decline:sources");
                continue;
            }

            // Reject if objReg is overwritten between klass load and the hierarchy core.
            if (WritesBetween(instructions, graph.Elided, factory, klassLoadIdx + 1, i0, objReg))
            {
                ShapeCounters.Hit("type-test-decline:obj-overwritten");
                continue;
            }

            var i6 = i0 + 6;
            if (graph.Elided.Contains(i6) || HasIncomingBranch(incomingBranches, i6))
            {
                ShapeCounters.Hit("type-test-decline:next-elided-or-target");
                continue;
            }
            var next6 = instructions[i6];

            // Shape A: direct-fail `jne failTarget` matching `jb failTarget`.
            if (next6.Mnemonic == Mnemonic.Jne && next6.NearBranchTarget == failTarget)
            {
                if (!indexOfVa.ContainsKey(failTarget)) continue;

                var captureIdx = WritesBetween(instructions, graph.Elided, factory, i0, i6, objReg) ? klassLoadIdx : -1;
                if (captureIdx >= 0) graph.TypeTestCaptures[captureIdx] = objReg;
                graph.Elided.Add(i2);
                ElideCoreIfScratchDead(graph, instructions, indexOfVa, factory, i0,
                    [depthReg, idxReg, hierReg], [i6 + 1, indexOfVa[failTarget]]);
                graph.TypeTestBranches[i6] = new TypeTestBranch(objReg, captureIdx, usage, BranchOnSuccess: false);
                recovered++;
                i0 = i6;
                continue;
            }

            // Shape B: success-branch (`[mov flag, 1]; je successTarget`) with fallthrough == failTarget.
            var hasFlagSet = false;
            var flagReg = Register.None;
            var jeIdx = i6;
            if (next6 is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8 or OpKind.Immediate32 or OpKind.Immediate64 }
                && (next6.Op0Register.IsGPR32() || next6.Op0Register.IsGPR64())
                && next6.GetImmediate(1) == 1
                && next6.Op0Register.GetFullRegister() != targetReg
                && i6 + 1 < instructions.Count
                && !graph.Elided.Contains(i6 + 1)
                && !HasIncomingBranch(incomingBranches, i6 + 1))
            {
                hasFlagSet = true;
                flagReg = next6.Op0Register.GetFullRegister();
                jeIdx = i6 + 1;
            }

            var jeIns = instructions[jeIdx];
            if (jeIns.Mnemonic != Mnemonic.Je)
            {
                ShapeCounters.Hit($"type-test-decline:next-shape:{jeIns.Mnemonic}:flag{(hasFlagSet ? "yes" : "no")}");
                continue;
            }
            var failIdx = jeIdx + 1;
            if (failIdx >= instructions.Count || instructions[failIdx].IP != failTarget)
            {
                ShapeCounters.Hit("type-test-decline:fail-not-fallthrough");
                continue;
            }
            var successTarget = jeIns.NearBranchTarget;

            // Try Shape B2: cmov diamond fold when explicit `mov flag, 1` is present.
            if (hasFlagSet && TryMatchCmovDiamond(instructions, graph.Elided, incomingBranches, indexOfVa, factory,
                    i0, i2, jeIdx, failIdx, successTarget, flagReg, objReg,
                    depthReg, idxReg, hierReg, targetReg, klassReg,
                    () => zeroProof ??= new NativeRegisterZeroProof(graph),
                    out var cmovIdx, out var dstReg))
            {
                var captureIdx = WritesBetween(instructions, graph.Elided, factory, i0, cmovIdx, objReg) ? klassLoadIdx : -1;
                if (captureIdx >= 0) graph.TypeTestCaptures[captureIdx] = objReg;
                for (var k = i0; k < cmovIdx; k++) graph.Elided.Add(k);
                graph.TypeTestResults[cmovIdx] = new TypeTestResult(dstReg, objReg, captureIdx, usage);
                recovered++;
                i0 = cmovIdx;
                continue;
            }

            // Fallback Shape B1: keep branch semantics exact by intercepting `je successTarget` and eliding `jb`.
            if (!indexOfVa.ContainsKey(failTarget)) continue;

            var branchCaptureIdx = WritesBetween(instructions, graph.Elided, factory, i0, jeIdx, objReg) ? klassLoadIdx : -1;
            if (branchCaptureIdx >= 0) graph.TypeTestCaptures[branchCaptureIdx] = objReg;
            graph.Elided.Add(i2);
            if (indexOfVa.TryGetValue(successTarget, out var successIdx))
                ElideCoreIfScratchDead(graph, instructions, indexOfVa, factory, i0,
                    [depthReg, idxReg, hierReg], [failIdx, successIdx],
                    overwrittenAfterCore: hasFlagSet ? flagReg : Register.None);
            graph.TypeTestBranches[jeIdx] = new TypeTestBranch(objReg, branchCaptureIdx, usage, BranchOnSuccess: true);
            recovered++;
            i0 = jeIdx;
        }

        return recovered;
    }

    /// <summary>
    /// Generic shape of a depth-compare candidate whose core did not match:
    /// which neighbouring core elements are present, so a variant matcher
    /// targets a measured form. Mnemonics and presence flags only.
    /// </summary>
    private static string CoreShapeDetail(IReadOnlyList<Instruction> instructions, int cmpIdx,
        ulong typeHierarchyOffset, ulong typeHierarchyDepthOffset)
    {
        var prev = cmpIdx > 0 ? instructions[cmpIdx - 1] : default;
        var prevDepthLoad = prev is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Memory,
            MemorySize: MemorySize.UInt8, MemoryDisplacement64: var prevDisp }
            && prevDisp == typeHierarchyDepthOffset;
        var next = cmpIdx + 1 < instructions.Count ? instructions[cmpIdx + 1].Mnemonic.ToString() : "end";
        var hierLoad = false;
        var hierCmp = false;
        var idxExt = false;
        for (var k = cmpIdx + 1; k < Math.Min(instructions.Count, cmpIdx + 9); k++)
        {
            var x = instructions[k];
            if (x is { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory, MemoryDisplacement64: var hierDisp }
                && hierDisp == typeHierarchyOffset)
                hierLoad = true;
            if (x is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemoryIndexScale: 8 }
                && unchecked((long)x.MemoryDisplacement64) == -8)
                hierCmp = true;
            if (x is { Mnemonic: Mnemonic.Movzx, Op1Kind: OpKind.Register })
                idxExt = true;
        }
        var cmpReg = instructions[cmpIdx].Op1Kind == OpKind.Register
            ? instructions[cmpIdx].Op1Register.IsGPR8() ? "reg8" : "regwide"
            : instructions[cmpIdx].Op1Kind.ToString();
        var seq = string.Join(",", Enumerable.Range(cmpIdx + 1, 7)
            .Select(k => k < instructions.Count ? instructions[k].Mnemonic.ToString() : "end"));
        var depthRegMatch = prevDepthLoad && instructions[cmpIdx].Op1Kind == OpKind.Register
            && prev.Op0Register.GetFullRegister() == instructions[cmpIdx].Op1Register.GetFullRegister();
        return $"type-test-core-shape:prev{(prevDepthLoad ? "depth-load" : prev.Mnemonic.ToString())}"
            + $":next{next}:cmpop{cmpReg}:hierload{(hierLoad ? "yes" : "no")}"
            + $":hiercmp{(hierCmp ? "yes" : "no")}:idxext{(idxExt ? "yes" : "no")}"
            + $":depthreg{(depthRegMatch ? "match" : "other")}:seq{seq}";
    }

    private static bool TryMatchCore(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming, int i0,
        ulong typeHierarchyOffset, ulong typeHierarchyDepthOffset,
        out Register targetReg, out Register klassReg, out Register depthReg, out Register idxReg, out Register hierReg,
        out ulong failTarget)
    {
        targetReg = klassReg = depthReg = idxReg = hierReg = Register.None;
        failTarget = 0;

        for (var k = i0 + 1; k <= i0 + 5; k++)
            if (elided.Contains(k) || HasIncomingBranch(incoming, k))
                return false;

        var dLoad = instructions[i0];
        if (dLoad is not { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            || dLoad.MemorySize != MemorySize.UInt8
            || dLoad.MemoryIndex != Register.None
            || dLoad.MemoryDisplacement64 != typeHierarchyDepthOffset
            || !IsNonFrameGpr64(dLoad.MemoryBase))
            return false;
        targetReg = dLoad.MemoryBase;
        depthReg = dLoad.Op0Register.GetFullRegister();
        if (targetReg == depthReg) return false;

        var dCmp = instructions[i0 + 1];
        if (dCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
            || dCmp.MemorySize != MemorySize.UInt8
            || dCmp.MemoryIndex != Register.None
            || dCmp.MemoryDisplacement64 != typeHierarchyDepthOffset
            || !IsNonFrameGpr64(dCmp.MemoryBase)
            || !dCmp.Op1Register.IsGPR8()
            || dCmp.Op1Register.GetFullRegister() != depthReg
            || dCmp.MemoryBase == targetReg)
            return false;
        klassReg = dCmp.MemoryBase;
        var depth8 = dCmp.Op1Register;

        var jb = instructions[i0 + 2];
        if (jb.Mnemonic != Mnemonic.Jb) return false;
        failTarget = jb.NearBranchTarget;

        // The index widening and hierarchy load are independent; the
        // compiler emits them in either order. In the swapped order the
        // hierarchy load must not clobber the depth register the widening
        // still has to read.
        var first = instructions[i0 + 3];
        var second = instructions[i0 + 4];
        var swapped = first.Mnemonic == Mnemonic.Mov && second.Mnemonic == Mnemonic.Movzx;
        var idxExt = swapped ? second : first;
        var hLoad = swapped ? first : second;
        if (idxExt is not { Mnemonic: Mnemonic.Movzx, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || idxExt.Op1Register != depth8
            || !(idxExt.Op0Register.IsGPR32() || idxExt.Op0Register.IsGPR64()))
            return false;
        idxReg = idxExt.Op0Register.GetFullRegister();

        if (hLoad is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
            || !hLoad.Op0Register.IsGPR64()
            || hLoad.MemorySize != MemorySize.UInt64
            || hLoad.MemoryBase != klassReg
            || hLoad.MemoryIndex != Register.None
            || hLoad.MemoryDisplacement64 != typeHierarchyOffset)
            return false;
        hierReg = hLoad.Op0Register.GetFullRegister();
        if (hierReg == targetReg || hierReg == idxReg) return false;
        if (swapped && hierReg == depthReg) return false;

        var hCmp = instructions[i0 + 5];
        if (hCmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register }
            || hCmp.MemorySize != MemorySize.UInt64
            || hCmp.MemoryBase != hierReg
            || hCmp.MemoryIndex != idxReg
            || hCmp.MemoryIndexScale != 8
            || unchecked((long)hCmp.MemoryDisplacement64) != -8
            || hCmp.Op1Register != targetReg)
            return false;

        if (swapped) ShapeCounters.Hit("type-test-core-swapped");
        return true;
    }

    private static bool TryResolveSources(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        InstructionInfoFactory factory, Func<ulong, MetadataUsage?> tryGetUsage, int i0,
        Register targetReg, Register klassReg,
        out int klassLoadIdx, out Register objReg, out MetadataUsage usage)
    {
        klassLoadIdx = -1;
        objReg = Register.None;
        usage = default;
        var foundTarget = false;
        var foundKlass = false;

        var pos = i0 - 1;
        for (var steps = 0; steps < MaxBackwardSteps && pos >= 0; steps++)
        {
            if (!elided.Contains(pos))
            {
                var ins = instructions[pos];
                var info = factory.GetInfo(ins);

                if (!foundTarget && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && ins.Op0Register.GetFullRegister() == targetReg
                    && ins.IsIPRelativeMemoryOperand
                    && tryGetUsage(ins.IPRelativeMemoryAddress) is { Kind: MetadataUsageKind.TypeInfo } u)
                {
                    usage = u;
                    foundTarget = true;
                }
                else if (!foundTarget && WritesRegister(info, targetReg))
                    return false;

                if (!foundKlass && ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory }
                    && ins.Op0Register.GetFullRegister() == klassReg
                    && ins.MemorySize == MemorySize.UInt64
                    && ins.MemoryIndex == Register.None
                    && ins.MemoryDisplacement64 == 0
                    && IsNonFrameGpr64(ins.MemoryBase))
                {
                    klassLoadIdx = pos;
                    objReg = ins.MemoryBase;
                    foundKlass = true;
                }
                else if (!foundKlass && WritesRegister(info, klassReg))
                    return false;

                if (foundTarget && foundKlass) return true;

                if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return)
                    return false;
            }

            if (incoming.TryGetValue(pos, out var preds) && preds.Count > 0)
            {
                // Follow a single incoming branch edge across a hoisted null-check (e.g. `jne` around null fallback).
                if (preds.Count == 1 && (pos == 0 || instructions[pos - 1].FlowControl is FlowControl.UnconditionalBranch or FlowControl.Return or FlowControl.Interrupt))
                {
                    pos = preds[0] - 1;
                    continue;
                }
                return false;
            }

            if (pos == 0) break;
            var prev = instructions[pos - 1];
            if (prev.FlowControl is FlowControl.UnconditionalBranch or FlowControl.Return or FlowControl.Interrupt)
                return false;
            pos--;
        }

        return false;
    }

    private static bool TryMatchCmovDiamond(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<int, List<int>> incoming,
        Dictionary<ulong, int> indexOfVa, InstructionInfoFactory factory,
        int i0, int i2, int jeIdx, int failIdx, ulong successTarget,
        Register flagReg, Register objReg,
        Register depthReg, Register idxReg, Register hierReg, Register targetReg, Register klassReg,
        Func<NativeRegisterZeroProof> getZeroProof,
        out int cmovIdx, out Register dstReg)
    {
        cmovIdx = -1;
        dstReg = Register.None;

        if (!indexOfVa.TryGetValue(successTarget, out var succIdx) || succIdx != failIdx + 1)
            return false;
        if (succIdx + 2 >= instructions.Count) return false;
        if (elided.Contains(failIdx) || elided.Contains(succIdx) || elided.Contains(succIdx + 1) || elided.Contains(succIdx + 2))
            return false;

        // Fail and success blocks must have no predecessors from outside this diamond.
        if (!OnlyPredecessorsIn(incoming, failIdx, i2)) return false;
        if (!OnlyPredecessorsIn(incoming, succIdx, jeIdx)) return false;
        if (HasIncomingBranch(incoming, succIdx + 1) || HasIncomingBranch(incoming, succIdx + 2)) return false;

        // fail: mov flag, zeroReg  OR  xor flag, flag
        var failIns = instructions[failIdx];
        var zeroReg = Register.None;
        if (IsXorSelf(failIns, flagReg))
        {
            // ok, no external zeroReg needed
        }
        else if (failIns is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && failIns.Op0Register.GetFullRegister() == flagReg
            && (failIns.Op1Register.IsGPR32() || failIns.Op1Register.IsGPR64()))
        {
            zeroReg = failIns.Op1Register.GetFullRegister();
            if (!getZeroProof().IsZeroBefore(failIdx, zeroReg))
                return false;
        }
        else return false;

        // succ+0: test flag, flag
        var testIns = instructions[succIdx];
        if (testIns is not { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || testIns.Op0Register != testIns.Op1Register
            || testIns.Op0Register.GetFullRegister() != flagReg)
            return false;

        // succ+1: mov dst, zeroReg  OR  xor dst, dst
        var movDst = instructions[succIdx + 1];
        if (movDst is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && movDst.Op0Register.IsGPR64()
            && (movDst.Op1Register.IsGPR32() || movDst.Op1Register.IsGPR64()))
        {
            dstReg = movDst.Op0Register.GetFullRegister();
            var dstZeroReg = movDst.Op1Register.GetFullRegister();
            if (zeroReg != Register.None && dstZeroReg != zeroReg) return false;
            if (zeroReg == Register.None && !getZeroProof().IsZeroBefore(succIdx + 1, dstZeroReg)) return false;
        }
        else if (movDst is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && movDst.Op0Register == movDst.Op1Register
            && (movDst.Op0Register.IsGPR32() || movDst.Op0Register.IsGPR64()))
        {
            dstReg = movDst.Op0Register.GetFullRegister();
        }
        else return false;

        // succ+2: cmovne dst, objReg
        var cmov = instructions[succIdx + 2];
        if (cmov is not { Mnemonic: Mnemonic.Cmovne, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || cmov.Op0Register.GetFullRegister() != dstReg
            || cmov.Op1Register.GetFullRegister() != objReg
            || dstReg == objReg)
            return false;

        cmovIdx = succIdx + 2;

        // Require all scratch/flag regs written in the diamond (other than dst) to be overwritten before read.
        var scratch = new HashSet<Register> { flagReg, depthReg, idxReg, hierReg, targetReg, klassReg };
        scratch.Remove(dstReg);
        foreach (var reg in scratch)
            if (!IsDeadAfter(instructions, elided, indexOfVa, factory, cmovIdx + 1, reg))
                return false;

        return true;
    }

    /// <summary>
    /// Elides the whole hierarchy core (depth load/compare, index widening,
    /// hierarchy load/compare) when every register it writes is dead at both
    /// branch successors. Without this the recovered branch still spills the
    /// depth/hierarchy scratch values as native residue at the block exit.
    /// A scratch register read, conditionally written, or returned on any
    /// successor path keeps the core visible. Kill-switch
    /// <c>IL2CPPSTUDIO_NO_TYPETEST_CORE_ELIDE=1</c> ablates the elision.
    /// </summary>
    private static void ElideCoreIfScratchDead(
        BlockGraph graph, IReadOnlyList<Instruction> instructions, Dictionary<ulong, int> indexOfVa,
        InstructionInfoFactory factory, int i0, Register[] scratch, int[] successorStarts,
        Register overwrittenAfterCore = Register.None)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_TYPETEST_CORE_ELIDE") == "1") return;
        foreach (var reg in scratch.Distinct())
        {
            if (reg == overwrittenAfterCore) continue;
            foreach (var start in successorStarts)
                if (!IsDeadAfter(instructions, graph.Elided, indexOfVa, factory, start, reg,
                        callKillsVolatile: true, maxSteps: 256))
                {
                    ShapeCounters.Hit("type-test-core-elide-decline:scratch-live");
                    return;
                }
        }
        for (var k = i0; k <= i0 + 5; k++) graph.Elided.Add(k);
        ShapeCounters.Hit("type-test-core-elided");
    }

    private static bool IsDeadAfter(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<ulong, int> indexOfVa,
        InstructionInfoFactory factory, int startIdx, Register reg,
        bool callKillsVolatile = false, int maxSteps = 64)
    {
        var visited = new HashSet<int>();
        var work = new Stack<int>();
        work.Push(startIdx);
        var steps = 0;
        while (work.TryPop(out var idx))
        {
            if (idx < 0 || idx >= instructions.Count || !visited.Add(idx)) continue;
            if (++steps > maxSteps) return false;
            if (elided.Contains(idx))
            {
                work.Push(idx + 1);
                continue;
            }
            var ins = instructions[idx];
            var info = factory.GetInfo(ins);
            if (ReadsRegister(info, reg)) return false;
            // A conditional write may leave the scratch value in place, so a
            // later read could still observe it: decline rather than guess.
            if (info.GetUsedRegisters().Any(u => u.Register.GetFullRegister() == reg
                    && u.Access is OpAccess.CondWrite or OpAccess.ReadCondWrite))
                return false;
            if (WritesRegister(info, reg)) continue;
            if (ins.FlowControl == FlowControl.Return)
                return reg != Register.RAX;
            if (ins.FlowControl == FlowControl.Interrupt) continue;
            if (ins.FlowControl == FlowControl.Call || ins.FlowControl == FlowControl.IndirectCall)
            {
                // A volatile scratch register is clobbered by the call, so no
                // later read can observe the core's value on this path. A
                // nonvolatile register survives and must be scanned past.
                if (callKillsVolatile && IsVolatileScratch(reg)) continue;
                if (callKillsVolatile)
                {
                    work.Push(idx + 1);
                    continue;
                }
                return false;
            }
            if (ins.FlowControl == FlowControl.UnconditionalBranch)
            {
                if (indexOfVa.TryGetValue(ins.NearBranchTarget, out var t)) work.Push(t);
                else return false;
                continue;
            }
            if (ins.FlowControl == FlowControl.ConditionalBranch)
            {
                if (indexOfVa.TryGetValue(ins.NearBranchTarget, out var t)) work.Push(t);
                else return false;
                work.Push(idx + 1);
                continue;
            }
            if (ins.FlowControl == FlowControl.IndirectBranch) return false;
            work.Push(idx + 1);
        }
        return true;
    }

    private static bool IsVolatileScratch(Register reg) =>
        reg is Register.RAX or Register.RCX or Register.RDX
            or >= Register.R8 and <= Register.R11;

    private static bool IsXorSelf(Instruction ins, Register fullReg) =>
        ins is { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
        && ins.Op0Register == ins.Op1Register
        && ins.Op0Register.GetFullRegister() == fullReg;

    private static bool IsNonFrameGpr64(Register reg) =>
        reg.IsGPR64() && reg != Register.RSP && reg != Register.RBP;

    private static bool WritesBetween(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, InstructionInfoFactory factory,
        int start, int endExclusive, Register fullReg)
    {
        for (var k = start; k < endExclusive; k++)
        {
            if (elided.Contains(k)) continue;
            if (WritesRegister(factory.GetInfo(instructions[k]), fullReg)) return true;
        }
        return false;
    }

    private static bool ReadsRegister(InstructionInfo info, Register fullReg)
    {
        foreach (var r in info.GetUsedRegisters())
            if (r.Access != OpAccess.Write && r.Access != OpAccess.CondWrite && r.Access != OpAccess.NoMemAccess
                && r.Register.GetFullRegister() == fullReg)
                return true;
        return false;
    }

    private static bool WritesRegister(InstructionInfo info, Register fullReg)
    {
        foreach (var r in info.GetUsedRegisters())
            if (r.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite
                && r.Register.GetFullRegister() == fullReg)
                return true;
        return false;
    }

    private static Dictionary<int, List<int>> BuildIncomingBranches(
        IReadOnlyList<Instruction> instructions, HashSet<int> elided, Dictionary<ulong, int> indexOfVa)
    {
        var map = new Dictionary<int, List<int>>();
        for (var i = 0; i < instructions.Count; i++)
        {
            if (elided.Contains(i)) continue;
            var ins = instructions[i];
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                && indexOfVa.TryGetValue(ins.NearBranchTarget, out var targetIdx))
            {
                if (!map.TryGetValue(targetIdx, out var list)) map[targetIdx] = list = [];
                list.Add(i);
            }
        }
        return map;
    }

    private static bool HasIncomingBranch(Dictionary<int, List<int>> incoming, int idx) =>
        incoming.TryGetValue(idx, out var list) && list.Count > 0;

    private static bool OnlyPredecessorsIn(Dictionary<int, List<int>> incoming, int idx, int allowedSource) =>
        !incoming.TryGetValue(idx, out var list) || list.All(p => p == allowedSource);
}
