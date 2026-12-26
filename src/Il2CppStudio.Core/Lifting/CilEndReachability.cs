using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Whether control can reach the position after the last emitted CIL instruction.
/// The lifter emits blocks in layout order, so a trailing block that no branch,
/// fallthrough or exception handler can enter (an unreachable epilogue copy, a
/// cold block placed last) leaves the body ending in a bare label. Claiming
/// "control reaches the end" there would be false residue: the end position is
/// provably unreachable, so the safety-net return needs no marker. Anything the
/// analysis cannot model exactly (unresolved branch target, endfinally /
/// endfilter transfer, jmp) answers reachable, keeping the honest marker.
/// </summary>
internal static class CilEndReachability
{
    public static bool IsEndReachable(CilMethodBody body)
    {
        var instructions = body.Instructions;
        if (instructions.Count == 0) return true;
        // Reference identity: distinct instructions with equal opcode/operand
        // (the many bare block-label nops) are different positions.
        var index = new Dictionary<CilInstruction, int>(
            instructions.Count, ReferenceEqualityComparer.Instance);
        for (var i = 0; i < instructions.Count; i++) index[instructions[i]] = i;

        var reachable = new bool[instructions.Count];
        var work = new Stack<int>();
        void Mark(int i)
        {
            if ((uint)i < (uint)instructions.Count && !reachable[i])
            {
                reachable[i] = true;
                work.Push(i);
            }
        }
        Mark(0);

        // Exception handlers are entered from any reachable instruction in the
        // try range; filters likewise. Handler entry is re-checked until the
        // reachable set stabilises because a handler can make another try
        // range reachable.
        var handlers = body.ExceptionHandlers;
        bool MarkHandlers()
        {
            var added = false;
            foreach (var handler in handlers)
            {
                if ((handler.TryStart as CilInstructionLabel)?.Instruction is not { } tryStart
                    || !index.TryGetValue(tryStart, out var tryFirst)) continue;
                var tryLast = (handler.TryEnd as CilInstructionLabel)?.Instruction is { } tryEnd
                    && index.TryGetValue(tryEnd, out var endIndex)
                    ? endIndex - 1
                    : instructions.Count - 1;
                var tryReachable = false;
                for (var i = tryFirst; i <= tryLast && i < instructions.Count; i++)
                    if (reachable[i]) { tryReachable = true; break; }
                if (!tryReachable) continue;
                foreach (var entry in new[] { handler.HandlerStart, handler.FilterStart })
                {
                    if ((entry as CilInstructionLabel)?.Instruction is { } target
                        && index.TryGetValue(target, out var targetIndex)
                        && !reachable[targetIndex])
                    {
                        Mark(targetIndex);
                        added = true;
                    }
                }
            }
            return added;
        }

        while (true)
        {
            while (work.Count > 0)
            {
                var i = work.Pop();
                var instruction = instructions[i];
                switch (instruction.OpCode.Code)
                {
                    case CilCode.Ret or CilCode.Throw or CilCode.Rethrow:
                        break;
                    case CilCode.Endfinally or CilCode.Endfilter or CilCode.Jmp:
                        // Transfer target is not modelled here; decline.
                        return true;
                    case CilCode.Br or CilCode.Br_S or CilCode.Leave or CilCode.Leave_S:
                        if (!MarkTarget(instruction)) return true;
                        break;
                    case CilCode.Switch:
                        if (instruction.Operand is not IList<ICilLabel> labels) return true;
                        foreach (var label in labels)
                            if (!MarkLabel(label)) return true;
                        Mark(i + 1);
                        break;
                    default:
                        if (instruction.OpCode.FlowControl == CilFlowControl.ConditionalBranch)
                        {
                            if (!MarkTarget(instruction)) return true;
                        }
                        Mark(i + 1);
                        break;
                }
            }
            if (!MarkHandlers()) break;
        }
        return reachable[^1] && FallsThrough(instructions[^1]);

        bool MarkTarget(CilInstruction instruction) =>
            instruction.Operand is ICilLabel label && MarkLabel(label);

        bool MarkLabel(ICilLabel label)
        {
            if ((label as CilInstructionLabel)?.Instruction is not { } target
                || !index.TryGetValue(target, out var targetIndex))
                return false;
            Mark(targetIndex);
            return true;
        }
    }

    private static bool FallsThrough(CilInstruction instruction) =>
        instruction.OpCode.Code is not (CilCode.Ret or CilCode.Throw or CilCode.Rethrow
            or CilCode.Br or CilCode.Br_S or CilCode.Leave or CilCode.Leave_S);
}
