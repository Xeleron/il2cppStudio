using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

internal sealed class NativeRegisterZeroProof(BlockGraph graph)
{
    private const int MaxInstructions = 4096;
    private List<int>?[]? _predecessors;
    private bool _indexed;

    internal bool IsZeroBefore(int index, Register register)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || !CalleeSaveElision.Registers.Contains(register)
            || index <= 0 || index >= graph.Instructions.Count || graph.Instructions.Count > MaxInstructions)
            return false;
        if (!_indexed)
        {
            _predecessors = IndexNativeEdges();
            _indexed = true;
        }
        if (_predecessors?[index] is not { Count: > 0 } initial) return false;

        var factory = new InstructionInfoFactory();
        var pending = new Stack<int>(initial);
        var visited = new HashSet<int>();
        var sawZero = false;
        while (pending.TryPop(out var predecessor))
        {
            if (!visited.Add(predecessor)) continue;
            var ins = graph.Instructions[predecessor];
            var info = factory.GetInfo(ins);
            if (WritesRegister(info, register))
            {
                if (!ZerosRegister(ins, register)) return false;
                sawZero = true;
                continue;
            }
            if (predecessor == 0 || _predecessors[predecessor] is not { Count: > 0 } incoming) return false;
            foreach (var owner in incoming) pending.Push(owner);
        }
        return sawZero;
    }

    private List<int>?[]? IndexNativeEdges()
    {
        var instructions = graph.Instructions;
        var predecessors = new List<int>?[instructions.Count];
        for (var index = 0; index < instructions.Count; index++)
        {
            var ins = instructions[index];
            if (ins.IsInvalid || (index + 1 < instructions.Count && ins.NextIP != instructions[index + 1].IP)) return null;
            switch (ins.FlowControl)
            {
                case FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch:
                    if (ins.Op0Kind != OpKind.NearBranch64) return null;
                    if (graph.TryIndexOf(ins.NearBranchTarget, out var target))
                        (predecessors[target] ??= []).Add(index);
                    else if (ins.NearBranchTarget >= instructions[0].IP && ins.NearBranchTarget < instructions[^1].NextIP)
                        return null;
                    if (ins.FlowControl == FlowControl.UnconditionalBranch) continue;
                    break;
                case FlowControl.Return when ins.Code == Code.Retnq:
                case FlowControl.Interrupt when ins.Mnemonic == Mnemonic.Int3:
                    continue;
                case FlowControl.Call when ins.Op0Kind == OpKind.NearBranch64
                    && (ins.NearBranchTarget < instructions[0].IP || ins.NearBranchTarget >= instructions[^1].NextIP):
                case FlowControl.IndirectCall when ins.Op0Kind is OpKind.Register or OpKind.Memory:
                case FlowControl.Next:
                    break;
                default:
                    return null;
            }
            if (index + 1 < instructions.Count)
                (predecessors[index + 1] ??= []).Add(index);
        }
        return predecessors;
    }

    private static bool WritesRegister(in InstructionInfo info, Register register)
    {
        foreach (var used in info.GetUsedRegisters())
            if (BlockGraph.Normalize(used.Register) == register
                && used.Access is OpAccess.Write or OpAccess.CondWrite or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                return true;
        return false;
    }

    private static bool ZerosRegister(in Instruction ins, Register register) =>
        ins.Op0Kind == OpKind.Register && (ins.Op0Register.IsGPR32() || ins.Op0Register.IsGPR64())
        && BlockGraph.Normalize(ins.Op0Register) == register
        && (ins.Mnemonic is Mnemonic.Xor or Mnemonic.Sub && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register
            || ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind is OpKind.Immediate32 or OpKind.Immediate32to64 or OpKind.Immediate64
            && ins.GetImmediate(1) == 0);
}
