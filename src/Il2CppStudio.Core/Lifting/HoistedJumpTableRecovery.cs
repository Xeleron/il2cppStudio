using System.Buffers.Binary;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Core.Lifting;

internal static class HoistedJumpTableRecovery
{
    internal static X64JumpTable? Match(IReadOnlyList<Instruction> instructions,
        IReadOnlyDictionary<ulong, int> indexOfVa, IReadOnlySet<int> elided, VirtualReader reader, int jumpIndex,
        Func<Instruction, Register[]> callReads, Func<Instruction, RuntimeHelperKind> callKind, Register[] returnRegisters)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || reader.PointerSize != 8 || reader.ImageBase == 0
            || jumpIndex < 5 || instructions.Count > 4096)
            return null;

        var start = jumpIndex - 5;
        for (var index = start; index <= jumpIndex; index++)
            if (elided.Contains(index) || index > start && instructions[index - 1].NextIP != instructions[index].IP)
                return null;

        var extend = instructions[start];
        var compare = instructions[start + 1];
        var guard = instructions[start + 2];
        var load = instructions[start + 3];
        var add = instructions[start + 4];
        var jump = instructions[jumpIndex];
        var cursor = extend.Op0Register;
        var target = jump.Op0Register;
        var tableBase = load.MemoryBase;
        if (extend is not { Mnemonic: Mnemonic.Movsxd, Op0Kind: OpKind.Register } || !cursor.IsGPR64()
            || compare is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register,
                Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 }
            || !compare.Op0Register.IsGPR32() || BlockGraph.Normalize(compare.Op0Register) != cursor
            || guard.Mnemonic is not (Mnemonic.Ja or Mnemonic.Jae) || !indexOfVa.ContainsKey(guard.NearBranchTarget)
            || jump.Op0Kind != OpKind.Register || !target.IsGPR64()
            || load is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory, MemoryIndexScale: 4,
                HasSegmentPrefix: false }
            || !load.Op0Register.IsGPR32() || BlockGraph.Normalize(load.Op0Register) != target || load.MemoryIndex != cursor
            || tableBase is not (Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15)
            || cursor == target || cursor == tableBase || target == tableBase
            || add is not { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            || add.Op0Register != target || add.Op1Register != tableBase)
            return null;

        var count = unchecked((long)compare.GetImmediate(1)) + (guard.Mnemonic == Mnemonic.Ja ? 1 : 0);
        var rva = load.MemoryDisplacement64;
        if (count is < 2 or > 512 || rva > uint.MaxValue || reader.ImageBase > ulong.MaxValue - uint.MaxValue - 2048)
            return null;
        var tableVa = reader.ImageBase + rva;
        var targetTable = reader.Slice(tableVa, (int)count * 4);
        if (targetTable.Length != count * 4 || !reader.IsReadOnlyMappedRange(tableVa, targetTable.Length)) return null;
        var targets = new ulong[count];
        var explicitPredecessors = new Dictionary<int, List<int>>();
        for (var index = 0; index < targets.Length; index++)
        {
            var va = reader.ImageBase + BinaryPrimitives.ReadUInt32LittleEndian(targetTable[(index * 4)..]);
            if (!reader.IsExecutable(va) || !indexOfVa.TryGetValue(va, out var destination)) return null;
            targets[index] = va;
            AddPredecessor(destination, jumpIndex);
        }

        for (var index = 0; index < instructions.Count; index++)
        {
            var instruction = instructions[index];
            if (instruction.FlowControl is not (FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch or FlowControl.Call))
                continue;
            if (instruction.Op0Kind != OpKind.NearBranch64) return null;
            var va = instruction.NearBranchTarget;
            if (indexOfVa.TryGetValue(va, out var destination))
            {
                if (instruction.FlowControl == FlowControl.Call) return null;
                AddPredecessor(destination, index);
            }
            else if (va >= instructions[0].IP && va < instructions[^1].NextIP) return null;
        }

        for (var index = start + 1; index <= jumpIndex; index++)
            if (explicitPredecessors.ContainsKey(index)) return null;

        var work = new Stack<int>();
        var visited = new HashSet<int>();
        var info = new InstructionInfoFactory();
        var hasDefinition = false;
        work.Push(start);
        while (work.TryPop(out var index))
        {
            if (!visited.Add(index)) continue;
            if (index != start)
            {
                var instruction = instructions[index];
                if (instruction is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, HasSegmentPrefix: false }
                    && instruction.Op0Register == tableBase && instruction.IsIPRelativeMemoryOperand
                    && instruction.IPRelativeMemoryAddress == reader.ImageBase && !elided.Contains(index))
                {
                    hasDefinition = true;
                    continue;
                }
                foreach (var use in info.GetInfo(instruction).GetUsedRegisters())
                    if (BlockGraph.Normalize(use.Register) == tableBase
                        && use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        return null;
            }

            if (index == 0) return null;
            var previous = instructions[index - 1];
            var fallsThrough = previous.NextIP == instructions[index].IP
                && previous.FlowControl is FlowControl.Next or FlowControl.ConditionalBranch or FlowControl.Call or FlowControl.IndirectCall;
            if (fallsThrough) work.Push(index - 1);
            if (explicitPredecessors.TryGetValue(index, out var predecessors))
                foreach (var predecessor in predecessors) work.Push(predecessor);
            else if (!fallsThrough) return null;
        }

        return hasDefinition && TemporariesAreDead(instructions, indexOfVa, targets, target, add.RflagsModified,
            callReads, callKind, returnRegisters, info) ? new X64JumpTable(cursor, targets, guard.NearBranchTarget) : null;

        void AddPredecessor(int destination, int source)
        {
            if (!explicitPredecessors.TryGetValue(destination, out var predecessors))
                explicitPredecessors[destination] = predecessors = [];
            predecessors.Add(source);
        }
    }

    internal static bool TemporariesAreDead(IReadOnlyList<Instruction> instructions, IReadOnlyDictionary<ulong, int> indexOfVa,
        ulong[] targets, Register target, RflagsBits flags,
        Func<Instruction, Register[]> callReads, Func<Instruction, RuntimeHelperKind> callKind, Register[] returnRegisters,
        InstructionInfoFactory info)
    {
        var work = new Stack<(int Index, bool RegisterLive, RflagsBits Flags)>(targets.Select(va => (indexOfVa[va], true, flags)));
        var visited = new HashSet<(int, bool, RflagsBits)>();
        while (work.TryPop(out var state))
        {
            if (!visited.Add(state)) continue;
            if (visited.Count > 4096) return false;
            var (index, registerLive, remainingFlags) = state;
            var ins = instructions[index];
            if ((ins.RflagsRead & remainingFlags) != 0) return false;
            remainingFlags &= ~ins.RflagsModified;
            if (registerLive)
            {
                foreach (var use in info.GetInfo(ins).GetUsedRegisters())
                {
                    if (BlockGraph.Normalize(use.Register) != target) continue;
                    if (use.Access is OpAccess.Read or OpAccess.CondRead or OpAccess.ReadWrite or OpAccess.ReadCondWrite)
                        return false;
                    if (use.Access == OpAccess.Write && use.Register.GetSize() >= 4) registerLive = false;
                }
            }
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (registerLive && callReads(ins).Contains(target)) return false;
                var kind = callKind(ins);
                if (kind is RuntimeHelperKind.Raise or RuntimeHelperKind.ThrowHelper) continue;
                if (kind != RuntimeHelperKind.Win64StackProbe)
                {
                    remainingFlags = 0;
                    registerLive &= !CallEmitter.Volatile.Contains(target);
                }
            }
            if (!registerLive && remainingFlags == 0) continue;
            if (ins.FlowControl == FlowControl.Return)
            {
                if (registerLive && returnRegisters.Contains(target)) return false;
                continue;
            }
            if (ins.FlowControl == FlowControl.Interrupt) continue;
            if (ins.FlowControl is FlowControl.UnconditionalBranch or FlowControl.ConditionalBranch)
            {
                if (!indexOfVa.TryGetValue(ins.NearBranchTarget, out var destination)) return false;
                work.Push((destination, registerLive, remainingFlags));
                if (ins.FlowControl == FlowControl.UnconditionalBranch) continue;
            }
            if (ins.FlowControl is not (FlowControl.Next or FlowControl.ConditionalBranch or FlowControl.Call or FlowControl.IndirectCall)
                || index + 1 >= instructions.Count || instructions[index + 1].IP != ins.NextIP)
                return false;
            work.Push((index + 1, registerLive, remainingFlags));
        }
        return true;
    }
}
