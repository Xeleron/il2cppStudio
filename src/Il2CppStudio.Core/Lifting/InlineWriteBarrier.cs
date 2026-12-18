using Iced.Intel;
using Il2CppStudio.Core.Binary;

namespace Il2CppStudio.Core.Lifting;

internal static class InlineWriteBarrier
{
    private const RflagsBits ArithmeticFlags = RflagsBits.OF | RflagsBits.SF | RflagsBits.ZF
        | RflagsBits.AF | RflagsBits.CF | RflagsBits.PF;

    public static int Elide(BlockGraph graph, VirtualReader reader)
    {
        var instructions = graph.Instructions;
        var count = 0;
        foreach (var guard in graph.Blocks)
        {
            var branchIndex = graph.LastLive(guard);
            if (branchIndex < guard.Start + 2 || branchIndex + 12 >= instructions.Count
                || instructions[branchIndex].Mnemonic != Mnemonic.Je || guard.Successors.Count != 2)
                continue;

            var cmp = instructions[branchIndex - 1];
            var store = instructions[branchIndex - 2];
            var setupIndex = branchIndex + 1;
            var setup = graph.BlockAt(instructions[setupIndex].IP);
            var join = graph.BlockAt(instructions[branchIndex].NearBranchTarget);
            if (cmp is not { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt32,
                    IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None, Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 }
                || cmp.GetImmediate(1) != 0 || !reader.IsWritableData(cmp.IPRelativeMemoryAddress)
                || store is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register, MemorySize: MemorySize.UInt64 }
                || setup is null || join is null || !OnlyPredecessors(setup, guard))
                continue;

            var address = instructions[setupIndex];
            var bit = address.Op0Register;
            var wordCopy = instructions[setupIndex + 3];
            var word = wordCopy.Op0Register.GetFullRegister();
            if (address is not { Mnemonic: Mnemonic.Lea, Op1Kind: OpKind.Memory } || !VolatileScratch(bit)
                || address.IsIPRelativeMemoryOperand || !SameAddress(address, store)
                || !Immediate(instructions[setupIndex + 1], Mnemonic.Shr, bit, 12)
                || !Immediate(instructions[setupIndex + 2], Mnemonic.And, Low32(bit), 0x1FFFFF)
                || !Registers(wordCopy, Mnemonic.Mov, Low32(word), Low32(bit))
                || !VolatileScratch(word) || word == bit
                || !Immediate(instructions[setupIndex + 4], Mnemonic.Shr, word, 6)
                || !Immediate(instructions[setupIndex + 5], Mnemonic.And, Low32(bit), 63))
                continue;

            var prefetch = instructions[setupIndex + 6];
            var retryIndex = setupIndex + 7;
            while (retryIndex < setup.End && instructions[retryIndex].Mnemonic == Mnemonic.Nop) retryIndex++;
            if (prefetch is not { Mnemonic: Mnemonic.Prefetchw, Op0Kind: OpKind.Memory, MemoryIndexScale: 8 }
                || prefetch.MemoryIndex != word || !NonvolatileBase(prefetch.MemoryBase)
                || !reader.IsWritableData(unchecked(reader.ImageBase + prefetch.MemoryDisplacement64))
                || retryIndex != setup.End || retryIndex + 5 >= instructions.Count)
                continue;

            var load = instructions[retryIndex];
            var copy = instructions[retryIndex + 1];
            var update = copy.Op0Register;
            var exchange = instructions[retryIndex + 3];
            var retryBranch = instructions[retryIndex + 4];
            var retry = graph.BlockAt(load.IP);
            if (retry is null || !OnlyPredecessors(retry, setup, retry) || retry.End != join.Start || retry.End != retryIndex + 5
                || load is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory }
                || !SameAddress(prefetch, load) || !Registers(copy, Mnemonic.Mov, update, Register.RAX)
                || !VolatileScratch(update) || update == bit || update == word
                || !Registers(instructions[retryIndex + 2], Mnemonic.Bts, update, bit)
                || exchange is not { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64, Op1Kind: OpKind.Register }
                || exchange.Op1Register != update || !SameAddress(prefetch, exchange)
                || retryBranch.Mnemonic != Mnemonic.Jne || retryBranch.NearBranchTarget != load.IP
                || join.LiveIn.Contains(bit) || join.LiveIn.Contains(word) || join.LiveIn.Contains(update) || join.LiveIn.Contains(Register.RAX)
                || !FlagsDieAtEntry(graph, join) || !HasImageBase(graph, guard, prefetch.MemoryBase, reader.ImageBase)
                || Enumerable.Range(branchIndex - 2, retry.End - branchIndex + 2).Any(graph.Elided.Contains))
                continue;

            for (var index = branchIndex - 1; index < retry.End; index++) graph.Elided.Add(index);
            count++;
        }
        return count;
    }

    private static bool OnlyPredecessors(NativeBlock block, params NativeBlock[] expected) =>
        block.Predecessors.Count == expected.Length && expected.All(block.Predecessors.Contains);

    private static bool VolatileScratch(Register register) => register is Register.RCX or Register.RDX or >= Register.R8 and <= Register.R11;

    private static bool NonvolatileBase(Register register) =>
        register is Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15;

    private static Register Low32(Register register) => register - Register.RAX + Register.EAX;

    private static bool Registers(Instruction ins, Mnemonic mnemonic, Register dst, Register src) =>
        ins.Mnemonic == mnemonic && ins.Op0Kind == OpKind.Register && ins.Op0Register == dst
        && ins.Op1Kind == OpKind.Register && ins.Op1Register == src;

    private static bool Immediate(Instruction ins, Mnemonic mnemonic, Register register, ulong value) =>
        ins.Mnemonic == mnemonic && ins.Op0Kind == OpKind.Register && ins.Op0Register == register
        && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate32
        && ins.GetImmediate(1) == value;

    private static bool SameAddress(Instruction left, Instruction right) =>
        left.SegmentPrefix == Register.None && right.SegmentPrefix == Register.None && left.MemoryBase == right.MemoryBase
        && left.MemoryIndex == right.MemoryIndex && left.MemoryIndexScale == right.MemoryIndexScale
        && left.MemoryDisplacement64 == right.MemoryDisplacement64;

    private static bool FlagsDieAtEntry(BlockGraph graph, NativeBlock join)
    {
        var remaining = ArithmeticFlags;
        for (var index = join.Start; index < join.End; index++)
        {
            if (graph.Elided.Contains(index)) continue;
            var ins = graph.Instructions[index];
            if ((remaining & ins.RflagsRead) != 0) return false;
            remaining &= ~ins.RflagsModified;
            if (remaining == 0 || ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return)
                return true;
            if (ins.FlowControl != FlowControl.Next) return false;
        }
        return false;
    }

    private static bool HasImageBase(BlockGraph graph, NativeBlock guard, Register register, ulong imageBase)
    {
        var pending = new Stack<NativeBlock>();
        var visited = new HashSet<NativeBlock>();
        var factory = new InstructionInfoFactory();
        var found = false;
        pending.Push(guard);
        while (pending.TryPop(out var block))
        {
            if (!visited.Add(block)) continue;
            if (visited.Count > 64) return false;
            var defined = false;
            for (var index = block.End - 1; index >= block.Start; index--)
            {
                var ins = graph.Instructions[index];
                foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
                {
                    if (use.Register.GetFullRegister() != register || use.Access is not
                        (OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)) continue;
                    if (ins is not { Mnemonic: Mnemonic.Lea, Op0Register: var dst, IsIPRelativeMemoryOperand: true }
                        || dst != register || ins.IPRelativeMemoryAddress != imageBase) return false;
                    found = defined = true;
                    break;
                }
                if (defined) break;
            }
            if (defined) continue;
            if (block.Start == 0 || block.Predecessors.Count == 0) return false;
            foreach (var pred in block.Predecessors) pending.Push(pred);
        }
        return found;
    }
}
