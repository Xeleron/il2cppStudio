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

            var cmpIndex = FindGuardCmp(instructions, guard.Start, branchIndex);
            if (cmpIndex < 0) continue;
            var cmp = instructions[cmpIndex];
            if (!reader.IsWritableData(cmp.IPRelativeMemoryAddress)) continue;

            var setupIndex = branchIndex + 1;
            var setup = graph.BlockAt(instructions[setupIndex].IP);
            var join = graph.BlockAt(instructions[branchIndex].NearBranchTarget);
            if (setup is null || join is null || !OnlyPredecessors(setup, guard))
                continue;

            // Walk setup allowing at most one interleaved `lea tableBase, [rip+...]` anywhere
            // before `prefetchw`, collecting the 6-step card-table bit/word computation.
            var cursor = setupIndex;
            Register tableBaseInSetup = Register.None;
            ulong tableBaseAddr = 0;
            bool TryConsumeInterleavedTableBase()
            {
                if (tableBaseInSetup != Register.None || cursor >= setup.End) return false;
                if (instructions[cursor] is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, IsIPRelativeMemoryOperand: true } tbl
                    && NonvolatileOrScratchBase(tbl.Op0Register))
                {
                    tableBaseInSetup = tbl.Op0Register;
                    tableBaseAddr = tbl.IPRelativeMemoryAddress;
                    cursor++;
                    return true;
                }
                return false;
            }

            if (cursor >= setup.End) continue;
            var address = instructions[cursor++];
            if (address is not { Mnemonic: Mnemonic.Lea, Op1Kind: OpKind.Memory, IsIPRelativeMemoryOperand: false }
                || !VolatileScratch(address.Op0Register))
                continue;
            var bit = address.Op0Register;
            if (!HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address))
                continue;

            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.Shr, bit, 12)) continue;
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.And, Low32(bit), 0x1FFFFF)) continue;
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End) continue;
            var wordCopy = instructions[cursor++];
            var word = wordCopy.Op0Register.GetFullRegister();
            if (!Registers(wordCopy, Mnemonic.Mov, Low32(word), Low32(bit))
                || !WordScratch(word) || word == bit || word == tableBaseInSetup)
                continue;
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.Shr, word, 6)) continue;
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.And, Low32(bit), 63)) continue;
            TryConsumeInterleavedTableBase();

            Register ptrReg = Register.None;
            Instruction prefetch;
            ulong cardTableAddr;
            int retryIndex;
            if (cursor < setup.End && instructions[cursor].Mnemonic == Mnemonic.Prefetchw)
            {
                // Variant A: prefetchw [baseReg + word*8 (+ disp)] where baseReg resolves to a RIP-relative address
                // (either ImageBase or a card-table global loaded via interleaved `lea tableBase, [rip+...]`).
                prefetch = instructions[cursor];
                if (prefetch is not { Op0Kind: OpKind.Memory, MemoryIndexScale: 8 }
                    || prefetch.MemoryIndex != word || !NonvolatileOrScratchBase(prefetch.MemoryBase))
                    continue;
                ulong baseAddr;
                if (tableBaseInSetup != Register.None && prefetch.MemoryBase == tableBaseInSetup)
                    baseAddr = tableBaseAddr;
                else if (!TryResolveRipBase(graph, guard, branchIndex, prefetch.MemoryBase, out baseAddr) || baseAddr != reader.ImageBase)
                    continue;
                cardTableAddr = unchecked(baseAddr + prefetch.MemoryDisplacement64);
                retryIndex = cursor + 1;
            }
            else if (cursor + 1 < setup.End
                && instructions[cursor] is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory, MemoryIndexScale: 8, IsIPRelativeMemoryOperand: false } leaPtr
                && leaPtr.SegmentPrefix == Register.None
                && leaPtr.MemoryIndex == word
                && WordScratch(leaPtr.Op0Register)
                && leaPtr.Op0Register != bit
                && NonvolatileOrScratchBase(leaPtr.MemoryBase)
                && instructions[cursor + 1].Mnemonic == Mnemonic.Prefetchw)
            {
                // Variant B (MSVC): lea ptr, [tableBase + word*8 (+ disp1)]; prefetchw [ptr + disp2]
                ptrReg = leaPtr.Op0Register;
                prefetch = instructions[cursor + 1];
                if (prefetch is not { Op0Kind: OpKind.Memory, MemoryIndex: Register.None }
                    || prefetch.SegmentPrefix != Register.None
                    || prefetch.MemoryBase != ptrReg)
                    continue;
                ulong baseAddr;
                if (tableBaseInSetup != Register.None && leaPtr.MemoryBase == tableBaseInSetup)
                    baseAddr = tableBaseAddr;
                else if (!TryResolveRipBase(graph, guard, branchIndex, leaPtr.MemoryBase, out baseAddr))
                    continue;
                cardTableAddr = unchecked(baseAddr + leaPtr.MemoryDisplacement64 + prefetch.MemoryDisplacement64);
                retryIndex = cursor + 2;
            }
            else
            {
                continue;
            }

            if (tableBaseInSetup != Register.None && (tableBaseInSetup == bit || tableBaseInSetup == word))
                continue;

            if (!reader.IsWritableData(cardTableAddr)) continue;
            while (retryIndex < setup.End && instructions[retryIndex].Mnemonic == Mnemonic.Nop) retryIndex++;
            if (retryIndex != setup.End || retryIndex + 5 >= instructions.Count)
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
                || !VolatileScratch(update) || update == bit || update == word || update == ptrReg
                || !Registers(instructions[retryIndex + 2], Mnemonic.Bts, update, bit)
                || exchange is not { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64, Op1Kind: OpKind.Register }
                || exchange.Op1Register != update || !SameAddress(prefetch, exchange)
                || retryBranch.Mnemonic != Mnemonic.Jne || retryBranch.NearBranchTarget != load.IP
                || join.LiveIn.Contains(bit) || join.LiveIn.Contains(word) || join.LiveIn.Contains(update) || join.LiveIn.Contains(Register.RAX)
                || (ptrReg != Register.None && join.LiveIn.Contains(ptrReg))
                || (tableBaseInSetup != Register.None && join.LiveIn.Contains(tableBaseInSetup))
                || !FlagsDieAtEntry(graph, join)
                || graph.Elided.Contains(cmpIndex) || graph.Elided.Contains(branchIndex)
                || Enumerable.Range(setup.Start, retry.End - setup.Start).Any(graph.Elided.Contains))
                continue;

            graph.Elided.Add(cmpIndex);
            graph.Elided.Add(branchIndex);
            for (var index = setup.Start; index < retry.End; index++) graph.Elided.Add(index);
            count++;
        }
        return count;
    }

    private static int FindGuardCmp(IReadOnlyList<Instruction> instructions, int blockStart, int branchIndex)
    {
        var min = Math.Max(blockStart, branchIndex - 6);
        for (var i = branchIndex - 1; i >= min; i--)
        {
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt32,
                    IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None,
                    Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 }
                && ins.GetImmediate(1) == 0)
                return i;
            if ((ins.RflagsModified & ArithmeticFlags) != 0) return -1;
            if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Nop)) return -1;
        }
        return -1;
    }

    private static bool HasMatchingGuardStore(IReadOnlyList<Instruction> instructions, int blockStart, int cmpIndex, int branchIndex, Instruction address)
    {
        var min = Math.Max(blockStart, cmpIndex - 4);
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && SameAddress(address, ins))
                return true;
        }
        return false;
    }

    private static bool OnlyPredecessors(NativeBlock block, params NativeBlock[] expected) =>
        block.Predecessors.Count == expected.Length && expected.All(block.Predecessors.Contains);

    private static bool VolatileScratch(Register register) => register is Register.RCX or Register.RDX or >= Register.R8 and <= Register.R11;

    private static bool WordScratch(Register register) => register == Register.RAX || VolatileScratch(register);

    private static bool NonvolatileBase(Register register) =>
        register is Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15;

    private static bool NonvolatileOrScratchBase(Register register) =>
        NonvolatileBase(register) || VolatileScratch(register) || register == Register.RAX;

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

    private static bool TryResolveRipBase(BlockGraph graph, NativeBlock startBlock, int beforeIndex, Register register, out ulong baseAddr)
    {
        baseAddr = 0;
        var pending = new Stack<(NativeBlock Block, int Limit)>();
        var visited = new HashSet<NativeBlock>();
        var factory = new InstructionInfoFactory();
        var found = false;
        pending.Push((startBlock, beforeIndex));
        while (pending.TryPop(out var item))
        {
            var (block, limit) = item;
            if (!visited.Add(block)) continue;
            if (visited.Count > 64) return false;
            var defined = false;
            for (var index = Math.Min(block.End, limit) - 1; index >= block.Start; index--)
            {
                var ins = graph.Instructions[index];
                foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
                {
                    if (use.Register.GetFullRegister() != register || use.Access is not
                        (OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)) continue;
                    if (ins is not { Mnemonic: Mnemonic.Lea, Op0Register: var dst, IsIPRelativeMemoryOperand: true }
                        || dst != register) return false;
                    var addr = ins.IPRelativeMemoryAddress;
                    if (!found) { baseAddr = addr; found = true; }
                    else if (baseAddr != addr) return false;
                    defined = true;
                    break;
                }
                if (defined) break;
            }
            if (defined) continue;
            if (block.Start == 0 || block.Predecessors.Count == 0) return false;
            foreach (var pred in block.Predecessors) pending.Push((pred, pred.End));
        }
        return found;
    }
}
