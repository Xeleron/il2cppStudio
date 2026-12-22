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

            var cmpIndex = FindGuardCmp(graph, guard, branchIndex, reader, out var cachedFlagReg, out var flagAddr);
            if (cmpIndex < 0) continue;
            if (!reader.IsWritableData(flagAddr)) continue;

            var setupIndex = branchIndex + 1;
            var setup = graph.BlockAt(instructions[setupIndex].IP);
            var join = graph.BlockAt(instructions[branchIndex].NearBranchTarget);
            if (setup is null || join is null || !OnlyPredecessors(setup, guard))
                continue;

            // Walk setup allowing at most one interleaved `lea tableBase, [rip+...]` anywhere
            // before `prefetchw`, collecting the store-address load and 6-step card-table bit/word computation.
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

            Register bit = Register.None;
            Register tempInSetup = Register.None;
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End) continue;
            var address = instructions[cursor];
            if (address is { Mnemonic: Mnemonic.Lea, Op1Kind: OpKind.Memory, IsIPRelativeMemoryOperand: false }
                && VolatileScratch(address.Op0Register)
                && (tableBaseInSetup == Register.None || address.MemoryBase != tableBaseInSetup && address.MemoryIndex != tableBaseInSetup)
                && HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address))
            {
                bit = address.Op0Register;
                cursor++;
            }
            else if (address is { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && address.Op0Register.IsGPR64()
                && (NonvolatileBase(address.Op0Register) || VolatileScratch(address.Op0Register))
                && address.Op0Register != tableBaseInSetup
                && HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address.Op0Register,
                    Register.None, 1, address.GetImmediate(1)))
            {
                bit = address.Op0Register;
                cursor++;
            }
            else if (address is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } movBit
                && movBit.Op0Register.IsGPR64() && movBit.Op1Register.IsGPR64()
                && VolatileScratch(movBit.Op0Register)
                && HasMatchingOffset0GuardStore(instructions, guard.Start, cmpIndex, branchIndex, movBit.Op1Register))
            {
                bit = movBit.Op0Register;
                cursor++;
            }
            else if (address is { Mnemonic: Mnemonic.Shr, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8 }
                && NonvolatileBase(address.Op0Register) && address.Op0Register != tableBaseInSetup
                && address.GetImmediate(1) == 12
                && HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address.Op0Register,
                    Register.None, 1, 0))
            {
                // In-place field address: the guard already held the field address in a nonvolatile register
                // (`lea rdi,[rbx+80h]; cmp [rdi],rbp; ...; mov [rdi],rbp`), so the barrier shifts that register
                // directly instead of recomputing the address in a scratch register.
                bit = address.Op0Register;
            }
            else if (TryMatchStaticFieldAddressReload(instructions, setup.End, guard.Start, cmpIndex, branchIndex,
                ref cursor, TryConsumeInterleavedTableBase, out var sfBit, out var sfTmp))
            {
                bit = sfBit;
                tempInSetup = sfTmp;
            }
            else
            {
                continue;
            }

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
            var bitMasked = cursor < setup.End && Immediate(instructions[cursor], Mnemonic.And, Low32(bit), 63);
            if (bitMasked)
            {
                cursor++;
                TryConsumeInterleavedTableBase();
            }

            Register ptrReg = Register.None;
            Instruction prefetch;
            ulong cardTableAddr;
            int retryIndex;
            if (bitMasked && cursor < setup.End && instructions[cursor].Mnemonic == Mnemonic.Prefetchw)
            {
                // Variant A: prefetchw [baseReg + word*8 (+ disp)] where baseReg resolves to a RIP-relative address
                // (ImageBase or a writable card-table global).
                prefetch = instructions[cursor];
                if (prefetch is not { Op0Kind: OpKind.Memory, MemoryIndexScale: 8 }
                    || prefetch.MemoryIndex != word || !NonvolatileOrScratchBase(prefetch.MemoryBase))
                    continue;
                ulong baseAddr;
                if (tableBaseInSetup != Register.None && prefetch.MemoryBase == tableBaseInSetup)
                    baseAddr = tableBaseAddr;
                else if (!TryResolveRipBase(graph, guard, branchIndex, prefetch.MemoryBase, out baseAddr)
                    || (baseAddr != reader.ImageBase && !reader.IsWritableData(baseAddr)))
                    continue;
                cardTableAddr = unchecked(baseAddr + prefetch.MemoryDisplacement64);
                retryIndex = cursor + 1;
            }
            else if (cursor < setup.End
                && instructions[cursor] is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory, MemoryIndexScale: 8, IsIPRelativeMemoryOperand: false } leaPtr
                && leaPtr.SegmentPrefix == Register.None
                && leaPtr.MemoryIndex == word
                && WordScratch(leaPtr.Op0Register)
                && leaPtr.Op0Register != bit)
            {
                // Variant B (MSVC): lea ptr, [tableBase + word*8 (+ disp1)]; prefetchw [ptr + disp2]
                ptrReg = leaPtr.Op0Register;
                var baseReg = leaPtr.MemoryBase;
                cursor++;
                if (baseReg == Register.None)
                {
                    if (cursor >= setup.End || instructions[cursor] is not
                        { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register } addBase
                        || addBase.Op0Register != ptrReg || addBase.Op1Register == ptrReg
                        || (!NonvolatileBase(addBase.Op1Register) && addBase.Op1Register != tableBaseInSetup))
                        continue;
                    baseReg = addBase.Op1Register;
                    cursor++;
                }
                if (!NonvolatileOrScratchBase(baseReg) || baseReg == bit || baseReg == word || baseReg == tempInSetup)
                    continue;
                if (!bitMasked && (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.And, Low32(bit), 63)))
                    continue;
                if (cursor >= setup.End) continue;
                prefetch = instructions[cursor];
                if (prefetch is not { Mnemonic: Mnemonic.Prefetchw, Op0Kind: OpKind.Memory, MemoryIndex: Register.None }
                    || prefetch.SegmentPrefix != Register.None
                    || prefetch.MemoryBase != ptrReg)
                    continue;
                ulong baseAddr;
                if (tableBaseInSetup != Register.None && baseReg == tableBaseInSetup)
                    baseAddr = tableBaseAddr;
                else if (!TryResolveRipBase(graph, guard, branchIndex, baseReg, out baseAddr))
                    continue;
                cardTableAddr = unchecked(baseAddr + leaPtr.MemoryDisplacement64 + prefetch.MemoryDisplacement64);
                retryIndex = cursor + 1;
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
            if (retry is null || !OnlyPredecessors(retry, setup, retry) || retry.End != retryIndex + 5)
                continue;

            var elideEnd = retry.End;
            if (retry.End != join.Start)
            {
                // Allow a 1-instruction post-barrier reload of the same cached flag global when that register is dead at join.
                if (cachedFlagReg == Register.None || retry.End + 1 != join.Start)
                    continue;
                var postReload = graph.BlockAt(instructions[retry.End].IP);
                if (postReload is null || postReload.Start != retry.End || postReload.End != join.Start
                    || !OnlyPredecessors(postReload, retry)
                    || !IsRipFlagLoad(instructions[postReload.Start], cachedFlagReg, flagAddr)
                    || join.LiveIn.Contains(cachedFlagReg.GetFullRegister()))
                    continue;
                elideEnd = postReload.End;
            }

            if (load is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory }
                || !SameAddress(prefetch, load) || !Registers(copy, Mnemonic.Mov, update, Register.RAX)
                || !VolatileScratch(update) || update == bit || (ptrReg == Register.None && update == word) || update == ptrReg
                || !Registers(instructions[retryIndex + 2], Mnemonic.Bts, update, bit)
                || exchange is not { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64, Op1Kind: OpKind.Register }
                || exchange.Op1Register != update || !SameAddress(prefetch, exchange)
                || retryBranch.Mnemonic != Mnemonic.Jne || retryBranch.NearBranchTarget != load.IP
                || join.LiveIn.Contains(bit) || join.LiveIn.Contains(word) || join.LiveIn.Contains(update) || join.LiveIn.Contains(Register.RAX)
                || (ptrReg != Register.None && join.LiveIn.Contains(ptrReg))
                || (tableBaseInSetup != Register.None && join.LiveIn.Contains(tableBaseInSetup))
                || (tempInSetup != Register.None && tempInSetup != bit && tempInSetup != word && tempInSetup != update
                    && tempInSetup != ptrReg && tempInSetup != tableBaseInSetup && tempInSetup != Register.RAX
                    && join.LiveIn.Contains(tempInSetup))
                || !FlagsDieAtEntry(graph, join)
                || graph.Elided.Contains(cmpIndex) || graph.Elided.Contains(branchIndex)
                || Enumerable.Range(setup.Start, elideEnd - setup.Start).Any(graph.Elided.Contains))
                continue;

            graph.Elided.Add(cmpIndex);
            graph.Elided.Add(branchIndex);
            for (var index = setup.Start; index < elideEnd; index++) graph.Elided.Add(index);
            count++;
        }
        return count;
    }

    private static int FindGuardCmp(BlockGraph graph, NativeBlock guard, int branchIndex, VirtualReader reader,
        out Register cachedFlagReg, out ulong flagAddr)
    {
        cachedFlagReg = Register.None;
        flagAddr = 0;
        var instructions = graph.Instructions;
        var min = Math.Max(guard.Start, branchIndex - 6);
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (graph.Elided.Contains(i)) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt32,
                    IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None,
                    Op1Kind: OpKind.Immediate8to32 or OpKind.Immediate32 }
                && ins.GetImmediate(1) == 0)
            {
                flagAddr = ins.IPRelativeMemoryAddress;
                return i;
            }
            if (ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt32,
                    IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None, Op1Kind: OpKind.Register }
                && ins.Op1Register is var zeroRegister && zeroRegister.IsGPR32()
                && TryResolveRegisterDefinition(graph, guard, i, zeroRegister,
                    definition => Registers(definition, Mnemonic.Xor, zeroRegister, zeroRegister)
                        ? 0UL : null, out _))
            {
                flagAddr = ins.IPRelativeMemoryAddress;
                return i;
            }
            if (ins is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && ins.Op0Register == ins.Op1Register && ins.Op0Register.IsGPR32()
                && TryResolveRipFlagLoad(graph, guard, i, ins.Op0Register, reader, out var resolvedAddr))
            {
                cachedFlagReg = ins.Op0Register;
                flagAddr = resolvedAddr;
                return i;
            }
            if ((ins.RflagsModified & ArithmeticFlags) != 0) return -1;
            if (ins.Mnemonic is not (Mnemonic.Mov or Mnemonic.Lea or Mnemonic.Nop)) return -1;
        }
        return -1;
    }

    private static bool IsRipFlagLoad(in Instruction ins, Register reg32, ulong flagAddr) =>
        ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
            MemorySize: MemorySize.UInt32, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
        && ins.Op0Register == reg32
        && ins.IPRelativeMemoryAddress == flagAddr;

    private static bool TryResolveRipFlagLoad(BlockGraph graph, NativeBlock startBlock, int beforeIndex,
        Register reg32, VirtualReader reader, out ulong flagAddr) =>
        TryResolveRegisterDefinition(graph, startBlock, beforeIndex, reg32,
            ins => IsRipFlagLoad(ins, reg32, ins.IPRelativeMemoryAddress) && reader.IsWritableData(ins.IPRelativeMemoryAddress)
                ? ins.IPRelativeMemoryAddress : null, out flagAddr);

    private static bool TryResolveRegisterDefinition(BlockGraph graph, NativeBlock startBlock, int beforeIndex,
        Register register, Func<Instruction, ulong?> resolve, out ulong value)
    {
        value = 0;
        var fullReg = register.GetFullRegister();
        var pending = new Stack<(NativeBlock Block, int Limit)>();
        var visited = new HashSet<(NativeBlock, int)>();
        var factory = new InstructionInfoFactory();
        var found = false;
        pending.Push((startBlock, beforeIndex));
        while (pending.TryPop(out var item))
        {
            var (block, limit) = item;
            if (!visited.Add(item)) continue;
            if (visited.Count > 64) return false;
            var defined = false;
            for (var index = Math.Min(block.End, limit) - 1; index >= block.Start; index--)
            {
                if (graph.Elided.Contains(index)) continue;
                var ins = graph.Instructions[index];
                if (!NonvolatileBase(fullReg) && ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                    return false;
                if (WritesRegister(factory, ins, fullReg))
                {
                    if (resolve(ins) is not { } resolved) return false;
                    if (found && value != resolved) return false;
                    value = resolved;
                    found = true;
                    defined = true;
                    break;
                }
            }
            if (defined) continue;
            if (block.Start == 0 || block.Predecessors.Count == 0) return false;
            foreach (var pred in block.Predecessors) pending.Push((pred, pred.End));
        }
        return found;
    }

    private static bool HasMatchingOffset0GuardStore(IReadOnlyList<Instruction> instructions, int blockStart, int cmpIndex, int branchIndex, Register baseReg)
    {
        var min = Math.Max(blockStart, cmpIndex - 6);
        // Track register aliases copied from baseReg (e.g. `mov [rcx], rdx; mov r10, rcx; ... mov r11, rcx`).
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    MemoryIndex: Register.None, MemoryDisplacement64: 0, SegmentPrefix: Register.None,
                    Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.MemoryBase == baseReg)
                return true;
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && ins.Op0Register == baseReg && ins.Op1Register.IsGPR64())
                baseReg = ins.Op1Register;
        }
        return false;
    }

    private static bool TryMatchStaticFieldAddressReload(IReadOnlyList<Instruction> instructions, int setupEnd,
        int guardStart, int cmpIndex, int branchIndex, ref int cursor, Func<bool> tryConsumeTableBase,
        out Register bit, out Register tmp)
    {
        bit = Register.None;
        tmp = Register.None;
        var saved = cursor;
        if (cursor + 1 >= setupEnd) return false;
        var loadTypeInfo = instructions[cursor];
        if (loadTypeInfo is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                MemorySize: MemorySize.UInt64, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
            || !WordScratch(loadTypeInfo.Op0Register))
            return false;
        tmp = loadTypeInfo.Op0Register;
        var typeInfoAddr = loadTypeInfo.IPRelativeMemoryAddress;
        cursor++;
        tryConsumeTableBase();
        if (cursor >= setupEnd) { cursor = saved; return false; }

        var loadStatic = instructions[cursor];
        if (loadStatic is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                MemorySize: MemorySize.UInt64, IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None,
                MemoryIndex: Register.None }
            || loadStatic.MemoryBase != tmp || !VolatileScratch(loadStatic.Op0Register))
        {
            cursor = saved;
            return false;
        }
        bit = loadStatic.Op0Register;
        var staticFieldsOff = loadStatic.MemoryDisplacement64;
        ulong disp = 0;
        cursor++;
        tryConsumeTableBase();
        if (cursor < setupEnd)
        {
            var next = instructions[cursor];
            if (next is { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && next.Op0Register == bit)
            {
                disp = next.GetImmediate(1);
                cursor++;
            }
            else if (next is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None, MemoryIndex: Register.None }
                && next.Op0Register == bit && next.MemoryBase == bit)
            {
                disp = next.MemoryDisplacement64;
                cursor++;
            }
        }

        // Verify the guard block actually stored to [staticFields + disp] loaded from the same TypeInfo + staticFieldsOff.
        var min = Math.Max(guardStart, cmpIndex - 6);
        var storeReg = Register.None;
        var storeIdx = -1;
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    MemoryIndex: Register.None, SegmentPrefix: Register.None,
                    Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.MemoryDisplacement64 == disp)
            {
                storeReg = ins.MemoryBase;
                storeIdx = i;
                break;
            }
        }
        if (storeReg == Register.None) { cursor = saved; return false; }

        var guardStaticIdx = -1;
        var guardTmp = Register.None;
        for (var i = storeIdx - 1; i >= Math.Max(guardStart, storeIdx - 6); i--)
        {
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt64, IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None,
                    MemoryIndex: Register.None }
                && ins.Op0Register == storeReg && ins.MemoryDisplacement64 == staticFieldsOff)
            {
                guardStaticIdx = i;
                guardTmp = ins.MemoryBase;
                break;
            }
        }
        if (guardStaticIdx < 0) { cursor = saved; return false; }

        for (var i = guardStaticIdx - 1; i >= Math.Max(guardStart, guardStaticIdx - 6); i--)
        {
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt64, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
                && ins.Op0Register == guardTmp && ins.IPRelativeMemoryAddress == typeInfoAddr)
                return true;
        }
        cursor = saved;
        return false;
    }

    private static bool HasMatchingGuardStore(IReadOnlyList<Instruction> instructions, int blockStart, int cmpIndex, int branchIndex, Instruction address)
        => address.SegmentPrefix == Register.None && HasMatchingGuardStore(instructions, blockStart, cmpIndex,
            branchIndex, address.MemoryBase, address.MemoryIndex, address.MemoryIndexScale, address.MemoryDisplacement64);

    private static bool HasMatchingGuardStore(IReadOnlyList<Instruction> instructions, int blockStart, int cmpIndex,
        int branchIndex, Register memoryBase, Register memoryIndex, int scale, ulong displacement)
    {
        var min = Math.Max(blockStart, cmpIndex - 4);
        var factory = new InstructionInfoFactory();
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    SegmentPrefix: Register.None, Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.MemoryBase == memoryBase && ins.MemoryIndex == memoryIndex && ins.MemoryIndexScale == scale
                && ins.MemoryDisplacement64 == displacement)
                return true;
            if (ins.FlowControl != FlowControl.Next || WritesRegister(factory, ins, memoryBase)
                || WritesRegister(factory, ins, memoryIndex))
                return false;
        }
        return false;
    }

    private static bool WritesRegister(InstructionInfoFactory factory, in Instruction ins, Register register)
    {
        if (register == Register.None) return false;
        foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
            if (use.Register.GetFullRegister() == register && use.Access is
                OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                return true;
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
        var active = new HashSet<NativeBlock>();
        var visitedCount = 0;
        return FlagsDieFrom(graph, join, ArithmeticFlags, active, ref visitedCount);
    }

    private static bool FlagsDieFrom(BlockGraph graph, NativeBlock block, RflagsBits remaining,
        HashSet<NativeBlock> active, ref int visitedCount)
    {
        if (remaining == 0) return true;
        if (active.Contains(block) || ++visitedCount > 8) return false;
        active.Add(block);
        try
        {
            for (var index = block.Start; index < block.End; index++)
            {
                if (graph.Elided.Contains(index)) continue;
                var ins = graph.Instructions[index];
                if ((remaining & ins.RflagsRead) != 0) return false;
                remaining &= ~ins.RflagsModified;
                if (remaining == 0 || ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall or FlowControl.Return)
                    return true;
                if (ins.FlowControl == FlowControl.UnconditionalBranch)
                {
                    if (block.Successors.Count == 0) return false;
                    foreach (var s in block.Successors)
                        if (!FlagsDieFrom(graph, s, remaining, active, ref visitedCount)) return false;
                    return true;
                }
                if (ins.FlowControl != FlowControl.Next) return false;
            }
            if (block.Successors.Count == 0) return false;
            foreach (var s in block.Successors)
                if (!FlagsDieFrom(graph, s, remaining, active, ref visitedCount)) return false;
            return true;
        }
        finally
        {
            active.Remove(block);
        }
    }

    private static bool TryResolveRipBase(BlockGraph graph, NativeBlock startBlock, int beforeIndex, Register register, out ulong baseAddr) =>
        TryResolveRegisterDefinition(graph, startBlock, beforeIndex, register,
            ins => ins is { Mnemonic: Mnemonic.Lea, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
                && ins.Op0Register == register ? ins.IPRelativeMemoryAddress : null, out baseAddr);
}
