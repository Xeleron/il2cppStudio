using Iced.Intel;
using Il2CppStudio.Core.Binary;

namespace Il2CppStudio.Core.Lifting;

internal static class InlineWriteBarrier
{
    private const RflagsBits ArithmeticFlags = RflagsBits.OF | RflagsBits.SF | RflagsBits.ZF
        | RflagsBits.AF | RflagsBits.CF | RflagsBits.PF;

    public static int Elide(BlockGraph graph, VirtualReader reader,
        Func<ulong, Runtime.RuntimeHelperKind>? helperKind = null,
        HashSet<ulong>? elidedFlagAddrs = null,
        HashSet<ulong>? elidedTableBases = null)
    {
        var instructions = graph.Instructions;
        var count = 0;
        var factory = new InstructionInfoFactory();
        for (var bIdx = graph.Blocks.Count - 1; bIdx >= 0; bIdx--)
        {
            var guard = graph.Blocks[bIdx];
            var branchIndex = graph.LastLive(guard);
            if (branchIndex < guard.Start + 1 || branchIndex + 2 >= instructions.Count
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
            // The table base may also be a hoisted image-base register (`lea r13,[ImageBase]` at entry) added
            // to a displacement: `lea rdx,[r13+tableDisp]`. Both resolve to the same constant address and go
            // through the same base-address check as the IP-relative form.
            var sharedStore = branchIndex == guard.Start + 1 && cmpIndex == guard.Start;
            var cursor = setupIndex;
            Register tableBaseInSetup = Register.None;
            ulong tableBaseAddr = 0;
            bool TryConsumeInterleavedTableBase()
            {
                if (tableBaseInSetup != Register.None || cursor >= setup.End) return false;
                var tbl = instructions[cursor];
                if (tbl is not { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register } || !NonvolatileOrScratchBase(tbl.Op0Register))
                    return false;
                if (tbl.IsIPRelativeMemoryOperand)
                {
                    tableBaseInSetup = tbl.Op0Register;
                    tableBaseAddr = tbl.IPRelativeMemoryAddress;
                    cursor++;
                    return true;
                }
                if (tbl.Op1Kind == OpKind.Memory && tbl.MemoryIndex == Register.None && tbl.SegmentPrefix == Register.None
                    && tbl.MemoryBase.IsGPR64() && tbl.MemoryBase != tbl.Op0Register
                    && TryResolveRipBase(graph, guard, branchIndex, tbl.MemoryBase, out var hoistedBase, allowLongWalk: true)
                    && (hoistedBase == reader.ImageBase || reader.IsWritableData(hoistedBase)))
                {
                    tableBaseInSetup = tbl.Op0Register;
                    tableBaseAddr = unchecked(hoistedBase + tbl.MemoryDisplacement64);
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
                && (sharedStore ? HasMatchingIncomingGuardStores(graph, guard, address)
                    : HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address)))
            {
                bit = address.Op0Register;
                cursor++;
            }
            else if (sharedStore) continue;
            else if (address is { Mnemonic: Mnemonic.Add or Mnemonic.Sub, Op0Kind: OpKind.Register,
                    Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 } adjust
                && adjust.Op0Register.IsGPR64()
                && (NonvolatileBase(adjust.Op0Register) || VolatileScratch(adjust.Op0Register))
                && adjust.Op0Register != tableBaseInSetup
                && TryPositiveAdjustment(adjust, out var delta)
                && HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, adjust.Op0Register,
                    Register.None, 1, delta))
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

            if (helperKind is not null && tableBaseInSetup == Register.None && bit == Register.RCX
                && cursor < setup.End)
            {
                var callIdx = cursor;
                while (callIdx < setup.End && instructions[callIdx].Mnemonic == Mnemonic.Nop) callIdx++;
                if (callIdx < setup.End && instructions[callIdx] is { FlowControl: FlowControl.Call, Op0Kind: OpKind.NearBranch64 or OpKind.NearBranch32 } wbCall
                    && helperKind(wbCall.NearBranchTarget) == Runtime.RuntimeHelperKind.WriteBarrier)
                {
                    var afterCall = callIdx + 1;
                    var elideSetupEnd = setup.End;
                    while (afterCall < setup.End && instructions[afterCall].Mnemonic == Mnemonic.Nop) afterCall++;
                    if (afterCall < setup.End
                        && instructions[afterCall] is { Mnemonic: Mnemonic.Jmp, FlowControl: FlowControl.UnconditionalBranch, Op0Kind: OpKind.NearBranch64 or OpKind.NearBranch32 } tailJmp
                        && tailJmp.NearBranchTarget == join.Va)
                    {
                        elideSetupEnd = afterCall;
                        afterCall++;
                        while (afterCall < setup.End && instructions[afterCall].Mnemonic == Mnemonic.Nop) afterCall++;
                    }
                    var helperEndsAtJoin = afterCall == setup.End && setup.Successors is [var wbSucc] && wbSucc == join
                        && !join.LiveIn.Contains(bit)
                        && !join.LiveIn.Contains(Register.RAX)
                        && FlagsDieAtEntry(graph, join)
                        && !graph.Elided.Contains(cmpIndex) && !graph.Elided.Contains(branchIndex)
                        && !Enumerable.Range(setup.Start, elideSetupEnd - setup.Start).Any(graph.Elided.Contains);
                    if (helperEndsAtJoin)
                    {
                        graph.Elided.Add(cmpIndex);
                        graph.Elided.Add(branchIndex);
                        for (var index = setup.Start; index < elideSetupEnd; index++) graph.Elided.Add(index);
                        count++;
                        continue;
                    }
                }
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
            Register usedTableBaseReg = tableBaseInSetup;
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
                else if (!TryResolveRipBase(graph, guard, branchIndex, prefetch.MemoryBase, out baseAddr, allowLongWalk: true)
                    || (baseAddr != reader.ImageBase && !reader.IsWritableData(baseAddr)))
                    continue;
                usedTableBaseReg = prefetch.MemoryBase;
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
                else if (!TryResolveRipBase(graph, guard, branchIndex, baseReg, out baseAddr, allowLongWalk: true))
                    continue;
                usedTableBaseReg = baseReg;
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
            var reloadedGuardReg = Register.None;
            if (retry.End != join.Start)
            {
                var tail = graph.BlockAt(instructions[retry.End].IP);
                if (tail is null || tail.Start != retry.End || tail.End != retry.End + 1
                    || !OnlyPredecessors(tail, retry) || tail.Successors is not [var exit] || exit != join)
                    continue;

                var transfer = instructions[tail.Start];
                var forwardsToJoin = !graph.HasUnresolvedIndirectBranch && join.Start > tail.Start
                    && transfer is { Mnemonic: Mnemonic.Jmp, FlowControl: FlowControl.UnconditionalBranch, Op0Kind: OpKind.NearBranch64 }
                    && transfer.NearBranchTarget == join.Va;
                if (!forwardsToJoin)
                {
                    if (tail.End != join.Start) continue;
                    if (cachedFlagReg != Register.None
                        && IsRipFlagLoad(transfer, cachedFlagReg, flagAddr)
                        && IsRegDeadAtEntry(graph, join, cachedFlagReg.GetFullRegister(), factory))
                    {
                        elideEnd = tail.End;
                    }
                    else if (IsGuardStoreRegisterReload(instructions, graph.Elided, guard.Start, cmpIndex, branchIndex, transfer, factory, out var restoredReg))
                    {
                        // Slow path reloads the exact register just stored in the guard block (e.g. `mov [rsp+0x60], rax; ...; mov rax, [rsp+0x60]`).
                        reloadedGuardReg = restoredReg;
                        elideEnd = tail.End;
                    }
                    else
                    {
                        continue;
                    }
                }
            }

            bool ClobberedAndLive(Register r) => r != Register.None && r != reloadedGuardReg && join.LiveIn.Contains(r);
            if (load is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory }
                || !SameAddress(prefetch, load) || !Registers(copy, Mnemonic.Mov, update, Register.RAX)
                || !VolatileScratch(update) || update == bit || (ptrReg == Register.None && update == word) || update == ptrReg
                || !Registers(instructions[retryIndex + 2], Mnemonic.Bts, update, bit)
                || exchange is not { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64, Op1Kind: OpKind.Register }
                || exchange.Op1Register != update || !SameAddress(prefetch, exchange)
                || retryBranch.Mnemonic != Mnemonic.Jne || retryBranch.NearBranchTarget != load.IP
                || ClobberedAndLive(bit) || ClobberedAndLive(word) || ClobberedAndLive(update) || ClobberedAndLive(Register.RAX)
                || ClobberedAndLive(ptrReg)
                || ClobberedAndLive(tableBaseInSetup)
                || (tempInSetup != Register.None && tempInSetup != bit && tempInSetup != word && tempInSetup != update
                    && tempInSetup != ptrReg && tempInSetup != tableBaseInSetup && tempInSetup != Register.RAX
                    && ClobberedAndLive(tempInSetup))
                || !FlagsDieAtEntry(graph, join)
                || graph.Elided.Contains(cmpIndex) || graph.Elided.Contains(branchIndex)
                || Enumerable.Range(setup.Start, elideEnd - setup.Start).Any(graph.Elided.Contains))
                continue;

            graph.Elided.Add(cmpIndex);
            graph.Elided.Add(branchIndex);
            for (var index = setup.Start; index < elideEnd; index++) graph.Elided.Add(index);
            elidedFlagAddrs?.Add(flagAddr);
            if (elidedTableBases is not null)
            {
                if (tableBaseInSetup != Register.None) elidedTableBases.Add(tableBaseAddr);
                if (usedTableBaseReg != Register.None && usedTableBaseReg != tableBaseInSetup
                    && TryResolveRipBase(graph, guard, branchIndex, usedTableBaseReg, out var resolvedBase, allowLongWalk: true))
                    elidedTableBases.Add(resolvedBase);
                elidedTableBases.Add(cardTableAddr);
            }
            count++;
        }
        return count;
    }

    /// <summary>
    /// Removes now-dead hoisted loads of Boehm GC write-barrier globals (e.g. <c>mov ecx, [GC_incremental]</c>
    /// and <c>lea r15, [GC_dirty_pages]</c>) once every barrier consuming them has been elided.
    /// </summary>
    internal static int ElideDeadBarrierGlobals(BlockGraph graph, HashSet<ulong> flagAddrs, HashSet<ulong> tableBases)
    {
        if (flagAddrs.Count == 0 && tableBases.Count == 0) return 0;
        var instructions = graph.Instructions;
        var elided = 0;

        foreach (var block in graph.Blocks)
        {
            for (var i = block.End - 1; i >= block.Start; i--)
            {
                if (graph.Elided.Contains(i)) continue;
                var ins = instructions[i];
                if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                        MemorySize: MemorySize.UInt32, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
                    && ins.Op0Register.IsGPR32()
                    && flagAddrs.Contains(ins.IPRelativeMemoryAddress)
                    && !graph.IsDefLiveAfter(block, i, ins.Op0Register.GetFullRegister()))
                {
                    graph.Elided.Add(i);
                    elided++;
                    continue;
                }
                if (ins is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                        IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
                    && ins.Op0Register.IsGPR64()
                    && tableBases.Contains(ins.IPRelativeMemoryAddress)
                    && !graph.IsDefLiveAfter(block, i, ins.Op0Register.GetFullRegister()))
                {
                    graph.Elided.Add(i);
                    elided++;
                }
            }
        }
        return elided;
    }

    private static bool IsGuardStoreRegisterReload(IReadOnlyList<Instruction> instructions, HashSet<int> elided,
        int guardStart, int cmpIndex, int branchIndex, in Instruction reload, InstructionInfoFactory factory,
        out Register restoredReg)
    {
        restoredReg = Register.None;
        if (reload is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                MemorySize: MemorySize.UInt64, IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None }
            || !reload.Op0Register.IsGPR64())
            return false;

        var reg = reload.Op0Register.GetFullRegister();
        var min = Math.Max(guardStart, cmpIndex - 6);
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex || elided.Contains(i)) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None, Op1Kind: OpKind.Register }
                && ins.Op1Register == reload.Op0Register
                && SameAddress(reload, ins))
            {
                restoredReg = reg;
                return true;
            }
            if (WritesRegister(factory, ins, reg)
                || WritesRegister(factory, ins, reload.MemoryBase)
                || WritesRegister(factory, ins, reload.MemoryIndex))
                return false;
        }
        return false;
    }

    private static bool IsRegDeadAtEntry(BlockGraph graph, NativeBlock start, Register fullReg, InstructionInfoFactory factory)
    {
        if (!start.LiveIn.Contains(fullReg)) return true;
        var cur = start;
        var visited = new HashSet<NativeBlock>();
        for (var hop = 0; hop < 256 && cur is not null && visited.Add(cur); hop++)
        {
            var lastLive = -1;
            for (var i = cur.Start; i < cur.End; i++)
            {
                if (graph.Elided.Contains(i)) continue;
                lastLive = i;
                var flow = graph.Instructions[i].FlowControl;
                if (flow is FlowControl.Call or FlowControl.IndirectCall)
                    return fullReg is Register.RAX or Register.R10 or Register.R11;
                var info = factory.GetInfo(graph.Instructions[i]);
                var reads = false;
                var writes = false;
                foreach (var use in info.GetUsedRegisters())
                {
                    if (use.Register.GetFullRegister() != fullReg) continue;
                    if (use.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.ReadCondWrite) reads = true;
                    else if (use.Access is OpAccess.Write or OpAccess.CondWrite) writes = true;
                }
                if (reads) return false;
                if (writes) return true;
            }
            if (cur.Successors.Count == 1)
            {
                cur = cur.Successors[0];
                continue;
            }
            if (cur.Successors.Count == 2
                && (lastLive < 0 || graph.Instructions[lastLive].FlowControl == FlowControl.Next))
            {
                var nextIdx = cur.End;
                while (nextIdx < graph.Instructions.Count && graph.Elided.Contains(nextIdx)) nextIdx++;
                if (nextIdx >= graph.Instructions.Count) return !cur.LiveOut.Contains(fullReg);
                cur = graph.BlockAt(graph.Instructions[nextIdx].IP);
                continue;
            }
            return !cur.LiveOut.Contains(fullReg);
        }
        return false;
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
                        ? 0UL : null, out _, blockBudget: HoistedDefinitionBudget(graph, zeroRegister)))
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
                ? ins.IPRelativeMemoryAddress : null, out flagAddr, blockBudget: 512);

    private static bool TryResolveRegisterDefinition(BlockGraph graph, NativeBlock startBlock, int beforeIndex,
        Register register, Func<Instruction, ulong?> resolve, out ulong value, int blockBudget = 64)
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
            if (visited.Count > blockBudget) return false;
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
            branchIndex, address.MemoryBase, address.MemoryIndex, address.MemoryIndexScale, address.MemoryDisplacement64,
            allowBaseCopy: true);

    private static bool HasMatchingIncomingGuardStores(BlockGraph graph, NativeBlock guard, in Instruction address)
    {
        if (graph.HasUnresolvedIndirectBranch || guard.Predecessors.Count < 2 || address.SegmentPrefix != Register.None
            || address.MemoryIndex != Register.None || !address.MemoryBase.IsGPR64()
            || address.MemoryBase is Register.RSP or Register.RBP)
            return false;

        var factory = new InstructionInfoFactory();
        var pending = new Stack<NativeBlock>();
        var visited = new HashSet<NativeBlock>();
        pending.Push(guard);
        var instructionsLeft = 32;
        while (pending.TryPop(out var block))
        {
            if (!visited.Add(block)) continue;
            var matched = false;
            for (var index = block == guard ? block.Start - 1 : block.End - 1; index >= block.Start; index--)
            {
                if (--instructionsLeft < 0 || graph.Elided.Contains(index)) return false;
                var ins = graph.Instructions[index];
                if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                        SegmentPrefix: Register.None, MemoryIndex: Register.None,
                        Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                    && ins.MemoryBase == address.MemoryBase && ins.MemoryDisplacement64 == address.MemoryDisplacement64)
                {
                    matched = true;
                    break;
                }
                if (ins.FlowControl is not (FlowControl.Next or FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                    || WritesRegister(factory, ins, address.MemoryBase))
                    return false;
                foreach (var use in factory.GetInfo(ins).GetUsedMemory())
                    if (use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite)
                        return false;
            }
            if (matched) continue;
            if (block.Predecessors.Count == 0) return false;
            foreach (var predecessor in block.Predecessors)
            {
                if (predecessor.Start >= block.Start || predecessor.IsTrap || predecessor.IsPadding) return false;
                pending.Push(predecessor);
            }
        }
        return true;
    }

    private static bool HasMatchingGuardStore(IReadOnlyList<Instruction> instructions, int blockStart, int cmpIndex,
        int branchIndex, Register memoryBase, Register memoryIndex, int scale, ulong displacement, bool allowBaseCopy = false)
    {
        var min = Math.Max(blockStart, cmpIndex - 4);
        var factory = new InstructionInfoFactory();
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    SegmentPrefix: Register.None, Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.MemoryIndex == memoryIndex && ins.MemoryIndexScale == scale && ins.MemoryDisplacement64 == displacement
                && (ins.MemoryBase == memoryBase
                    || allowBaseCopy && memoryIndex == Register.None && memoryBase.IsGPR64() && ins.MemoryBase.IsGPR64()
                    && HasGuardBaseCopy(instructions, blockStart, i, memoryBase, ins.MemoryBase, factory)))
                return true;
            if (ins is { Mnemonic: Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu or Mnemonic.Movdqa,
                    Op0Kind: OpKind.Memory, Op1Kind: OpKind.Register, SegmentPrefix: Register.None }
                && ins.MemoryIndex == memoryIndex && ins.MemoryIndexScale == scale && ins.MemoryDisplacement64 == displacement
                && (ins.MemoryBase == memoryBase
                    || allowBaseCopy && memoryIndex == Register.None && memoryBase.IsGPR64() && ins.MemoryBase.IsGPR64()
                    && HasGuardBaseCopy(instructions, blockStart, i, memoryBase, ins.MemoryBase, factory)))
                return true;
            if (ins.FlowControl != FlowControl.Next || WritesRegister(factory, ins, memoryBase)
                || WritesRegister(factory, ins, memoryIndex))
                return false;
        }
        return false;
    }

    private static bool HasGuardBaseCopy(IReadOnlyList<Instruction> instructions, int blockStart, int storeIndex,
        Register barrierBase, Register storeBase, InstructionInfoFactory factory)
    {
        for (var index = storeIndex - 1; index >= Math.Max(blockStart, storeIndex - 3); index--)
        {
            var instruction = instructions[index];
            if (Registers(instruction, Mnemonic.Mov, barrierBase, storeBase)) return true;
            if (instruction.FlowControl != FlowControl.Next || WritesRegister(factory, instruction, barrierBase)
                || WritesRegister(factory, instruction, storeBase))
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

    private static int HoistedDefinitionBudget(BlockGraph graph, Register register) =>
        NonvolatileBase(register.GetFullRegister()) && !graph.HasUnresolvedIndirectBranch ? 512 : 64;

    private static bool NonvolatileOrScratchBase(Register register) =>
        NonvolatileBase(register) || VolatileScratch(register) || register == Register.RAX;

    private static Register Low32(Register register) => register - Register.RAX + Register.EAX;

    private static bool Registers(Instruction ins, Mnemonic mnemonic, Register dst, Register src) =>
        ins.Mnemonic == mnemonic && ins.Op0Kind == OpKind.Register && ins.Op0Register == dst
        && ins.Op1Kind == OpKind.Register && ins.Op1Register == src;

    private static bool TryPositiveAdjustment(in Instruction ins, out ulong delta)
    {
        delta = 0;
        var immediate = unchecked((long)ins.GetImmediate(1));
        var effective = ins.Mnemonic == Mnemonic.Add ? immediate : -immediate;
        if (effective <= 0) return false;
        delta = (ulong)effective;
        return true;
    }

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

    private static bool TryResolveRipBase(BlockGraph graph, NativeBlock startBlock, int beforeIndex, Register register, out ulong baseAddr,
        bool allowLongWalk = false) =>
        TryResolveRegisterDefinition(graph, startBlock, beforeIndex, register,
            ins => ins is { Mnemonic: Mnemonic.Lea, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
                && ins.Op0Register == register ? ins.IPRelativeMemoryAddress : null, out baseAddr,
            blockBudget: allowLongWalk ? HoistedDefinitionBudget(graph, register) : 64);
}
