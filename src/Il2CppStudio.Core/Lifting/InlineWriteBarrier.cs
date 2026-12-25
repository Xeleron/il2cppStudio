using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;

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
            {
                ShapeCounters.Hit("write-barrier-decline:setup-join");
                continue;
            }

            // Walk setup allowing at most one interleaved `lea tableBase, [rip+...]` anywhere
            // before `prefetchw`, collecting the store-address load and 6-step card-table bit/word computation.
            // The table base may also be a hoisted image-base register (`lea r13,[ImageBase]` at entry) added
            // to a displacement: `lea rdx,[r13+tableDisp]`. Both resolve to the same constant address and go
            // through the same base-address check as the IP-relative form.
            var sharedStore = branchIndex == guard.Start + 1 && cmpIndex == guard.Start;
            var cursor = setupIndex;
            Register tableBaseInSetup = Register.None;
            ulong tableBaseAddr = 0;
            // The compiler may recompute the card-table base at several points in the
            // setup (lea table,[rip+...] interleaved between the shift/mask steps);
            // every recomputation must resolve to the same constant address.
            bool TryConsumeInterleavedTableBase()
            {
                if (cursor >= setup.End) return false;
                var tbl = instructions[cursor];
                if (tbl is not { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register } || !NonvolatileOrScratchBase(tbl.Op0Register))
                    return false;
                ulong addr;
                if (tbl.IsIPRelativeMemoryOperand)
                    addr = tbl.IPRelativeMemoryAddress;
                else if (tbl.Op1Kind == OpKind.Memory && tbl.MemoryIndex == Register.None && tbl.SegmentPrefix == Register.None
                    && tbl.MemoryBase.IsGPR64() && tbl.MemoryBase != tbl.Op0Register
                    && TryResolveRipBase(graph, guard, branchIndex, tbl.MemoryBase, out var hoistedBase, allowLongWalk: true)
                    && (hoistedBase == reader.ImageBase || reader.IsWritableData(hoistedBase)))
                    addr = unchecked(hoistedBase + tbl.MemoryDisplacement64);
                else
                    return false;
                if (tableBaseInSetup != Register.None && addr != tableBaseAddr) return false;
                tableBaseInSetup = tbl.Op0Register;
                tableBaseAddr = addr;
                cursor++;
                return true;
            }

            Register bit = Register.None;
            Register tempInSetup = Register.None;
            var genericTemps = new List<Register>();
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End) continue;
            var address = instructions[cursor];
            if (address is { Mnemonic: Mnemonic.Lea, Op1Kind: OpKind.Memory, IsIPRelativeMemoryOperand: false }
                && VolatileScratch(address.Op0Register)
                && (tableBaseInSetup == Register.None || address.MemoryBase != tableBaseInSetup && address.MemoryIndex != tableBaseInSetup)
                && (sharedStore ? HasMatchingIncomingGuardStores(graph, guard, address)
                    : HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address)
                        || HasMatchingIncomingGuardStores(graph, guard, address)))
            {
                bit = address.Op0Register;
                cursor++;
            }
            else if (sharedStore)
            {
                ShapeCounters.Hit($"write-barrier-decline:shared-store-address:{address.Mnemonic}");
                continue;
            }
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
                && (NonvolatileBase(address.Op0Register) || VolatileScratch(address.Op0Register))
                && address.Op0Register != tableBaseInSetup
                && address.GetImmediate(1) == 12
                && HasMatchingGuardStore(instructions, guard.Start, cmpIndex, branchIndex, address.Op0Register,
                    Register.None, 1, 0, allowBaseCopy: true))
            {
                // In-place field address: the guard already held the field address in a nonvolatile register
                // (`lea rdi,[rbx+80h]; cmp [rdi],rbp; ...; mov [rdi],rbp`), so the barrier shifts that register
                // directly instead of recomputing the address in a scratch register.
                bit = address.Op0Register;
            }
            else if (TryMatchArrayElementAddress(instructions, setup.End, guard.Start, cmpIndex, branchIndex,
                ref cursor, TryConsumeInterleavedTableBase, out var arrayBit))
            {
                bit = arrayBit;
            }
            else if (TryMatchStaticFieldAddressReload(instructions, setup.End, guard.Start, cmpIndex, branchIndex,
                ref cursor, TryConsumeInterleavedTableBase, out var sfBit, out var sfTmp))
            {
                bit = sfBit;
                tempInSetup = sfTmp;
            }
            else if (!sharedStore && TryMatchGenericAddress(graph, guard, instructions, setup.End, guard.Start, cmpIndex, branchIndex,
                ref cursor, TryConsumeInterleavedTableBase, out var genericBit, out var matchedTemps))
            {
                bit = genericBit;
                genericTemps = matchedTemps;
            }
            else
            {
                ShapeCounters.Hit($"write-barrier-decline:address-shape:{address.Mnemonic}");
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
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.Shr, bit, 12))
            {
                ShapeCounters.Hit("write-barrier-decline:shr12");
                continue;
            }
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.And, Low32(bit), 0x1FFFFF))
            {
                ShapeCounters.Hit("write-barrier-decline:and-mask");
                continue;
            }
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End) continue;
            var wordCopy = instructions[cursor++];
            var word = wordCopy.Op0Register.GetFullRegister();
            if (!Registers(wordCopy, Mnemonic.Mov, Low32(word), Low32(bit))
                || !WordScratch(word) || word == bit || word == tableBaseInSetup)
            {
                ShapeCounters.Hit($"write-barrier-decline:word-copy:{wordCopy.Mnemonic}");
                continue;
            }
            TryConsumeInterleavedTableBase();
            if (cursor >= setup.End || !Immediate(instructions[cursor++], Mnemonic.Shr, word, 6))
            {
                ShapeCounters.Hit("write-barrier-decline:shr6");
                continue;
            }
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
                ShapeCounters.Hit($"write-barrier-decline:prefetch-shape:{(cursor < setup.End ? instructions[cursor].Mnemonic.ToString() : "end")}:masked{(bitMasked ? "yes" : "no")}");
                continue;
            }

            if (tableBaseInSetup != Register.None && (tableBaseInSetup == bit || tableBaseInSetup == word))
                continue;

            if (!reader.IsWritableData(cardTableAddr))
            {
                ShapeCounters.Hit("write-barrier-decline:card-table-not-writable");
                continue;
            }
            while (retryIndex < setup.End && instructions[retryIndex].Mnemonic == Mnemonic.Nop) retryIndex++;
            if (retryIndex != setup.End || retryIndex + 5 >= instructions.Count)
            {
                ShapeCounters.Hit("write-barrier-decline:retry-position");
                continue;
            }

            var load = instructions[retryIndex];
            var copy = instructions[retryIndex + 1];
            var update = copy.Op0Register;
            var exchange = instructions[retryIndex + 3];
            var retryBranch = instructions[retryIndex + 4];
            var retry = graph.BlockAt(load.IP);
            if (retry is null || !OnlyPredecessors(retry, setup, retry) || retry.End != retryIndex + 5)
            {
                ShapeCounters.Hit("write-barrier-decline:retry-block");
                continue;
            }

            var elideEnd = retry.End;
            var reloadedGuardReg = Register.None;
            var tailFlagDest = Register.None;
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
                    else if (IsRipFlagReload(transfer, flagAddr, out tailFlagDest)
                        && tail.End == join.Start
                        && (!join.LiveIn.Contains(tailFlagDest)
                            || OnlyBarrierGuardTestUse(graph, join, tailFlagDest)))
                    {
                        // The compiler reloads the barrier flag after the retry loop because the
                    // setup clobbered the register that cached it; the reload destination is
                    // whichever scratch register the next store's guard will test. The reload
                    // is plumbing when it reads the same flag cell and its destination is
                    // either dead at the join or used there only by the next barrier guard
                    // test (itself plumbing). Any other use keeps the whole barrier visible.
                        elideEnd = tail.End;
                    }
                    else
                    {
                        continue;
                    }
                }
            }

            // A scratch register live into the join blocks elision only when some use
            // reachable from the join actually consumes the barrier's value. Uses that
            // are themselves barrier plumbing (guard tests), or no use before a
            // redefinition / a call that does not read the register, are safe: native
            // liveness also counts call argument registers conservatively.
            var plumbingUseCache = new Dictionary<Register, bool>();
            bool LiveScratch(Register register)
            {
                if (register == tailFlagDest || register == reloadedGuardReg || !join.LiveIn.Contains(register)) return false;
                if (!plumbingUseCache.TryGetValue(register, out var plumbingOnly))
                    plumbingUseCache[register] = plumbingOnly = OnlyBarrierGuardTestUse(graph, join, register);
                return !plumbingOnly;
            }
            if (load is not { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory }
                || !SameAddress(prefetch, load) || !Registers(copy, Mnemonic.Mov, update, Register.RAX)
                || !VolatileScratch(update) || update == bit || (ptrReg == Register.None && update == word) || update == ptrReg
                || !Registers(instructions[retryIndex + 2], Mnemonic.Bts, update, bit)
                || exchange is not { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64, Op1Kind: OpKind.Register }
                || exchange.Op1Register != update || !SameAddress(prefetch, exchange)
                || retryBranch.Mnemonic != Mnemonic.Jne || retryBranch.NearBranchTarget != load.IP
                || LiveScratch(bit) || LiveScratch(word) || LiveScratch(update) || LiveScratch(Register.RAX)
                || (ptrReg != Register.None && LiveScratch(ptrReg))
                || (tableBaseInSetup != Register.None && LiveScratch(tableBaseInSetup))
                || (tempInSetup != Register.None && tempInSetup != bit && tempInSetup != word && tempInSetup != update
                    && tempInSetup != ptrReg && tempInSetup != tableBaseInSetup && tempInSetup != Register.RAX
                    && LiveScratch(tempInSetup))
                || genericTemps.Any(t => t != bit && t != word && t != update && t != ptrReg
                    && t != tableBaseInSetup && t != Register.RAX && LiveScratch(t))
                || !FlagsDieAtEntry(graph, join)
                || graph.Elided.Contains(cmpIndex) || graph.Elided.Contains(branchIndex)
                || Enumerable.Range(setup.Start, elideEnd - setup.Start).Any(graph.Elided.Contains))
            {
                var shapeOk = load is { Mnemonic: Mnemonic.Mov, Op0Register: Register.RAX, Op1Kind: OpKind.Memory }
                    && SameAddress(prefetch, load) && Registers(copy, Mnemonic.Mov, update, Register.RAX)
                    && VolatileScratch(update) && update != bit && (ptrReg != Register.None || update != word)
                    && update != ptrReg
                    && Registers(instructions[retryIndex + 2], Mnemonic.Bts, update, bit)
                    && exchange is { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory,
                        MemorySize: MemorySize.UInt64, Op1Kind: OpKind.Register }
                    && exchange.Op1Register == update && SameAddress(prefetch, exchange)
                    && retryBranch.Mnemonic == Mnemonic.Jne && retryBranch.NearBranchTarget == load.IP;
                var liveOk = !LiveScratch(bit) && !LiveScratch(word) && !LiveScratch(update)
                    && !LiveScratch(Register.RAX)
                    && (ptrReg == Register.None || !LiveScratch(ptrReg))
                    && (tableBaseInSetup == Register.None || !LiveScratch(tableBaseInSetup));
                if (shapeOk && !liveOk)
                {
                    if (LiveScratch(bit)) ShapeCounters.Hit("write-barrier-retry-live:bit");
                    if (LiveScratch(word)) ShapeCounters.Hit("write-barrier-retry-live:word");
                    if (LiveScratch(update)) ShapeCounters.Hit("write-barrier-retry-live:update");
                    if (LiveScratch(Register.RAX)) ShapeCounters.Hit("write-barrier-retry-live:rax");
                    if (ptrReg != Register.None && LiveScratch(ptrReg)) ShapeCounters.Hit("write-barrier-retry-live:ptr");
                    if (tableBaseInSetup != Register.None && LiveScratch(tableBaseInSetup))
                        ShapeCounters.Hit("write-barrier-retry-live:table");
                    foreach (var (label, register) in new[] { ("bit", bit), ("word", word), ("update", update) })
                    {
                        if (!LiveScratch(register)) continue;
                        var use = "none-in-join";
                        for (var i = join.Start; i < join.End; i++)
                        {
                            var candidate = instructions[i];
                            if (candidate.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                            {
                                use = "call";
                                break;
                            }
                            var info = new InstructionInfoFactory().GetInfo(candidate);
                            if (info.GetUsedRegisters().Any(u => u.Register.GetFullRegister() == register))
                            {
                                use = candidate.Mnemonic.ToString();
                                break;
                            }
                        }
                        ShapeCounters.Hit($"write-barrier-retry-live-use:{label}:{use}");
                    }
                }
                ShapeCounters.Hit(!shapeOk ? "write-barrier-decline:retry-shape"
                    : !liveOk ? "write-barrier-decline:retry-live-scratch"
                    : !FlagsDieAtEntry(graph, join) ? "write-barrier-decline:retry-flags-live"
                    : "write-barrier-decline:retry-elided-overlap");
                continue;
            }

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
            ShapeCounters.Hit("write-barrier-elided");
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

    /// <summary>Flag reload into any 32-bit scratch destination: <c>mov reg32, [flag]</c>.</summary>
    private static bool IsRipFlagReload(in Instruction ins, ulong flagAddr, out Register dest)
    {
        dest = Register.None;
        if (ins is not { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                MemorySize: MemorySize.UInt32, IsIPRelativeMemoryOperand: true, SegmentPrefix: Register.None }
            || ins.IPRelativeMemoryAddress != flagAddr || !ins.Op0Register.IsGPR32())
            return false;
        dest = ins.Op0Register.GetFullRegister();
        return WordScratch(dest);
    }

    /// <summary>
    /// True when no use of <paramref name="register"/> reachable from the join block
    /// before an unconditional redefinition consumes the barrier's value: reads are
    /// only write-barrier guard tests (<c>test reg,reg</c> / <c>cmp reg,0</c> followed
    /// by <c>je</c>, themselves plumbing), and calls either do not read the register
    /// (clobbering volatile scratch) or decline the proof. Any other read, a return
    /// of the register, or an unbounded walk declines.
    /// </summary>
    private static bool OnlyBarrierGuardTestUse(BlockGraph graph, NativeBlock join, Register register)
    {
        var result = OnlyBarrierGuardTestUseCore(graph, join, register, out var reason);
        if (!result)
            ShapeCounters.Hit($"write-barrier-plumbing-decline:{(VolatileScratch(register) ? "volatile" : register == Register.RAX ? "rax" : "nonvolatile")}:{reason}");
        return result;
    }

    private static bool OnlyBarrierGuardTestUseCore(BlockGraph graph, NativeBlock join, Register register,
        out string reason)
    {
        reason = "none";
        var factory = new InstructionInfoFactory();
        var visited = new HashSet<NativeBlock>();
        var pending = new Stack<NativeBlock>();
        pending.Push(join);
        while (pending.TryPop(out var block))
        {
            if (!visited.Add(block)) continue;
            if (visited.Count > 128) { reason = "budget"; return false; }
            var redefined = false;
            for (var i = block.Start; i < block.End && !redefined; i++)
            {
                if (graph.Elided.Contains(i)) continue;
                var ins = graph.Instructions[i];
                var isGuardTest = (ins is { Mnemonic: Mnemonic.Test, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                        && ins.Op0Register.GetFullRegister() == register && ins.Op1Register.GetFullRegister() == register
                    || ins is { Mnemonic: Mnemonic.Cmp, Op0Kind: OpKind.Register }
                        && ins.Op0Register.GetFullRegister() == register
                        && ins.Op1Kind is OpKind.Immediate8to32 or OpKind.Immediate32 && ins.GetImmediate(1) == 0)
                    && i + 1 < block.End && graph.Instructions[i + 1].Mnemonic == Mnemonic.Je;
                if (isGuardTest)
                {
                    continue;
                }
                if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                {
                    // A call whose argument registers are all unproven (unknown or
                    // indirect target) does not prove a read of this scratch register:
                    // the barrier setup already clobbered it on the fallthrough path
                    // while the guard path kept the field address, so no source value
                    // can flow through it to that call. A signature-proven read still
                    // declines.
                    var reads = graph.CallReads(ins);
                    if (reads.Length < 8 && reads.Contains(register)) { reason = "call-read"; return false; }
                    // A call that does not read the register clobbers volatile scratch;
                    // a nonvolatile register survives and the scan continues after it.
                    if (VolatileScratch(register) || register == Register.RAX) { redefined = true; break; }
                    continue;
                }
                if (ins.FlowControl == FlowControl.Return)
                {
                    // A return observes only the method's return registers (none for
                    // void / return-buffer / float shapes); flag scratch in RAX is
                    // dead at a void return even though liveness kept it for the
                    // guard test.
                    if (graph.ReturnRegs.Contains(register)) { reason = "return-reg"; return false; }
                    redefined = true;
                    break;
                }
                foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
                {
                    if (use.Register.GetFullRegister() != register) continue;
                    if (use.Access is OpAccess.Read or OpAccess.ReadWrite or OpAccess.CondRead or OpAccess.ReadCondWrite)
                        { reason = $"read:{ins.Mnemonic}"; return false; }
                    if (use.Access is OpAccess.Write
                        && ins.FlowControl == FlowControl.Next
                        && !ins.Mnemonic.ToString().StartsWith("Cmov", StringComparison.Ordinal))
                        redefined = true;
                }
            }
            if (!redefined)
                foreach (var successor in block.Successors)
                    pending.Push(successor);
        }
        return true;
    }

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
            if (next is { Mnemonic: Mnemonic.Add or Mnemonic.Sub, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && next.Op0Register == bit
                && (next.Mnemonic == Mnemonic.Add
                    ? next.GetImmediate(1) <= 0x10000
                    : unchecked((long)next.GetImmediate(1)) is < 0 and >= -0x10000))
            {
                disp = next.Mnemonic == Mnemonic.Add
                    ? next.GetImmediate(1)
                    : unchecked((ulong)unchecked((long)next.GetImmediate(1)));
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
        var min = Math.Max(guardStart, cmpIndex - 12);
        var storeReg = Register.None;
        var storeIdx = -1;
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if ((ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    MemoryIndex: Register.None, SegmentPrefix: Register.None,
                    Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.MemoryDisplacement64 == disp)
                // 16-byte struct store into static fields whose reference word is at disp.
                || (ins is { Mnemonic: Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu,
                        Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt128,
                        MemoryIndex: Register.None, SegmentPrefix: Register.None }
                    && disp >= ins.MemoryDisplacement64 && disp - ins.MemoryDisplacement64 is 0 or 8))
            {
                storeReg = ins.MemoryBase;
                storeIdx = i;
                break;
            }
        }
        if (storeReg == Register.None) { cursor = saved; return false; }

        var guardStaticIdx = -1;
        var guardTmp = Register.None;
        for (var i = storeIdx - 1; i >= Math.Max(guardStart, storeIdx - 12); i--)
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

        for (var i = guardStaticIdx - 1; i >= Math.Max(guardStart, guardStaticIdx - 12); i--)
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

    /// <summary>
    /// Array-element store address recomputed in the barrier setup:
    /// <c>movsxd idx, src; add idx, 4; lea bit, [arr + idx*8]</c> (element address =
    /// arr + 0x20 + src*8), with the card-table base lea interleaved at any point.
    /// Proof obligations: the guard block stored to <c>[arr + src*8 + 0x20]</c> (same
    /// array base register, same index source register, scale 8) before the guard
    /// compare, with no write to the array base or index source in between. Any other
    /// offset/scale/index declines.
    /// </summary>
    private static bool TryMatchArrayElementAddress(IReadOnlyList<Instruction> instructions, int setupEnd,
        int guardStart, int cmpIndex, int branchIndex, ref int cursor,
        Func<bool> tryConsumeTableBase, out Register bit)
    {
        bit = Register.None;
        var saved = cursor;
        if (cursor >= setupEnd) return false;
        var widen = instructions[cursor];
        Register idx;
        Register src;
        var adjusted = false;
        if (widen is { Mnemonic: Mnemonic.Movsxd, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && VolatileScratch(widen.Op0Register))
        {
            idx = widen.Op0Register;
            src = widen.Op1Register.GetFullRegister();
            cursor++;
            tryConsumeTableBase();
            if (cursor < setupEnd && instructions[cursor] is { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register,
                    Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 } add
                && add.Op0Register == idx && add.GetImmediate(1) == 4)
            {
                adjusted = true;
                cursor++;
                tryConsumeTableBase();
            }
        }
        else if (widen is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None, MemoryIndex: Register.None,
                MemoryDisplacement64: 4 }
            && VolatileScratch(widen.Op0Register) && widen.MemoryBase.IsGPR64()
            && widen.MemoryBase != widen.Op0Register)
        {
            // lea tmp, [src + 4]: index already widened in a nonvolatile register.
            idx = widen.Op0Register;
            src = widen.MemoryBase;
            adjusted = true;
            cursor++;
            tryConsumeTableBase();
        }
        else
        {
            return false;
        }
        if (cursor >= setupEnd) { cursor = saved; return false; }
        var lea = instructions[cursor];
        if (lea is not { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                IsIPRelativeMemoryOperand: false, SegmentPrefix: Register.None }
            || !VolatileScratch(lea.Op0Register) || lea.MemoryIndex != idx || lea.MemoryIndexScale != 8
            || !lea.MemoryBase.IsGPR64() || lea.MemoryBase == idx || lea.MemoryBase == lea.Op0Register
            || (adjusted ? lea.MemoryDisplacement64 != 0 : lea.MemoryDisplacement64 != 0x20))
        {
            cursor = saved;
            return false;
        }
        var leaBit = lea.Op0Register;
        var arr = lea.MemoryBase;
        cursor++;
        // Guard store: mov [arr + src*8 + 0x20], value before the compare, or the
        // precomputed byte-offset form mov [off + arr], value where off is proven
        // (src + 4) * 8 by its definition chain (see HasByteOffsetDefinition).
        var factory = new InstructionInfoFactory();
        for (var i = branchIndex - 1; i >= guardStart; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    SegmentPrefix: Register.None, Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.MemoryBase == arr && ins.MemoryIndex.GetFullRegister() == src
                && ins.MemoryIndexScale == 8 && ins.MemoryDisplacement64 == 0x20)
            {
                bit = leaBit;
                return true;
            }
            if (ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    SegmentPrefix: Register.None, MemoryIndexScale: 1, MemoryDisplacement64: 0,
                    Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ((ins.MemoryBase == arr && ins.MemoryIndex.IsGPR64() && ins.MemoryIndex != arr)
                    || (ins.MemoryIndex == arr && ins.MemoryBase.IsGPR64() && ins.MemoryBase != arr)))
            {
                var off = ins.MemoryBase == arr ? ins.MemoryIndex : ins.MemoryBase;
                if (HasByteOffsetDefinition(instructions, i, off, src, arr))
                {
                    bit = leaBit;
                    return true;
                }
            }
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall
                or FlowControl.ConditionalBranch)
            {
                // Type/bounds guards and helper calls between store and barrier
                // preserve the address identity only for nonvolatile registers.
                if (NonvolatileBase(arr) && NonvolatileBase(src)) continue;
                break;
            }
            if (ins.FlowControl != FlowControl.Next || WritesRegister(factory, ins, arr)
                || WritesRegister(factory, ins, src))
                break;
        }
        cursor = saved;
        return false;
    }

    /// <summary>
    /// True when <paramref name="off"/> is proven <c>(src + 4) * 8</c> at the store:
    /// a definition chain <c>movsxd off, src32; add off, 4; shl off, 3</c> (or the
    /// <c>lea off, [off*8]</c> / <c>lea off, [src*8 + 0x20]</c> spellings) within the
    /// preceding instructions, with no other write to <paramref name="off"/>,
    /// <paramref name="src"/> or <paramref name="arr"/> between the chain and the
    /// store. Calls may intervene only when every register they must preserve is
    /// nonvolatile; conditional branches are the throwing guards on the fallthrough
    /// path. Any other shape declines.
    /// </summary>
    internal static bool HasByteOffsetDefinition(IReadOnlyList<Instruction> instructions, int storeIndex,
        Register off, Register src, Register arr)
    {
        var factory = new InstructionInfoFactory();
        var stage = 0; // 0: need scale step, 1: need add-4, 2: need widen, 3: proven
        for (var i = storeIndex - 1; i >= Math.Max(0, storeIndex - 96) && stage < 3; i--)
        {
            var ins = instructions[i];
            if (stage == 0 && ins is { Mnemonic: Mnemonic.Shl, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8 }
                && ins.Op0Register == off && ins.GetImmediate(1) == 3)
            {
                stage = 1;
                continue;
            }
            if (stage == 0 && ins is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    SegmentPrefix: Register.None, IsIPRelativeMemoryOperand: false }
                && ins.Op0Register == off && ins.MemoryBase == Register.None
                && ins.MemoryIndex == off && ins.MemoryIndexScale == 8 && ins.MemoryDisplacement64 == 0)
            {
                stage = 1;
                continue;
            }
            if (stage == 0 && ins is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, Op1Kind: OpKind.Memory,
                    SegmentPrefix: Register.None, IsIPRelativeMemoryOperand: false }
                && ins.Op0Register == off && ins.MemoryBase == Register.None
                && ins.MemoryIndex.GetFullRegister() == src && ins.MemoryIndexScale == 8
                && ins.MemoryDisplacement64 == 0x20)
            {
                stage = 3;
                break;
            }
            if (stage == 1 && ins is { Mnemonic: Mnemonic.Add, Op0Kind: OpKind.Register,
                    Op1Kind: OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                && ins.Op0Register == off && ins.GetImmediate(1) == 4)
            {
                stage = 2;
                continue;
            }
            if (stage == 2 && ins is { Mnemonic: Mnemonic.Movsxd, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
                && ins.Op0Register == off && ins.Op1Register.GetFullRegister() == src)
            {
                stage = 3;
                break;
            }
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (NonvolatileBase(off) && NonvolatileBase(src) && NonvolatileBase(arr)) continue;
                return false;
            }
            if (ins.FlowControl == FlowControl.ConditionalBranch) continue;
            if (ins.FlowControl != FlowControl.Next) return false;
            if (WritesRegister(factory, ins, off) || WritesRegister(factory, ins, src)
                || WritesRegister(factory, ins, arr))
                return false;
        }
        return stage == 3;
    }


    /// <summary>Affine address form: register coefficients plus a displacement.</summary>
    private sealed class AddressForm
    {
        // Coefficient keys are register names, or load atoms
        // "load[<address form>]" for a value loaded from a proven cell
        // (for example a static-fields pointer loaded from klass+0xB8).
        public Dictionary<string, long> Coefficients { get; } = [];
        public long Displacement { get; set; }

        public static AddressForm RegisterValue(Register register)
        {
            var form = new AddressForm();
            form.Coefficients[register.GetFullRegister().ToString()] = 1;
            return form;
        }

        public static AddressForm LoadValue(AddressForm cell)
        {
            var form = new AddressForm();
            form.Coefficients[$"load[{cell.Key()}]"] = 1;
            return form;
        }

        public string Key() =>
            string.Join("+", Coefficients.OrderBy(pair => pair.Key, StringComparer.Ordinal)
                .Select(pair => $"{pair.Key}*{pair.Value}")) + $"|{Displacement}";

        public bool Mentions(Register register) =>
            Coefficients.Keys.Any(key => key == register.ToString()
                || key.Contains($" {register} ", StringComparison.Ordinal)
                || key.Contains($"[{register} ", StringComparison.Ordinal)
                || key.Contains($" {register}*", StringComparison.Ordinal)
                || key.Contains($"[{register}*", StringComparison.Ordinal)
                || key.Contains($"+{register}*", StringComparison.Ordinal));

        public AddressForm Clone()
        {
            var form = new AddressForm { Displacement = Displacement };
            foreach (var (register, coefficient) in Coefficients) form.Coefficients[register] = coefficient;
            return form;
        }

        public void Add(AddressForm other, long scale)
        {
            Displacement += other.Displacement * scale;
            foreach (var (register, coefficient) in other.Coefficients)
            {
                var total = Coefficients.GetValueOrDefault(register) + coefficient * scale;
                if (total == 0) Coefficients.Remove(register);
                else Coefficients[register] = total;
            }
        }

        public void Scale(long factor)
        {
            Displacement *= factor;
            foreach (var register in Coefficients.Keys.ToList())
                Coefficients[register] *= factor;
        }

        public bool EqualsForm(AddressForm other) =>
            Displacement == other.Displacement
            && Coefficients.Count == other.Coefficients.Count
            && Coefficients.All(pair => other.Coefficients.GetValueOrDefault(pair.Key) == pair.Value);
    }

    /// <summary>
    /// Generic barrier address proof: the setup computes the stored-to address
    /// through a short affine sequence (lea/mov/movsxd/movzx/add/sub/shl/inc/dec,
    /// card-table base lea interleaved), and the last store in the guard block
    /// has exactly the same coefficient map and displacement. No coefficient
    /// register may be written, and no call may intervene, between that store
    /// and the guard branch; setup writes only the bit register and named
    /// temporaries, which the caller live-checks at the join. A memory load in
    /// the sequence, a different store address, or a shared (predecessor) store
    /// declines to the existing named variants' residue.
    /// </summary>

    /// <summary>
    /// Affine forms of registers as written inside the guard block, plus the
    /// expanded address form of each store in it. A form is invalidated when
    /// any register it mentions is written or a call intervenes, so a recorded
    /// form is exact at its point in the block.
    /// </summary>
    private static (Dictionary<Register, AddressForm> Forms, Dictionary<int, AddressForm> StoreForms)
        ComputeGuardForms(BlockGraph graph, NativeBlock guardBlock,
            IReadOnlyList<Instruction> instructions, int guardStart, int branchIndex)
    {
        // Address registers are often computed in a single-predecessor chain
        // before the guard block; forms along that exact path are as proven
        // as forms inside the guard. Store forms are recorded only for the
        // guard block itself.
        var sequence = new List<int>();
        var chain = new List<NativeBlock>();
        var current = guardBlock;
        while (current.Predecessors.Count == 1 && chain.Count < 4)
        {
            current = current.Predecessors[0];
            if (chain.Contains(current) || current == guardBlock) break;
            chain.Add(current);
        }
        chain.Reverse();
        foreach (var block in chain)
            for (var i = block.Start; i < block.End; i++) sequence.Add(i);
        for (var i = guardStart; i < branchIndex; i++) sequence.Add(i);
        var forms = new Dictionary<Register, AddressForm>();
        var storeForms = new Dictionary<int, AddressForm>();
        var factory = new InstructionInfoFactory();
        AddressForm FormOf(Register register) =>
            forms.TryGetValue(register.GetFullRegister(), out var form)
                ? form.Clone()
                : AddressForm.RegisterValue(register);
        void Invalidate(Register written)
        {
            forms.Remove(written);
            foreach (var stale in forms.Where(pair => pair.Value.Mentions(written))
                         .Select(pair => pair.Key).ToList())
                forms.Remove(stale);
        }

        foreach (var i in sequence)
        {
            var ins = instructions[i];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                forms.Clear();
                continue;
            }
            if (ins.Op0Kind == OpKind.Memory && ins.SegmentPrefix == Register.None
                && ins.Mnemonic is Mnemonic.Mov or Mnemonic.Cmpxchg or Mnemonic.Movups
                    or Mnemonic.Movaps or Mnemonic.Movdqu)
            {
                var storeForm = new AddressForm();
                if (ins.IsIPRelativeMemoryOperand)
                {
                    storeForm.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                }
                else
                {
                    if (ins.MemoryBase != Register.None) storeForm.Add(FormOf(ins.MemoryBase), 1);
                    if (ins.MemoryIndex != Register.None) storeForm.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                    storeForm.Displacement += unchecked((long)ins.MemoryDisplacement64);
                }
                if (i >= guardStart) storeForms[i] = storeForm;
                if (ins.Mnemonic == Mnemonic.Cmpxchg) Invalidate(Register.RAX);
                continue;
            }
            AddressForm? form = null;
            Register dst = Register.None;
            if (ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR64())
            {
                dst = ins.Op0Register;
                switch (ins.Mnemonic)
                {
                    case Mnemonic.Lea when ins.Op1Kind == OpKind.Memory && ins.SegmentPrefix == Register.None:
                        form = new AddressForm();
                        if (ins.IsIPRelativeMemoryOperand)
                            form.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                        else
                        {
                            if (ins.MemoryBase != Register.None) form.Add(FormOf(ins.MemoryBase), 1);
                            if (ins.MemoryIndex != Register.None) form.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                            form.Displacement += unchecked((long)ins.MemoryDisplacement64);
                        }
                        break;
                    case Mnemonic.Mov when ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR64():
                        form = FormOf(ins.Op1Register);
                        break;
                    case Mnemonic.Mov when ins.Op1Kind == OpKind.Memory && ins.SegmentPrefix == Register.None
                        && ins.MemorySize == MemorySize.UInt64:
                    {
                        var cell = new AddressForm();
                        if (ins.IsIPRelativeMemoryOperand)
                            cell.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                        else
                        {
                            if (ins.MemoryBase != Register.None) cell.Add(FormOf(ins.MemoryBase), 1);
                            if (ins.MemoryIndex != Register.None) cell.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                            cell.Displacement += unchecked((long)ins.MemoryDisplacement64);
                        }
                        form = AddressForm.LoadValue(cell);
                        break;
                    }
                    case Mnemonic.Mov when ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64:
                        form = new AddressForm { Displacement = unchecked((long)ins.GetImmediate(1)) };
                        break;
                    case Mnemonic.Movsxd or Mnemonic.Movzx when ins.Op1Kind == OpKind.Register:
                        form = AddressForm.RegisterValue(ins.Op1Register);
                        break;
                    case Mnemonic.Add or Mnemonic.Sub when ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR64():
                        form = FormOf(dst);
                        form.Add(FormOf(ins.Op1Register), ins.Mnemonic == Mnemonic.Add ? 1 : -1);
                        break;
                    case Mnemonic.Add or Mnemonic.Sub
                        when ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64:
                        form = FormOf(dst);
                        form.Displacement += (ins.Mnemonic == Mnemonic.Add ? 1 : -1)
                            * unchecked((long)ins.GetImmediate(1));
                        break;
                    case Mnemonic.Shl when ins.Op1Kind == OpKind.Immediate8 && ins.GetImmediate(1) <= 4:
                        form = FormOf(dst);
                        form.Scale(1L << (int)ins.GetImmediate(1));
                        break;
                    case Mnemonic.Inc:
                        form = FormOf(dst);
                        form.Displacement++;
                        break;
                    case Mnemonic.Dec:
                        form = FormOf(dst);
                        form.Displacement--;
                        break;
                }
            }
            foreach (var use in factory.GetInfo(ins).GetUsedRegisters())
            {
                if (use.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite
                    or OpAccess.ReadCondWrite)
                    Invalidate(use.Register.GetFullRegister());
            }
            if (form is not null && form.Coefficients.Count <= 3 && dst != Register.None)
                forms[dst] = form;
        }
        return (forms, storeForms);
    }


    /// <summary>
    /// Expands register coefficients through their unique affine definitions
    /// (copy, lea, add, widen, load) resolved backwards across predecessors.
    /// Every predecessor path must agree on the same form; a call clobbering
    /// a volatile register, an unknown definition, or disagreeing paths keep
    /// the register as its own coefficient. Bounded depth and block budget.
    /// </summary>
    private static AddressForm ExpandForm(BlockGraph graph, NativeBlock block, int limit, AddressForm form)
    {
        var expanded = new AddressForm { Displacement = form.Displacement };
        foreach (var (key, coefficient) in form.Coefficients)
        {
            if (Enum.TryParse<Register>(key, out var register)
                && ResolveRegisterForm(graph, block, limit, register, depth: 0,
                    new Dictionary<(NativeBlock, int, Register), AddressForm?>()) is { } resolved
                && resolved.Key() != form.Key())
                expanded.Add(resolved, coefficient);
            else
                expanded.Coefficients[key] = expanded.Coefficients.GetValueOrDefault(key) + coefficient;
        }
        return expanded;
    }

    private static AddressForm? ResolveRegisterForm(BlockGraph graph, NativeBlock block, int limit,
        Register register, int depth,
        Dictionary<(NativeBlock, int, Register), AddressForm?> cache)
    {
        if (depth > 5 || register is Register.RSP or Register.RBP)
        {
            ShapeCounters.Hit($"barrier-definition-failure:{(depth > 5 ? "depth" : "frame-register")}");
            return null;
        }
        var cacheKey = (block, limit, register);
        if (cache.TryGetValue(cacheKey, out var cached)) return cached;
        cache[cacheKey] = null;
        var factory = new InstructionInfoFactory();
        AddressForm? result = null;
        var end = Math.Min(limit, block.End);
        for (var i = end - 1; i >= block.Start; i--)
        {
            var ins = graph.Instructions[i];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                if (VolatileScratch(register) || register == Register.RAX)
                {
                    ShapeCounters.Hit("barrier-definition-failure:call-clobber");
                    break;
                }
                continue;
            }
            if (!WritesRegister(factory, ins, register)) continue;
            result = AffineDefinitionForm(graph, block, i, ins, register, depth, cache);
            cache[cacheKey] = result;
            return result;
        }
        if (block.Predecessors.Count == 0 || depth >= 5)
        {
            ShapeCounters.Hit(
                $"barrier-definition-failure:{(depth >= 5 ? "depth" : "no-definition")}");
            return null;
        }
        AddressForm? agreed = null;
        foreach (var predecessor in block.Predecessors)
        {
            var form = ResolveRegisterForm(graph, predecessor, predecessor.End, register, depth + 1, cache);
            if (form is null)
            {
                ShapeCounters.Hit("barrier-definition-failure:predecessor-missing");
                ShapeCounters.Hit(
                    $"barrier-predecessor:missing:preds{Math.Min(block.Predecessors.Count, 6)}"
                    + $":agreed={(agreed is null ? "none" : agreed.Coefficients.Count == 0 ? "const" : "affine")}"
                    + $":depth{depth}");
                return null;
            }
            if (agreed is null) agreed = form;
            else if (agreed.Key() != form.Key())
            {
                ShapeCounters.Hit("barrier-definition-failure:predecessor-disagree");
                ShapeCounters.Hit(
                    $"barrier-predecessor:disagree:preds{Math.Min(block.Predecessors.Count, 6)}"
                    + $":dispdelta{(agreed.Displacement == form.Displacement ? "same" : "diff")}"
                    + $":coeffs{agreed.Coefficients.Count}/{form.Coefficients.Count}:depth{depth}");
                return null;
            }
        }
        cache[cacheKey] = agreed;
        return agreed;
    }

    private static AddressForm? AffineDefinitionForm(BlockGraph graph, NativeBlock block, int index,
        Instruction ins, Register register, int depth,
        Dictionary<(NativeBlock, int, Register), AddressForm?> cache)
    {
        if (ins.Op0Kind != OpKind.Register || ins.Op0Register.GetFullRegister() != register
            || !ins.Op0Register.IsGPR64())
        {
            ShapeCounters.Hit($"barrier-definition-failure:non-register-write:{ins.Mnemonic}");
            return null;
        }
        if (ins.Mnemonic == Mnemonic.Mov && ins.Op1Kind == OpKind.Memory
            && ins.MemoryBase is Register.RSP or Register.RBP)
            ShapeCounters.Hit("barrier-definition-failure:stack-slot-load");
        AddressForm FormOf(Register source) =>
            ResolveRegisterForm(graph, block, index, source.GetFullRegister(), depth + 1, cache)
            ?? AddressForm.RegisterValue(source);
        switch (ins.Mnemonic)
        {
            case Mnemonic.Lea when ins.Op1Kind == OpKind.Memory && ins.SegmentPrefix == Register.None:
            {
                var form = new AddressForm();
                if (ins.IsIPRelativeMemoryOperand)
                    form.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                else
                {
                    if (ins.MemoryBase != Register.None) form.Add(FormOf(ins.MemoryBase), 1);
                    if (ins.MemoryIndex != Register.None) form.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                    form.Displacement += unchecked((long)ins.MemoryDisplacement64);
                }
                return form.Coefficients.Count <= 3 ? form : null;
            }
            case Mnemonic.Mov when ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR64():
                return FormOf(ins.Op1Register);
            case Mnemonic.Mov when ins.Op1Kind == OpKind.Memory && ins.SegmentPrefix == Register.None
                && ins.MemorySize == MemorySize.UInt64:
            {
                var cell = new AddressForm();
                if (ins.IsIPRelativeMemoryOperand)
                    cell.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                else
                {
                    if (ins.MemoryBase != Register.None) cell.Add(FormOf(ins.MemoryBase), 1);
                    if (ins.MemoryIndex != Register.None) cell.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                    cell.Displacement += unchecked((long)ins.MemoryDisplacement64);
                }
                return AddressForm.LoadValue(cell);
            }
            case Mnemonic.Mov when ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64:
                return new AddressForm { Displacement = unchecked((long)ins.GetImmediate(1)) };
            case Mnemonic.Movsxd or Mnemonic.Movzx when ins.Op1Kind == OpKind.Register:
                return AddressForm.RegisterValue(ins.Op1Register);
            case Mnemonic.Add or Mnemonic.Sub when ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR64():
            {
                var form = FormOf(register);
                form.Add(FormOf(ins.Op1Register), ins.Mnemonic == Mnemonic.Add ? 1 : -1);
                return form;
            }
            case Mnemonic.Add or Mnemonic.Sub
                when ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64:
            {
                var form = FormOf(register);
                form.Displacement += (ins.Mnemonic == Mnemonic.Add ? 1 : -1)
                    * unchecked((long)ins.GetImmediate(1));
                return form;
            }
            case Mnemonic.Shl when ins.Op1Kind == OpKind.Immediate8 && ins.GetImmediate(1) <= 4:
            {
                var form = FormOf(register);
                form.Scale(1L << (int)ins.GetImmediate(1));
                return form;
            }
            case Mnemonic.Inc:
            {
                var form = FormOf(register);
                form.Displacement++;
                return form;
            }
            case Mnemonic.Dec:
            {
                var form = FormOf(register);
                form.Displacement--;
                return form;
            }
            default:
                ShapeCounters.Hit($"barrier-definition-failure:unknown-definition:{ins.Mnemonic}");
                return null;
        }
    }

    private static bool TryMatchGenericAddress(
        BlockGraph graph, NativeBlock guardBlock,
        IReadOnlyList<Instruction> instructions, int setupEnd, int guardStart, int cmpIndex, int branchIndex,
        ref int cursor, Func<bool> tryConsumeTableBase, out Register bit, out List<Register> temps)
    {
        bit = Register.None;
        temps = [];
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_BARRIER_GENERIC_ADDRESS") == "1") return false;
        var saved = cursor;
        var forms = new Dictionary<Register, AddressForm>();
        var (guardForms, storeForms) = ComputeGuardForms(graph, guardBlock, instructions, guardStart, branchIndex);
        AddressForm FormOf(Register register) =>
            forms.TryGetValue(register.GetFullRegister(), out var form)
                ? form.Clone()
                : guardForms.TryGetValue(register.GetFullRegister(), out var guardForm)
                    ? guardForm.Clone()
                    : AddressForm.RegisterValue(register);

        var steps = 0;
        var setupSequence = new List<string>();
        while (cursor < setupEnd && steps++ < 8)
        {
            var ins = instructions[cursor];
            if (ins is { Mnemonic: Mnemonic.Shr, Op0Kind: OpKind.Register, Op1Kind: OpKind.Immediate8 }
                && ins.GetImmediate(1) == 12 && ins.Op0Register.IsGPR64()
                && ins.Op0Register is not (Register.RSP or Register.RBP))
            {
                bit = ins.Op0Register;
                break;
            }
            if (ins is { Mnemonic: Mnemonic.Lea, Op0Kind: OpKind.Register, IsIPRelativeMemoryOperand: true })
            {
                var beforeTable = cursor;
                if (tryConsumeTableBase()) continue;
                cursor = beforeTable;
            }
            if (ins.Op0Kind != OpKind.Register || !ins.Op0Register.IsGPR64()
                || ins.Op0Register is Register.RSP or Register.RBP)
            {
                ShapeCounters.Hit($"write-barrier-generic-decline:setup-shape:{ins.Mnemonic}");
                cursor = saved;
                return false;
            }
            var dst = ins.Op0Register;
            AddressForm? form = null;
            switch (ins.Mnemonic)
            {
                case Mnemonic.Lea when ins.Op1Kind == OpKind.Memory && ins.SegmentPrefix == Register.None:
                {
                    form = new AddressForm();
                    if (ins.IsIPRelativeMemoryOperand)
                    {
                        form.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                    }
                    else
                    {
                        if (ins.MemoryBase != Register.None) form.Add(FormOf(ins.MemoryBase), 1);
                        if (ins.MemoryIndex != Register.None) form.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                        form.Displacement += unchecked((long)ins.MemoryDisplacement64);
                    }
                    break;
                }
                case Mnemonic.Mov when ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR64():
                    form = FormOf(ins.Op1Register);
                    break;
                case Mnemonic.Mov when ins.Op1Kind == OpKind.Memory && ins.SegmentPrefix == Register.None
                    && ins.MemorySize == MemorySize.UInt64:
                {
                    var cell = new AddressForm();
                    if (ins.IsIPRelativeMemoryOperand)
                        cell.Displacement = unchecked((long)ins.IPRelativeMemoryAddress);
                    else
                    {
                        if (ins.MemoryBase != Register.None) cell.Add(FormOf(ins.MemoryBase), 1);
                        if (ins.MemoryIndex != Register.None) cell.Add(FormOf(ins.MemoryIndex), ins.MemoryIndexScale);
                        cell.Displacement += unchecked((long)ins.MemoryDisplacement64);
                    }
                    form = AddressForm.LoadValue(cell);
                    break;
                }
                case Mnemonic.Mov when ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64:
                    form = new AddressForm { Displacement = unchecked((long)ins.GetImmediate(1)) };
                    break;
                case Mnemonic.Movsxd or Mnemonic.Movzx when ins.Op1Kind == OpKind.Register:
                    form = AddressForm.RegisterValue(ins.Op1Register);
                    break;
                case Mnemonic.Add or Mnemonic.Sub when ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR64():
                    form = FormOf(dst);
                    form.Add(FormOf(ins.Op1Register), ins.Mnemonic == Mnemonic.Add ? 1 : -1);
                    break;
                case Mnemonic.Add or Mnemonic.Sub
                    when ins.Op1Kind is OpKind.Immediate8to64 or OpKind.Immediate32to64:
                    form = FormOf(dst);
                    form.Displacement += (ins.Mnemonic == Mnemonic.Add ? 1 : -1)
                        * unchecked((long)ins.GetImmediate(1));
                    break;
                case Mnemonic.Shl when ins.Op1Kind == OpKind.Immediate8 && ins.GetImmediate(1) <= 4:
                    form = FormOf(dst);
                    form.Scale(1L << (int)ins.GetImmediate(1));
                    break;
                case Mnemonic.Inc:
                    form = FormOf(dst);
                    form.Displacement++;
                    break;
                case Mnemonic.Dec:
                    form = FormOf(dst);
                    form.Displacement--;
                    break;
            }
            if (form is null || form.Coefficients.Count > 3)
            {
                ShapeCounters.Hit($"write-barrier-generic-decline:setup-shape:{ins.Mnemonic}:{ins.Op1Kind}");
                if (ins is { Mnemonic: Mnemonic.Mov, Op1Kind: OpKind.Memory })
                    ShapeCounters.Hit(ins.IsIPRelativeMemoryOperand
                        ? "write-barrier-generic-load:rip"
                        : $"write-barrier-generic-load:base{(ins.MemoryBase != Register.None ? "yes" : "no")}:index{(ins.MemoryIndex != Register.None ? "yes" : "no")}:disp{(ins.MemoryDisplacement64 is >= 0 and <= 256 ? ins.MemoryDisplacement64.ToString() : "other")}");
                cursor = saved;
                return false;
            }
            setupSequence.Add(ins.Mnemonic.ToString());
            forms[dst] = form;
            foreach (var stale in guardForms.Where(pair => pair.Value.Mentions(dst))
                         .Select(pair => pair.Key).ToList())
                guardForms.Remove(stale);
            if (!temps.Contains(dst)) temps.Add(dst);
            cursor++;
            tryConsumeTableBase();
        }
        if (bit == Register.None)
        {
            ShapeCounters.Hit("write-barrier-generic-decline:no-shr12");
            cursor = saved;
            return false;
        }
        var bitForm = ExpandForm(graph, guardBlock, branchIndex, FormOf(bit));
        if (bitForm.Coefficients.Count == 0)
        {
            ShapeCounters.Hit("write-barrier-generic-decline:constant-address");
            cursor = saved;
            return false;
        }

        // The last store in the guard block must be the barriered reference
        // store at exactly the computed address.
        var factory = new InstructionInfoFactory();
        for (var i = branchIndex - 1; i >= guardStart; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                ShapeCounters.Hit("write-barrier-generic-decline:call-after-store");
                cursor = saved;
                return false;
            }
            var isStore = ins.Op0Kind == OpKind.Memory && ins.SegmentPrefix == Register.None
                && (ins is { Mnemonic: Mnemonic.Mov, MemorySize: MemorySize.UInt64 }
                    || ins is { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, MemorySize: MemorySize.UInt64 }
                    || ins is { Mnemonic: Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu,
                        MemorySize: MemorySize.UInt128 });
            if (!isStore)
            {
                if (bitForm.Coefficients.Keys.Any(key =>
                        Enum.TryParse<Register>(key, out var register)
                        && WritesRegister(factory, ins, register)))
                {
                    ShapeCounters.Hit("write-barrier-generic-decline:coefficient-written");
                    cursor = saved;
                    return false;
                }
                continue;
            }
            var storeForm = ExpandForm(graph, guardBlock, i, storeForms.TryGetValue(i, out var recorded)
                ? recorded
                : new AddressForm { Displacement = unchecked((long)ins.IPRelativeMemoryAddress) });
            var matches = bitForm.EqualsForm(storeForm)
                || ins.MemorySize == MemorySize.UInt128
                    && bitForm.Coefficients.Count == storeForm.Coefficients.Count
                    && bitForm.Coefficients.All(pair =>
                        storeForm.Coefficients.GetValueOrDefault(pair.Key) == pair.Value)
                    && bitForm.Displacement - storeForm.Displacement is 0 or 8;
            if (!matches)
            {
                var sameCoefficients = bitForm.Coefficients.Count == storeForm.Coefficients.Count
                    && bitForm.Coefficients.All(pair =>
                        storeForm.Coefficients.GetValueOrDefault(pair.Key) == pair.Value);
                var delta = bitForm.Displacement - storeForm.Displacement;
                ShapeCounters.Hit(sameCoefficients
                    ? $"write-barrier-generic-mismatch:disp-delta:{(delta is >= -256 and <= 256 ? delta.ToString() : "far")}"
                    : $"write-barrier-generic-mismatch:coefficients:bit{bitForm.Coefficients.Count}:store{storeForm.Coefficients.Count}");
                if (!sameCoefficients)
                {
                    var shared = bitForm.Coefficients.Keys.Count(storeForm.Coefficients.ContainsKey);
                    var sharedEqual = bitForm.Coefficients.Count(pair =>
                        storeForm.Coefficients.GetValueOrDefault(pair.Key) == pair.Value);
                    ShapeCounters.Hit($"write-barrier-generic-mismatch:shared{shared}:shared-equal{sharedEqual}:disp-delta:{(delta is >= -256 and <= 256 ? delta.ToString() : "far")}");
                    var bitCoeffs = string.Join(",", bitForm.Coefficients.Values.OrderBy(v => v));
                    var storeCoeffs = string.Join(",", storeForm.Coefficients.Values.OrderBy(v => v));
                    ShapeCounters.Hit($"write-barrier-generic-mismatch-shape:setup={string.Join("-", setupSequence)}:bitcoeff={bitCoeffs}:storecoeff={storeCoeffs}:bitdisp={bitForm.Displacement}:storedisp={storeForm.Displacement}");
                    static string KeyKind(string key) => key.StartsWith("load[", StringComparison.Ordinal)
                        ? key.Contains("RSP") || key.Contains("RBP") ? "slot-load" : "load"
                        : "reg";
                    ShapeCounters.Hit($"write-barrier-generic-mismatch-keys:bit={string.Join(",", bitForm.Coefficients.Keys.Select(KeyKind).Order())}:store={string.Join(",", storeForm.Coefficients.Keys.Select(KeyKind).Order())}");
                }
                cursor = saved;
                return false;
            }
            if (bitForm.Coefficients.Keys.Any(key => key.StartsWith("load[", StringComparison.Ordinal)
                    && key[5..^1] == storeForm.Key()))
            {
                ShapeCounters.Hit("write-barrier-generic-decline:load-cell-store");
                cursor = saved;
                return false;
            }
            ShapeCounters.Hit(bitForm.Coefficients.Keys.Any(key =>
                    key.StartsWith("load[", StringComparison.Ordinal))
                ? "write-barrier-generic-address:matched-load"
                : "write-barrier-generic-address:matched");
            return true;
        }
        ShapeCounters.Hit("write-barrier-generic-decline:no-guard-store");
        cursor = saved;
        return false;
    }

    private static bool HasMatchingGuardStore(IReadOnlyList<Instruction> instructions, int blockStart, int cmpIndex, int branchIndex, Instruction address)
        => address.SegmentPrefix == Register.None && HasMatchingGuardStore(instructions, blockStart, cmpIndex,
            branchIndex, address.MemoryBase, address.MemoryIndex, address.MemoryIndexScale, address.MemoryDisplacement64,
            allowBaseCopy: true);

    private static bool HasMatchingIncomingGuardStores(BlockGraph graph, NativeBlock guard, in Instruction address)
    {
        if (graph.HasUnresolvedIndirectBranch || guard.Predecessors.Count < 1 || address.SegmentPrefix != Register.None
            || address.MemoryIndex != Register.None || !address.MemoryBase.IsGPR64()
            || address.MemoryBase is Register.RSP or Register.RBP)
            return false;

        var factory = new InstructionInfoFactory();
        // Nothing in the guard block before the branch may write the address
        // base (or clobber it through a call when it is volatile): the incoming
        // store proof is about the same base value reaching the guard.
        for (var index = guard.Start; index < guard.End; index++)
        {
            var ins = graph.Instructions[index];
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall) return false;
            if (WritesRegister(factory, ins, address.MemoryBase)) return false;
        }
        var pending = new Stack<NativeBlock>();
        var visited = new HashSet<NativeBlock>();
        pending.Push(guard);
        var instructionsLeft = 96;
        while (pending.TryPop(out var block))
        {
            if (!visited.Add(block)) continue;
            var matched = false;
            for (var index = block == guard ? block.Start - 1 : block.End - 1; index >= block.Start; index--)
            {
                if (--instructionsLeft < 0 || graph.Elided.Contains(index)) return false;
                var ins = graph.Instructions[index];
                if ((ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                        SegmentPrefix: Register.None, MemoryIndex: Register.None,
                        Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                    && ins.MemoryBase == address.MemoryBase && ins.MemoryDisplacement64 == address.MemoryDisplacement64)
                    || (ins is { Mnemonic: Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu,
                            Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt128,
                            SegmentPrefix: Register.None, MemoryIndex: Register.None }
                        && ins.MemoryBase == address.MemoryBase
                        && address.MemoryDisplacement64 >= ins.MemoryDisplacement64
                        && address.MemoryDisplacement64 - ins.MemoryDisplacement64 is 0 or 8))
                {
                    matched = true;
                    break;
                }
                if (ins.FlowControl is not (FlowControl.Next or FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
                    || WritesRegister(factory, ins, address.MemoryBase))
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
        // The store may sit anywhere earlier in the guard block, with address/flag
        // computation interleaved; the scan still declines on any flow change
        // (a call could rewrite the field through an alias) or write to the
        // address base/index between store and guard, so the address the setup
        // computes is the address that was stored to.
        var min = blockStart;
        var factory = new InstructionInfoFactory();
        for (var i = branchIndex - 1; i >= min; i--)
        {
            if (i == cmpIndex) continue;
            var ins = instructions[i];
            var isStore = ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory, MemorySize: MemorySize.UInt64,
                    SegmentPrefix: Register.None, Op1Kind: OpKind.Register or OpKind.Immediate8to64 or OpKind.Immediate32to64 }
                // An Interlocked compare-exchange is the reference store being barriered.
                || ins is { Mnemonic: Mnemonic.Cmpxchg, HasLockPrefix: true, Op0Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt64, SegmentPrefix: Register.None, Op1Kind: OpKind.Register }
                // A 16-byte struct store whose second word is the reference field.
                || ins is { Mnemonic: Mnemonic.Movups or Mnemonic.Movaps or Mnemonic.Movdqu, Op0Kind: OpKind.Memory,
                    MemorySize: MemorySize.UInt128, SegmentPrefix: Register.None }
                    && memoryIndex == Register.None && displacement >= ins.MemoryDisplacement64
                    && displacement - ins.MemoryDisplacement64 is 0 or 8;
            if (isStore
                && ins.MemoryIndex == memoryIndex && ins.MemoryIndexScale == scale
                && (ins.MemoryDisplacement64 == displacement
                    || ins.MemorySize == MemorySize.UInt128)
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
