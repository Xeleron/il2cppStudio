using System.Globalization;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm32;

public sealed partial class Arm32Lifter
{
    private static bool TryEmitWithEh(
        EmitContext ctx,
        CilMethodBody body,
        Translator tr,
        IReadOnlyList<Arm32Insn> insns,
        List<Block> blocks,
        Dictionary<Block, int> blockToIdx,
        List<Block> normalOrder,
        Arm32EhRecovery.EhPlan plan)
    {
        var tryStartIdx = plan.TryStartBlockIdx;
        var finallyIdx = plan.FinallyBlockIdx;
        if (tryStartIdx < 0 || finallyIdx <= tryStartIdx || finallyIdx >= blocks.Count)
            return false;

        var preTryBlocks = normalOrder.Where(b => blockToIdx[b] < tryStartIdx).ToList();
        var tryBlocks = normalOrder.Where(b =>
        {
            var idx = blockToIdx[b];
            return idx >= tryStartIdx && idx < finallyIdx
                && !plan.LandingPadBlocks.Contains(idx) && !plan.CatchDispatchBlocks.Contains(idx) && !plan.RethrowBlocks.Contains(idx);
        }).ToList();
        if (tryBlocks.Count == 0) return false;

        // Determine finally body vs post-finally continuation
        var hasDistinctFinally = plan.PostFinallyBlockIdx > finallyIdx && plan.PostFinallyBlockIdx < blocks.Count;
        var finallyBlocks = new List<Block>();
        var postBlocks = new List<Block>();
        if (hasDistinctFinally)
        {
            foreach (var b in normalOrder)
            {
                var idx = blockToIdx[b];
                if (idx >= finallyIdx && idx < plan.PostFinallyBlockIdx && !plan.RethrowBlocks.Contains(idx)
                    && !plan.LandingPadBlocks.Contains(idx) && !plan.CatchDispatchBlocks.Contains(idx))
                    finallyBlocks.Add(b);
                else if (idx >= plan.PostFinallyBlockIdx && !plan.RethrowBlocks.Contains(idx)
                    && !plan.LandingPadBlocks.Contains(idx) && !plan.CatchDispatchBlocks.Contains(idx))
                    postBlocks.Add(b);
            }
            if (finallyBlocks.Count == 0 || postBlocks.Count == 0)
                hasDistinctFinally = false;
        }
        if (!hasDistinctFinally)
        {
            if (plan.Catches.Count == 0) return false;
            postBlocks = normalOrder.Where(b =>
            {
                var idx = blockToIdx[b];
                return idx >= finallyIdx && !plan.RethrowBlocks.Contains(idx)
                    && !plan.LandingPadBlocks.Contains(idx) && !plan.CatchDispatchBlocks.Contains(idx);
            }).ToList();
            if (postBlocks.Count == 0) return false;
        }

        // Collect catch handler block sets (exclusive of finally & post & landing pads)
        var catchBlockSets = new List<(Arm32EhRecovery.CatchClause Clause, List<Block> Blocks)>();
        var allCatchOwned = new HashSet<int>();
        foreach (var cc in plan.Catches)
        {
            if ((uint)cc.EntryBlockIdx >= (uint)blocks.Count) continue;
            var entry = blocks[cc.EntryBlockIdx];
            var subList = new List<Block>();
            var seen = new HashSet<Block> { entry };
            var q = new Queue<Block>();
            q.Enqueue(entry);
            while (q.Count > 0)
            {
                var cur = q.Dequeue();
                var ci = blockToIdx[cur];
                if (ci >= finallyIdx || plan.LandingPadBlocks.Contains(ci) || plan.CatchDispatchBlocks.Contains(ci) || plan.RethrowBlocks.Contains(ci))
                    continue;
                subList.Add(cur);
                allCatchOwned.Add(ci);
                foreach (var s in cur.Successors)
                    if (seen.Add(s)) q.Enqueue(s);
            }
            subList.Sort((a, b2) => a.Start.CompareTo(b2.Start));
            if (subList.Count > 0)
                catchBlockSets.Add((cc, subList));
        }

        if (catchBlockSets.Count == 0 && !hasDistinctFinally)
            return false;

        // Pre-try blocks
        var preTrySet = preTryBlocks.ToHashSet();
        var trySet = tryBlocks.ToHashSet();
        var postSet = postBlocks.ToHashSet();
        var postEntryLabel = new CilInstructionLabel();

        for (var bi = 0; bi < preTryBlocks.Count; bi++)
        {
            var b = preTryBlocks[bi];
            b.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
            tr.EnterBlock(b, isEntry: b == blocks[0]);
            tr.TranslateBlock(ctx, insns, b, bi + 1 < preTryBlocks.Count ? preTryBlocks[bi + 1] : tryBlocks[0], preTrySet);
        }

        // Try region
        var tryStartLabel = new CilInstructionLabel();
        var tryEndLabel = new CilInstructionLabel();
        var tryStartEmitted = false;

        foreach (var tb in tryBlocks)
        {
            tb.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
            if (!tryStartEmitted)
            {
                tryStartLabel.Instruction = tb.Label.Instruction;
                tryStartEmitted = true;
            }
            tr.EnterBlock(tb, isEntry: tb == blocks[0] && preTryBlocks.Count == 0);
            if (tb.IsTrap)
            {
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                continue;
            }
            tr.TranslateBlock(ctx, insns, tb, null, trySet,
                leaveTarget: postEntryLabel,
                leaveWhenBranchTo: succ => blockToIdx[succ] >= finallyIdx);
        }
        if (ctx.IL.Count == 0 || ctx.IL[^1].OpCode.Code is not (CilCode.Leave or CilCode.Throw or CilCode.Ret))
            ctx.IL.Add(CilOpCodes.Leave, postEntryLabel);

        // Catch handlers
        var handlers = new List<CilExceptionHandler>();
        foreach (var (clause, cBlocks) in catchBlockSets)
        {
            var cStartLabel = new CilInstructionLabel();
            var cEndLabel = new CilInstructionLabel();
            var cSet = cBlocks.ToHashSet();

            var firstCatchIns = ctx.IL.Add(CilOpCodes.Nop);
            cStartLabel.Instruction = firstCatchIns;
            if (handlers.Count == 0)
                tryEndLabel.Instruction = firstCatchIns;

            // Bind CLR caught exception into the C++ caught-ex local slot (`fp + clause.CaughtExSlotOffset`)
            tr.BindCaughtException(ctx, clause.CaughtExSlotOffset, clause.ExceptionType);

            for (var ci = 0; ci < cBlocks.Count; ci++)
            {
                var cb = cBlocks[ci];
                cb.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                if (ci == 0)
                    tr.SeedEmptyEntry(cb);
                else
                    tr.EnterBlock(cb, isEntry: false);
                tr.TranslateBlock(ctx, insns, cb, null, cSet,
                    leaveTarget: postEntryLabel,
                    leaveWhenBranchTo: succ => blockToIdx[succ] >= finallyIdx);
            }
            if (ctx.IL[^1].OpCode.Code is not (CilCode.Leave or CilCode.Throw or CilCode.Ret))
                ctx.IL.Add(CilOpCodes.Leave, postEntryLabel);

            var nextHolder = ctx.IL.Add(CilOpCodes.Nop);
            cEndLabel.Instruction = nextHolder;
            handlers.Add(new CilExceptionHandler
            {
                HandlerType = CilExceptionHandlerType.Exception,
                TryStart = tryStartLabel,
                TryEnd = tryEndLabel,
                HandlerStart = cStartLabel,
                HandlerEnd = cEndLabel,
                ExceptionType = (clause.ExceptionType ?? ctx.Module.CorLibTypeFactory.Object).ToTypeDefOrRef(),
            });
        }

        // Outer Finally handler (or continuation when no finally body)
        if (hasDistinctFinally)
        {
            var finStartLabel = new CilInstructionLabel();
            var finEndLabel = new CilInstructionLabel();
            var finEntryIns = ctx.IL.Add(CilOpCodes.Nop);
            finStartLabel.Instruction = finEntryIns;
            if (handlers.Count == 0)
                tryEndLabel.Instruction = finEntryIns;

            var finSet = finallyBlocks.ToHashSet();
            for (var fi = 0; fi < finallyBlocks.Count; fi++)
            {
                var fb = finallyBlocks[fi];
                fb.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                tr.EnterBlock(fb, isEntry: false);
                // Translate finally block but stop right before the C++ exit-code check branch (`cmp r0, #exitNorm`)
                var stopIdx = FindFinallyExitCheckStart(insns, fb.Start, fb.End, plan.ExitNormalValue);
                if (stopIdx >= 0)
                {
                    var subBlock = new Block(fb.Start, fb.Va) { End = stopIdx };
                    tr.TranslateBlockStatementsOnly(ctx, insns, subBlock);
                    break;
                }
                tr.TranslateBlock(ctx, insns, fb, fi + 1 < finallyBlocks.Count ? finallyBlocks[fi + 1] : null, finSet);
            }
            ctx.IL.Add(CilOpCodes.Endfinally);
            var afterFinIns = ctx.IL.Add(CilOpCodes.Nop);
            finEndLabel.Instruction = afterFinIns;
            postEntryLabel.Instruction = afterFinIns;

            handlers.Add(new CilExceptionHandler
            {
                HandlerType = CilExceptionHandlerType.Finally,
                TryStart = tryStartLabel,
                TryEnd = finStartLabel,
                HandlerStart = finStartLabel,
                HandlerEnd = finEndLabel,
            });
        }
        else
        {
            postEntryLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        }

        // Post-finally blocks
        for (var pi = 0; pi < postBlocks.Count; pi++)
        {
            var pb = postBlocks[pi];
            pb.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
            tr.EnterBlock(pb, isEntry: false);
            tr.TranslateBlock(ctx, insns, pb, pi + 1 < postBlocks.Count ? postBlocks[pi + 1] : null, postSet);
        }

        foreach (var h in handlers)
            body.ExceptionHandlers.Add(h);
        return true;
    }

    private static int FindFinallyExitCheckStart(IReadOnlyList<Arm32Insn> insns, int start, int end, long? normalVal)
    {
        if (normalVal is not { } nv) return -1;
        for (var i = start; i + 1 < end; i++)
        {
            if (insns[i].Mnemonic == "cmp" && Translator.TryParseLastImmPublic(insns[i].Operands, out var cv) && cv == nv
                && insns[i + 1].Mnemonic is "bne" or "beq")
            {
                // Back up one instruction if it just loaded the exit-code slot `[fp, #-off]` into r0
                if (i > start && insns[i - 1].Mnemonic == "ldr" && insns[i - 1].Operands.StartsWith("r0,", StringComparison.OrdinalIgnoreCase))
                    return i - 1;
                return i;
            }
        }
        return -1;
    }

    private static IReadOnlyList<Arm32Insn> TrimLiteralPoolAfterReturn(IReadOnlyList<Arm32Insn> insns, ulong funcStart, ulong funcEnd)
    {
        ulong maxBranchTarget = 0;
        var lastTerm = -1;
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (TryBranchTarget(ins, out _, out var target) && target >= funcStart && target < funcEnd && target > maxBranchTarget)
                maxBranchTarget = target;
            if ((IsReturn(ins) || (TryBranchTarget(ins, out var c, out var bt) && c is null && (bt < funcStart || bt >= funcEnd)))
                && ins.Address >= maxBranchTarget)
                lastTerm = i;
        }
        return lastTerm >= 0 && lastTerm + 1 < insns.Count ? [.. insns.Take(lastTerm + 1)] : insns;
    }

    private static (Dictionary<uint, MetadataUsage> Usages, HashSet<uint> InitFlags) ScanV16InitBlock(
        IReadOnlyList<Arm32Insn> insns, bool isThumb, NativeSymbolizer sym, Arm32HelperClassifier helpers)
    {
        var usages = new Dictionary<uint, MetadataUsage>();
        var flags = new HashSet<uint>();
        var rdr = sym.Registration.Reader;
        var regs = new Dictionary<string, (uint? Const, MetadataUsage? Usage)>(StringComparer.OrdinalIgnoreCase);
        var slots = new Dictionary<long, (uint? Const, MetadataUsage? Usage)>();
        var spDelta = 0L;

        ulong PcVal(ulong addr) => isThumb ? ((addr + 4) & ~3UL) : (addr + 8);

        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            var baseMnem = ins.Mnemonic;
            if (baseMnem.Length >= 5 && !Translator.IsNonCondMnemonic(baseMnem))
            {
                var tail = baseMnem[^2..];
                if (tail is "eq" or "ne" or "lt" or "le" or "gt" or "ge" or "hi" or "ls" or "hs" or "cs" or "lo" or "cc" or "mi" or "pl" or "vs" or "vc")
                    baseMnem = baseMnem[..^2];
            }
            if (baseMnem is "movs" or "adds" or "subs") baseMnem = baseMnem[..^1];

            if (baseMnem is "push" or "pop")
            {
                var delta = Math.Max(4, ins.Operands.Split(',').Length * 4);
                spDelta += baseMnem == "push" ? delta : -delta;
                continue;
            }
            if (baseMnem is "bl" or "blx")
            {
                if (Translator.TryParseImmPublic(ins.Operands, out var targetL))
                {
                    var kind = helpers.Classify(unchecked((ulong)targetL));
                    if (kind is Arm32HelperKind.V16MethodInfo or Arm32HelperKind.V16TypeInfo or Arm32HelperKind.V16StringLiteral or Arm32HelperKind.V16Il2CppType
                        && regs.TryGetValue("r0", out var arg) && arg.Const is { } c)
                    {
                        MetadataUsage? u = kind switch
                        {
                            Arm32HelperKind.V16MethodInfo when sym.Registration.TryResolveV16EncodedMethodIndex(c, out var mk, out var tidx)
                                => new MetadataUsage(0, mk, tidx),
                            Arm32HelperKind.V16TypeInfo when (int)c >= 0 && (int)c < sym.Registration.TypeCount
                                => new MetadataUsage(0, MetadataUsageKind.TypeInfo, (int)c),
                            Arm32HelperKind.V16Il2CppType when (int)c >= 0 && (int)c < sym.Registration.TypeCount
                                => new MetadataUsage(0, MetadataUsageKind.Il2CppType, (int)c),
                            Arm32HelperKind.V16StringLiteral when (int)c >= 0 && (int)c < sym.Metadata.StringLiterals.Length
                                => new MetadataUsage(0, MetadataUsageKind.StringLiteral, (int)c),
                            _ => null,
                        };
                        regs["r0"] = (null, u);
                        continue;
                    }
                    if (kind == Arm32HelperKind.V16FieldInfo && regs.TryGetValue("r0", out var tdArg) && tdArg.Const is { } tdIdx
                        && regs.TryGetValue("r1", out var fldArg) && fldArg.Const is { } relIdx
                        && tdIdx < (uint)sym.Metadata.TypeDefinitions.Length)
                    {
                        var td = sym.Metadata.TypeDefinitions[tdIdx];
                        if (relIdx < td.FieldCount)
                        {
                            var absFieldIdx = td.FieldStart + (int)relIdx;
                            // Encoded directly using FieldInfo kind with absFieldIdx
                            regs["r0"] = (null, new MetadataUsage(0, MetadataUsageKind.FieldInfo, absFieldIdx | int.MinValue));
                            continue;
                        }
                    }
                }
                regs.Remove("r0"); regs.Remove("r1"); regs.Remove("r2"); regs.Remove("r3"); regs.Remove("r12");
                continue;
            }

            var ops = Translator.SplitArgsPublic(ins.Operands);
            switch (baseMnem)
            {
                case "mov" or "movw" when ops.Length == 2:
                    if (ops[0] != "sp")
                    {
                        if (Translator.TryParseImmPublic(ops[1], out var imm))
                            regs[ops[0]] = (unchecked((uint)imm), null);
                        else if (regs.TryGetValue(ops[1], out var srcV))
                            regs[ops[0]] = srcV;
                        else
                            regs.Remove(ops[0]);
                    }
                    break;
                case "movt" when ops.Length == 2:
                    if (Translator.TryParseImmPublic(ops[1], out var hi))
                    {
                        var lo = regs.TryGetValue(ops[0], out var pv) && pv.Const is { } lc ? lc & 0xFFFFu : 0u;
                        regs[ops[0]] = ((unchecked((uint)hi) << 16) | lo, null);
                    }
                    break;
                case "add" when ops.Length == 3:
                    if (ops[0] == "sp" && ops[1] == "sp" && Translator.TryParseImmPublic(ops[2], out var adjAdd))
                        spDelta -= adjAdd;
                    else if (ops[1] == "pc" && regs.TryGetValue(ops[2], out var pcr) && pcr.Const is { } off)
                        regs[ops[0]] = (unchecked((uint)((long)PcVal(ins.Address) + unchecked((int)off))), null);
                    else if (regs.TryGetValue(ops[1], out var l) && l.Const is { } lc)
                    {
                        var rConst = Translator.TryParseImmPublic(ops[2], out var ri) ? unchecked((uint)ri)
                            : regs.TryGetValue(ops[2], out var rv) && rv.Const is { } rcv ? rcv : (uint?)null;
                        if (rConst is { } rc) regs[ops[0]] = (unchecked(lc + rc), null);
                        else regs.Remove(ops[0]);
                    }
                    else
                        regs.Remove(ops[0]);
                    break;
                case "sub" when ops.Length == 3:
                    if (ops[0] == "sp" && ops[1] == "sp" && Translator.TryParseImmPublic(ops[2], out var adjSub))
                        spDelta += adjSub;
                    else if (ops[0] != "sp")
                        regs.Remove(ops[0]);
                    break;
                case "ldr" or "ldrb" when ops.Length >= 2:
                {
                    Translator.ParseMemPublic(string.Join(", ", ops[1..]), out var bReg, out var iReg, out var disp);
                    if (bReg == "pc")
                    {
                        if (iReg is not null && regs.TryGetValue(iReg, out var ir) && ir.Const is { } iv) disp = unchecked((int)iv);
                        var targetVa = unchecked((uint)((long)PcVal(ins.Address) + disp));
                        regs[ops[0]] = rdr.IsMapped(targetVa) ? (rdr.ReadU32(targetVa), null) : (null, null);
                    }
                    else if (bReg == "sp")
                    {
                        regs[ops[0]] = slots.TryGetValue(disp - spDelta, out var sv) ? sv : (null, null);
                    }
                    else if (regs.TryGetValue(bReg, out var bv) && bv.Const is { } bAddr)
                    {
                        var idxVal = iReg is null ? 0u : (regs.TryGetValue(iReg, out var iv) && iv.Const is { } ic ? ic : 0u);
                        if (iReg is null || regs.GetValueOrDefault(iReg).Const is not null)
                        {
                            var addr = unchecked((uint)(bAddr + idxVal + disp));
                            regs[ops[0]] = rdr.IsMapped(addr) && baseMnem == "ldr" ? (rdr.ReadU32(addr), null) : (null, null);
                        }
                        else
                        {
                            regs.Remove(ops[0]);
                        }
                    }
                    else
                    {
                        regs.Remove(ops[0]);
                    }
                    break;
                }
                case "str" or "strb" when ops.Length >= 2:
                {
                    Translator.ParseMemPublic(string.Join(", ", ops[1..]), out var bReg, out var iReg, out var disp);
                    var val = regs.GetValueOrDefault(ops[0]);
                    if (bReg == "sp")
                    {
                        slots[disp - spDelta] = val;
                    }
                    else if (iReg is null && regs.TryGetValue(bReg, out var bv) && bv.Const is { } bAddr)
                    {
                        var addr = unchecked((uint)(bAddr + disp));
                        if (baseMnem == "str" && val.Usage is { } usage && rdr.IsWritableData(addr))
                            usages[addr] = usage;
                        else if (baseMnem == "strb" && val.Const == 1u && rdr.IsWritableData(addr))
                            flags.Add(addr);
                    }
                    break;
                }
            }
        }
        return (usages, flags);
    }

    private static HashSet<int> FindElidedNullChecks(IReadOnlyList<Arm32Insn> insns, NativeSymbolizer sym, Arm32HelperClassifier classifier)
    {
        var elided = new HashSet<int>();
        for (var i = 0; i + 2 < insns.Count; i++)
        {
            if (!TryBranchTarget(insns[i], out var cond, out var target) || cond is null)
                continue;
            // 1-call NullCheck skip (`b<cond> +8; bl NullCheck/Raise`)
            if (target == insns[i + 2].Address
                && insns[i + 1].Mnemonic is "bl" or "blx"
                && TryParseHexOrDec(insns[i + 1].Operands, out var blTarget)
                && sym.Map.SymbolAt(blTarget) is null
                && classifier.Classify(blTarget) is Arm32HelperKind.NullCheck or Arm32HelperKind.RaiseException)
            {
                elided.Add(i);
                elided.Add(i + 1);
                continue;
            }
            // 2-call BoundsCheck skip (`blo/bhi/bhs/blt +12; bl GetIndexOutOfRangeException; bl Exception::Raise`)
            if (i + 3 < insns.Count && target == insns[i + 3].Address
                && insns[i + 1].Mnemonic is "bl" or "blx" && insns[i + 2].Mnemonic is "bl" or "blx"
                && TryParseHexOrDec(insns[i + 1].Operands, out var bl1) && TryParseHexOrDec(insns[i + 2].Operands, out var bl2)
                && sym.Map.SymbolAt(bl1) is null && sym.Map.SymbolAt(bl2) is null
                && classifier.Classify(bl1) == Arm32HelperKind.IndexOutOfRange
                && classifier.Classify(bl2) == Arm32HelperKind.RaiseException)
            {
                elided.Add(i);
                elided.Add(i + 1);
                elided.Add(i + 2);
            }
        }
        return elided;
    }

    private static List<Block> BuildBlocks(IReadOnlyList<Arm32Insn> insns, NativeSymbolizer sym, Arm32HelperClassifier classifier)
    {
        var idxAt = new Dictionary<ulong, int>(insns.Count);
        for (var i = 0; i < insns.Count; i++) idxAt[insns[i].Address] = i;

        int GuardSkipSpan(int i)
        {
            if (i + 2 >= insns.Count || !TryBranchTarget(insns[i], out var c, out var t) || c is null) return 0;
            if (t == insns[i + 2].Address && insns[i + 1].Mnemonic is "bl" or "blx"
                && TryParseHexOrDec(insns[i + 1].Operands, out var blTarget) && sym.Map.SymbolAt(blTarget) is null
                && classifier.Classify(blTarget) is Arm32HelperKind.NullCheck or Arm32HelperKind.RaiseException)
                return 1;
            if (i + 3 < insns.Count && t == insns[i + 3].Address
                && insns[i + 1].Mnemonic is "bl" or "blx" && insns[i + 2].Mnemonic is "bl" or "blx"
                && TryParseHexOrDec(insns[i + 1].Operands, out var bl1) && TryParseHexOrDec(insns[i + 2].Operands, out var bl2)
                && sym.Map.SymbolAt(bl1) is null && sym.Map.SymbolAt(bl2) is null
                && classifier.Classify(bl1) == Arm32HelperKind.IndexOutOfRange
                && classifier.Classify(bl2) == Arm32HelperKind.RaiseException)
                return 2;
            return 0;
        }

        bool IsTrapAt(ulong target)
        {
            if (!idxAt.TryGetValue(target, out var i)) return false;
            var hasBl = false;
            for (var k = i; k < Math.Min(insns.Count, i + 3); k++)
            {
                var mn = insns[k].Mnemonic;
                if (mn == "bx" || (mn == "pop" && insns[k].Operands.Contains("pc"))) return false;
                if (mn is "bl" or "blx")
                {
                    if (TryParseHexOrDec(insns[k].Operands, out var bt) && sym.Map.SymbolAt(bt) is not null) return false;
                    hasBl = true;
                    continue;
                }
                if (hasBl && mn == "b") return false;
            }
            return hasBl && i >= insns.Count - 3;
        }

        var leaders = new SortedSet<int> { 0 };
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i];
            if (IsReturn(ins)) { if (i + 1 < insns.Count) leaders.Add(i + 1); continue; }
            var skip = GuardSkipSpan(i);
            if (skip > 0) { i += skip; continue; }
            if (TryBranchTarget(ins, out var cond, out var target))
            {
                if (cond is null && i + 1 < insns.Count && target == insns[i + 1].Address)
                    continue;
                if (cond is null)
                {
                    if (idxAt.TryGetValue(target, out var ti)) leaders.Add(ti);
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                }
                else if (!IsTrapAt(target) && idxAt.TryGetValue(target, out var ci))
                {
                    leaders.Add(ci);
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                }
            }
        }

        var list = leaders.ToList();
        var blocks = new List<Block>(list.Count);
        var byVa = new Dictionary<ulong, Block>(list.Count);
        for (var n = 0; n < list.Count; n++)
        {
            var b = new Block(list[n], insns[list[n]].Address) { End = n + 1 < list.Count ? list[n + 1] : insns.Count };
            blocks.Add(b);
            byVa[b.Va] = b;
        }

        for (var bi = 0; bi < blocks.Count; bi++)
        {
            var b = blocks[bi];
            if (b.End - b.Start <= 2 && IsTrapAt(b.Va) && b != blocks[0]) { b.IsTrap = true; continue; }
            var last = insns[b.End - 1];
            if (IsReturn(last)) continue;
            if (TryBranchTarget(last, out var cond, out var target))
            {
                if (cond is null)
                {
                    if (byVa.TryGetValue(target, out var tb) && !tb.IsTrap) b.Successors.Add(tb);
                    continue;
                }
                if (byVa.TryGetValue(target, out var cb) && !cb.IsTrap && !IsTrapAt(target)) b.Successors.Add(cb);
                if (bi + 1 < blocks.Count && !blocks[bi + 1].IsTrap) b.Successors.Add(blocks[bi + 1]);
                continue;
            }
            if (bi + 1 < blocks.Count && !blocks[bi + 1].IsTrap) b.Successors.Add(blocks[bi + 1]);
        }

        foreach (var b in blocks)
            foreach (var s in b.Successors.Distinct())
                s.Predecessors.Add(b);
        return blocks;
    }

    private static List<Block> TopologicalOrder(List<Block> blocks)
    {
        var seen = new HashSet<Block>();
        var q = new Queue<Block>();
        seen.Add(blocks[0]);
        q.Enqueue(blocks[0]);
        while (q.Count > 0)
        {
            var c = q.Dequeue();
            foreach (var s in c.Successors) if (!s.IsTrap && seen.Add(s)) q.Enqueue(s);
        }
        return [.. blocks.Where(seen.Contains)];
    }

    private static bool IsReturn(in Arm32Insn ins) =>
        ins.Mnemonic == "bx" && ins.Operands.Trim().Equals("lr", StringComparison.OrdinalIgnoreCase)
        || (ins.Mnemonic.StartsWith("pop", StringComparison.Ordinal) || ins.Mnemonic.StartsWith("ldm", StringComparison.Ordinal))
           && ins.Operands.Contains("pc", StringComparison.OrdinalIgnoreCase);

    private static bool TryBranchTarget(in Arm32Insn ins, out string? cond, out ulong target)
    {
        cond = null; target = 0;
        var m = ins.Mnemonic;
        if (m is "cbz" or "cbnz")
        {
            cond = m;
            var comma = ins.Operands.LastIndexOf(',');
            return comma > 0 && TryParseHexOrDec(ins.Operands.AsSpan(comma + 1), out target);
        }
        if (m == "b") return TryParseHexOrDec(ins.Operands, out target);
        if (m.Length == 3 && m[0] == 'b' && m is not ("bic" or "bfc" or "bfi" or "blx"))
        {
            cond = m[1..];
            return TryParseHexOrDec(ins.Operands, out target);
        }
        return false;
    }

    private static bool TryParseHexOrDec(ReadOnlySpan<char> span, out ulong value)
    {
        span = span.Trim();
        if (span.StartsWith("#")) span = span[1..].Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            return ulong.TryParse(span[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out value);
        return ulong.TryParse(span, NumberStyles.Integer, CultureInfo.InvariantCulture, out value);
    }

}
