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

/// <summary>
/// AAPCS32 (ARMv7 / Thumb-2) native method lifter using the pure-C# ARM32 decoder, lifting directly into
/// shared Unified IR expressions and CIL method bodies for Android armeabi-v7a.
/// </summary>
public sealed class Arm32Lifter(NativeSymbolizer sym, StubAssemblyBuilder stubs, Arm32Disassembler disasm,
    IDiagnosticSink sink, Runtime.RuntimeHelperMap? helpers = null) : IMethodLifter
{
    /// <summary>What the current NZCV flags were computed from. Only the conditions each source
    /// determines exactly are modeled; the rest become visible residue.</summary>
    internal enum Arm32FlagKind { Unknown, Compare, ResultSignZero, FloatCompare }

    /// <summary>
    /// The exact condition a flag source determines, or visible residue for a condition it does not
    /// determine (overflow vs/vc and sign mi/pl after a compare, carry/overflow conditions after an
    /// arithmetic/logical result, any condition on unknown flags). Never a substituted comparison.
    /// </summary>
    internal static Expr Arm32Condition(Arm32FlagKind kind, Expr? left, Expr? right, string cond)
    {
        if (cond == "al") return new ConstExpr(1, ValueKind.I4);
        if (kind == Arm32FlagKind.Unknown || left is null)
            return new NativeExpr($"arm32_cond_{cond}", ValueKind.I4);
        var r = right ?? new ConstExpr(0, left.Kind == ValueKind.R8 ? ValueKind.R8 : left.Kind == ValueKind.R4 ? ValueKind.R4 : ValueKind.I4);
        Expr Residue() => new NativeExpr($"arm32_cond_{cond}", ValueKind.I4);
        switch (kind)
        {
            case Arm32FlagKind.ResultSignZero:
            {
                var zero = new ConstExpr(0, ValueKind.I4);
                return cond switch
                {
                    "eq" => new CompareExpr(Condition.Eq, left, zero),
                    "ne" => new CompareExpr(Condition.Ne, left, zero),
                    "mi" => new CompareExpr(Condition.Lt, left, zero),
                    "pl" => new CompareExpr(Condition.Ge, left, zero),
                    _ => Residue(),
                };
            }
            case Arm32FlagKind.FloatCompare:
                // After a float compare NZCV is 0110 (equal), 1000 (less), 0010 (greater) or
                // 0011 (unordered), so several conditions include the unordered outcome.
                return cond switch
                {
                    "eq" => new CompareExpr(Condition.Eq, left, r),
                    "ne" => new CompareExpr(Condition.Ne, left, r),
                    "lt" => new CompareExpr(Condition.LtUn, left, r),
                    "mi" or "lo" or "cc" => new CompareExpr(Condition.Lt, left, r),
                    "le" => new CompareExpr(Condition.LeOrUnordered, left, r),
                    "ls" => new CompareExpr(Condition.Le, left, r),
                    "gt" => new CompareExpr(Condition.Gt, left, r),
                    "hi" => new CompareExpr(Condition.GtUn, left, r),
                    "ge" => new CompareExpr(Condition.Ge, left, r),
                    "pl" or "hs" or "cs" => new CompareExpr(Condition.GeOrUnordered, left, r),
                    "vs" => new CompareExpr(Condition.Unordered, left, r),
                    "vc" => new CompareExpr(Condition.Ordered, left, r),
                    _ => Residue(),
                };
            default: // Compare: signed/unsigned order is exact; N (mi/pl) and V (vs/vc) are not the order.
                return cond switch
                {
                    "eq" => new CompareExpr(Condition.Eq, left, r),
                    "ne" => new CompareExpr(Condition.Ne, left, r),
                    "lt" => new CompareExpr(Condition.Lt, left, r),
                    "le" => new CompareExpr(Condition.Le, left, r),
                    "ls" => new CompareExpr(Condition.LeUn, left, r),
                    "gt" => new CompareExpr(Condition.Gt, left, r),
                    "ge" => new CompareExpr(Condition.Ge, left, r),
                    "hi" => new CompareExpr(Condition.GtUn, left, r),
                    "lo" or "cc" => new CompareExpr(Condition.LtUn, left, r),
                    "hs" or "cs" => new CompareExpr(Condition.GeUn, left, r),
                    _ => Residue(),
                };
        }
    }

    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);

    private sealed class Block(int start, ulong va)
    {
        public int Start { get; } = start;
        public int End { get; set; }
        public ulong Va { get; } = va;
        public CilInstructionLabel Label { get; } = new();
        public List<Block> Successors { get; } = [];
        public List<Block> Predecessors { get; } = [];
        public bool IsTrap { get; set; }
    }

    public LiftResult Lift(int methodIndex)
    {
        ArgumentLocations.Abi = NativeAbi.Win32;
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image");
        var stub = stubs.GetModule(image);
        var method = stubs.GetMethodDef(methodIndex);
        var va = sym.Map.GetMethodVa(methodIndex);
        var donorSpec = -1;
        if (va == 0 && method is not null && !method.IsAbstract && sym.Map.TryGetGenericDonor(methodIndex, out var donorVa, out var specIdx))
        {
            va = donorVa;
            donorSpec = specIdx;
        }
        if (method is null || va == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");

        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip - sym.Registration.Reader.ImageBase, MethodName = sym.MethodName(methodIndex) };
        try
        {
            var (start, end) = sym.Map.GetFunctionBounds(va, 0x10000);
            var code = sym.Registration.Reader.Slice(start, (int)Math.Min(end - start, 0x10000UL));
            var insns = disasm.DisassembleInstructions(code, start, out var isThumb, out var decodedBytes);
            if (isThumb)
                insns = TrimLiteralPoolAfterReturn(insns, start, end);
            if (insns.Count == 0 && code.Length >= 2)
            {
                var off = Math.Min(decodedBytes, code.Length);
                var rawHex = Convert.ToHexString(code.Slice(off, Math.Min(8, code.Length - off)));
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed,
                    $"ARMv7/Thumb decode stopped at RVA 0x{start + (ulong)off - sym.Registration.Reader.ImageBase:X} (offset +0x{off:X}): raw bytes [{rawHex}]",
                    loc(start + (ulong)off));
            }
            if (insns.Count == 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "empty function");

            var helperResolver = new Arm32HelperClassifier(sym.Registration.Reader, disasm);
            var (v16Usages, v16InitFlags) = md.Version.Major < 19
                ? ScanV16InitBlock(insns, isThumb, sym, helperResolver)
                : (new Dictionary<uint, MetadataUsage>(), new HashSet<uint>());

            var blocks = BuildBlocks(insns, sym, helperResolver);
            var blockToIdx = new Dictionary<Block, int>(blocks.Count);
            for (var i = 0; i < blocks.Count; i++) blockToIdx[blocks[i]] = i;

            var analyzerInput = blocks
                .Select(b => (b.Start, b.End, b.Va, (IReadOnlyList<int>)[.. b.Successors.Select(s => blockToIdx[s])]))
                .ToList();
            var frameAnalyzer = Arm32FrameAnalyzer.Analyze(insns, analyzerInput, ins =>
                TryBranchTarget(ins, out var bc, out var bt) ? (true, bc, bt) : (false, null, 0UL));

            var order = TopologicalOrder(blocks);
            var reachableSet = order.Select(b => blockToIdx[b]).ToHashSet();

            var elidedInsns = FindElidedNullChecks(insns, sym, helperResolver);
            var body = new CilMethodBody { InitializeLocals = true };
            var notes = new List<string>();
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics) { Log = notes.Add };
            var mem = new MemoryResolver(md, sym.Model, sym.Registration, sym.Names, stubs, stub.Module, _typeIndex, pointerSize: 4, hasTypeObjectField: sym.HasTypeObjectField);
            var shape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, methodIndex, -1);

            var ehPlan = Arm32EhRecovery.TryAnalyze(insns, analyzerInput, reachableSet, helperResolver, sym, stubs, stub.Module, v16Usages, isThumb);

            var funcEnd = Math.Max(insns[^1].Address + (ulong)insns[^1].Size, end);
            var tr = new Translator(sym, stubs, stub.Module, method, shape, mem, body, helpers, helperResolver,
                v16Usages, v16InitFlags, frameAnalyzer, isThumb, elidedInsns, notes, start, funcEnd);

            if (ehPlan is not null && TryEmitWithEh(ctx, body, tr, insns, blocks, blockToIdx, order, ehPlan))
            {
                // Structured EH emitted cleanly
            }
            else
            {
                var emitted = order.ToHashSet();
                for (var bi = 0; bi < order.Count; bi++)
                {
                    var b = order[bi];
                    b.Label.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    tr.EnterBlock(b, isEntry: b == blocks[0]);
                    if (b.IsTrap)
                    {
                        ctx.IL.Add(CilOpCodes.Ldnull);
                        ctx.IL.Add(CilOpCodes.Throw);
                        continue;
                    }
                    tr.TranslateBlock(ctx, insns, b, bi + 1 < order.Count ? order[bi + 1] : null, emitted);
                }
            }

            if (body.Instructions.Count == 0 || body.Instructions[^1].OpCode.Code is not (CilCode.Ret or CilCode.Throw or CilCode.Br or CilCode.Leave or CilCode.Endfinally))
                tr.EmitDefaultReturn(ctx);

            body.Instructions.OptimizeMacros();
            if (donorSpec >= 0)
                GenericBodyReparameterizer.Apply(body, stub.Module, sym.Registration, stubs, donorSpec);
            method.CilMethodBody = body;
            stub.MarkLifted(methodIndex);
            return new LiftResult(methodIndex, true, insns.Count, body.Instructions.Count, tr.Unsupported, tr.Unresolved, tr.Elided, null)
            { Notes = notes, Ledger = Provenance.LedgerBuilder.FromCounts(null, insns.Count, tr.Unsupported, tr.Unresolved, tr.Elided) };
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"ARMv7 lifting failed: {ex.Message}", loc(va), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
    }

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

    // ------------------------------------------------------------------ Specialized ARMv7 IR expressions

    private sealed class Pair64Expr(Expr low, Expr high) : Expr
    {
        public Expr Low => low;
        public Expr High => high;
        public override ValueKind Kind => ValueKind.I8;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, low, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            EmitAs(ctx, high, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
            ctx.IL.Add(CilOpCodes.Shl);
            ctx.IL.Add(CilOpCodes.Or);
        }
        public override string Describe() => $"(({high.Describe()} << 32) | {low.Describe()})";
    }

    private sealed class Half64Expr(Expr source, bool isHigh) : Expr
    {
        public Expr Source => source;
        public bool IsHigh => isHigh;
        public override ValueKind Kind => ValueKind.I4;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, source, ctx.Module.CorLibTypeFactory.UInt64);
            if (isHigh)
            {
                ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
                ctx.IL.Add(CilOpCodes.Shr_Un);
            }
            ctx.IL.Add(CilOpCodes.Conv_U4);
        }
        public override string Describe() => isHigh ? $"(uint)({source.Describe()} >> 32)" : $"(uint){source.Describe()}";
    }

    private sealed class PairToDoubleExpr(Expr low, Expr high) : Expr
    {
        public Expr Low => low;
        public Expr High => high;
        public override ValueKind Kind => ValueKind.R8;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, low, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            EmitAs(ctx, high, ctx.Module.CorLibTypeFactory.UInt32);
            ctx.IL.Add(CilOpCodes.Conv_U8);
            ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
            ctx.IL.Add(CilOpCodes.Shl);
            ctx.IL.Add(CilOpCodes.Or);
            ctx.IL.Add(CilOpCodes.Conv_I8);
            var bitConv = new TypeReference(ctx.Module.CorLibTypeFactory.CorLibScope, "System", "BitConverter");
            var mr = new MemberReference(bitConv, "Int64BitsToDouble",
                MethodSignature.CreateStatic(ctx.Module.CorLibTypeFactory.Double, [ctx.Module.CorLibTypeFactory.Int64]));
            ctx.IL.Add(CilOpCodes.Call, mr);
        }
        public override string Describe() => $"Int64BitsToDouble({low.Describe()}, {high.Describe()})";
    }

    private sealed class DoubleToHalfExpr(Expr dbl, bool isHigh) : Expr
    {
        public Expr Source => dbl;
        public bool IsHigh => isHigh;
        public override ValueKind Kind => ValueKind.I4;
        public override void Emit(EmitContext ctx)
        {
            EmitAs(ctx, dbl, ctx.Module.CorLibTypeFactory.Double);
            var bitConv = new TypeReference(ctx.Module.CorLibTypeFactory.CorLibScope, "System", "BitConverter");
            var mr = new MemberReference(bitConv, "DoubleToInt64Bits",
                MethodSignature.CreateStatic(ctx.Module.CorLibTypeFactory.Int64, [ctx.Module.CorLibTypeFactory.Double]));
            ctx.IL.Add(CilOpCodes.Call, mr);
            if (isHigh)
            {
                ctx.IL.Add(CilOpCodes.Conv_U8);
                ctx.IL.Add(CilOpCodes.Ldc_I4, 32);
                ctx.IL.Add(CilOpCodes.Shr_Un);
            }
            ctx.IL.Add(CilOpCodes.Conv_U4);
        }
        public override string Describe() => isHigh ? $"hi({dbl.Describe()})" : $"lo({dbl.Describe()})";
    }

    private sealed class Array2DElementPtrExpr(Expr array, Expr idx0, Expr idx1, TypeSignature elemType) : Expr
    {
        public Expr Array => array;
        public Expr Idx0 => idx0;
        public Expr Idx1 => idx1;
        public TypeSignature ElemType => elemType;
        public override ValueKind Kind => ValueKind.Native;
        public override TypeSignature Type => elemType.MakeByReferenceType();
        public override void Emit(EmitContext ctx)
        {
            array.Emit(ctx);
            EmitAs(ctx, idx0, ctx.Module.CorLibTypeFactory.Int32);
            EmitAs(ctx, idx1, ctx.Module.CorLibTypeFactory.Int32);
            var arrSig = array.Type as ArrayTypeSignature ?? new ArrayTypeSignature(elemType, 2);
            var mr = new MemberReference(new TypeSpecification(arrSig), "Address",
                MethodSignature.CreateInstance(elemType.MakeByReferenceType(), [ctx.Module.CorLibTypeFactory.Int32, ctx.Module.CorLibTypeFactory.Int32]));
            ctx.IL.Add(CilOpCodes.Call, mr);
        }
        public override string Describe() => $"&{array.Describe()}[{idx0.Describe()}, {idx1.Describe()}]";
    }

    private sealed class Array2DGetExpr(Expr array, Expr idx0, Expr idx1, TypeSignature elemType) : Expr
    {
        public override ValueKind Kind => KindOf(elemType);
        public override TypeSignature Type => elemType;
        public override void Emit(EmitContext ctx)
        {
            array.Emit(ctx);
            EmitAs(ctx, idx0, ctx.Module.CorLibTypeFactory.Int32);
            EmitAs(ctx, idx1, ctx.Module.CorLibTypeFactory.Int32);
            var arrSig = array.Type as ArrayTypeSignature ?? new ArrayTypeSignature(elemType, 2);
            var mr = new MemberReference(new TypeSpecification(arrSig), "Get",
                MethodSignature.CreateInstance(elemType, [ctx.Module.CorLibTypeFactory.Int32, ctx.Module.CorLibTypeFactory.Int32]));
            ctx.IL.Add(CilOpCodes.Call, mr);
        }
        public override string Describe() => $"{array.Describe()}[{idx0.Describe()}, {idx1.Describe()}]";
    }

    // ------------------------------------------------------------------ Translator

    private sealed class Translator
    {
        private readonly NativeSymbolizer _sym;
        private readonly StubAssemblyBuilder _stubs;
        private readonly ModuleDefinition _module;
        private readonly MethodDefinition _method;
        private readonly MethodShape _shape;
        private readonly MemoryResolver _mem;
        private readonly CilMethodBody _body;
        private readonly CorLibTypeFactory _f;
        private readonly Runtime.RuntimeHelperMap? _helpers;
        private readonly Arm32HelperClassifier _classifier;
        private readonly Dictionary<uint, MetadataUsage> _v16Usages;
        private readonly HashSet<uint> _v16InitFlags;
        private readonly Arm32FrameAnalyzer _frameAnalyzer;
        private readonly bool _isThumb;
        private readonly HashSet<int> _elided;
        private readonly List<string> _notes;
        private readonly ulong _funcStart, _funcEnd;
        private readonly Dictionary<string, Expr> _regs = new(StringComparer.OrdinalIgnoreCase);
        private readonly Dictionary<long, Expr> _slots = [];
        private readonly Dictionary<long, CilLocalVariable> _promotedLocals = [];
        private readonly Dictionary<long, bool> _promotedZeroOnly = [];
        private readonly List<(CilInstruction ZeroPush, CilLocalVariable Local)> _zeroInits = [];
        private readonly Dictionary<long, NewObjExpr> _pendingNewObjAtSlot = [];
        private readonly Dictionary<long, ConstExpr> _constSlotValues = [];
        private readonly Dictionary<long, Expr> _blockLocalSlotValues = [];
        private readonly Dictionary<(string Reg, ValueKind Kind, string TypeName), CilLocalVariable> _spill = [];
        private readonly Dictionary<Block, Dictionary<string, Expr>> _exit = [];
        private readonly Dictionary<Block, (EmitContext Ctx, CilInstruction? Anchor)> _exitAnchors = [];
        private readonly Dictionary<Block, Dictionary<string, CilLocalVariable>> _entryLocals = [];
        private readonly HashSet<Expr> _gotValues = new(ReferenceEqualityComparer.Instance);
        private readonly HashSet<(int TypeDef, long Offset)> _writtenStructSlice = [];
        private CilLocalVariable? _retBuf;
        private long _spDelta;
        private long _fpSlotKey = -8;
        private Arm32FlagKind _flagKind;
        private Expr? _flagL, _flagR;
        private Expr? _carryExpr;
        private bool _carryIsBorrow;

        public int Unsupported { get; private set; }
        public int Unresolved { get; private set; }
        public int Elided { get; private set; }

        public Translator(NativeSymbolizer sym, StubAssemblyBuilder stubs, ModuleDefinition module, MethodDefinition method,
            MethodShape shape, MemoryResolver mem, CilMethodBody body, Runtime.RuntimeHelperMap? helpers, Arm32HelperClassifier classifier,
            Dictionary<uint, MetadataUsage> v16Usages, HashSet<uint> v16InitFlags, Arm32FrameAnalyzer frameAnalyzer,
            bool isThumb, HashSet<int> elided, List<string> notes, ulong funcStart, ulong funcEnd)
        {
            _sym = sym; _stubs = stubs; _module = module; _method = method; _shape = shape;
            _mem = mem; _body = body; _f = module.CorLibTypeFactory; _helpers = helpers; _classifier = classifier;
            _v16Usages = v16Usages; _v16InitFlags = v16InitFlags; _frameAnalyzer = frameAnalyzer;
            _isThumb = isThumb; _elided = elided; _notes = notes; _funcStart = funcStart; _funcEnd = funcEnd;
        }

        public static bool TryParseImmPublic(string text, out long val) => TryParseImm(text, out val);
        public static bool TryParseLastImmPublic(string ops, out long val)
        {
            val = 0;
            var comma = ops.LastIndexOf(',');
            return comma >= 0 && TryParseImm(ops[(comma + 1)..], out val);
        }
        public static string[] SplitArgsPublic(string ops) => SplitArgs(ops);
        public static void ParseMemPublic(string memStr, out string baseReg, out string? indexReg, out long disp) =>
            ParseMem(memStr, out baseReg, out indexReg, out disp);

        internal static bool IsNonCondMnemonic(string m) =>
            m is "ldrsb" or "ldrsh" or "vsqrt.f32" or "vsqrt.f64"
                or "vadd.f32" or "vadd.f64" or "vsub.f32" or "vsub.f64"
                or "vmul.f32" or "vmul.f64" or "vdiv.f32" or "vdiv.f64"
                or "vnmul.f32" or "vnmul.f64"
                or "vmla.f32" or "vmla.f64" or "vmls.f32" or "vmls.f64"
                or "vnmla.f32" or "vnmla.f64" or "vnmls.f32" or "vnmls.f64"
                or "vcmp.f32" or "vcmp.f64" or "vcmpe.f32" or "vcmpe.f64"
                or "vneg.f32" or "vneg.f64" or "vabs.f32" or "vabs.f64"
                or "vmov.f32" or "vmov.f64" or "vmov.i32" or "vmov.i16" or "vmov.i8" or "vmov.i64"
                or "vld1.32" or "vld1.64" or "vld1.8" or "vst1.32" or "vst1.64" or "vst1.8";

        private CilLocalVariable NewLocal(TypeSignature t) { var l = new CilLocalVariable(t); _body.LocalVariables.Add(l); return l; }

        private TypeSignature DefaultTypeForSlot(long key, ValueKind fallbackKind)
        {
            if (_frameAnalyzer.Slots.TryGetValue(key, out var info))
            {
                if (info.HasDoubleAccess) return _f.Double;
                if (info.HasFloatAccess) return _f.Single;
                if (info.HasByteAccess) return _f.Boolean;
                if (info.HasHalfAccess) return _f.Int16;
            }
            return fallbackKind switch
            {
                ValueKind.R4 => _f.Single,
                ValueKind.R8 => _f.Double,
                ValueKind.I8 => _f.Int64,
                ValueKind.Ref => _f.Object,
                _ => _f.Int32,
            };
        }

        private CilLocalVariable GetOrCreatePromotedLocal(long key, TypeSignature? hintType, ValueKind fallbackKind = ValueKind.I4)
        {
            if (!_promotedLocals.TryGetValue(key, out var loc))
            {
                var t = hintType ?? DefaultTypeForSlot(key, fallbackKind);
                loc = NewLocal(t);
                _promotedLocals[key] = loc;
                _promotedZeroOnly[key] = hintType is null;
                return loc;
            }
            if (hintType is not null && !SignatureComparer.Default.Equals(loc.VariableType, hintType))
            {
                var wasTentative = _promotedZeroOnly.GetValueOrDefault(key);
                var hintKind = Expr.KindOf(hintType);
                var curKind = Expr.KindOf(loc.VariableType);
                // Refine tentative zero-only local to concrete type, or safe same-family upgrades.
                // Never upgrade a concrete non-tentative I4 local to Ref (e.g. stack-slot reuse between int counter and a class).
                var hasNonZeroI4Use = !wasTentative && curKind == ValueKind.I4
                    || (curKind == ValueKind.I4 && _body.Instructions.Any(ins => Equals(ins.Operand, loc) && ins.OpCode != CilOpCodes.Stloc));
                var shouldUpgrade = (wasTentative && !(hasNonZeroI4Use && hintKind == ValueKind.Ref))
                    || (!hasNonZeroI4Use && curKind == ValueKind.I4 && hintKind is ValueKind.R4 or ValueKind.R8 or ValueKind.I8)
                    || (curKind == ValueKind.R4 && hintKind == ValueKind.Struct)
                    || (loc.VariableType.FullName == "System.Object" && hintKind == ValueKind.Ref && hintType.FullName != "System.Object")
                    || (loc.VariableType.FullName == "System.Int32" && hintType.FullName == "System.Boolean");
                if (shouldUpgrade && !(curKind == ValueKind.Ref && hintKind == ValueKind.I4))
                {
                    var wasR4ToStruct = curKind == ValueKind.R4 && hintKind == ValueKind.Struct;
                    loc.VariableType = hintType;
                    _promotedZeroOnly[key] = false;
                    RewriteZeroPushesForLocal(loc, hintType);
                    if (wasR4ToStruct && _mem.TypeDefOf(hintType) is >= 0 and var sTd
                        && _mem.StructField(new LocalExpr(loc), sTd, 0) is FieldExpr fe0)
                    {
                        for (var i = 0; i < _body.Instructions.Count; i++)
                        {
                            var ins = _body.Instructions[i];
                            if (ins.OpCode == CilOpCodes.Ldloc && ReferenceEquals(ins.Operand, loc))
                            {
                                ins.OpCode = CilOpCodes.Ldloca;
                                _body.Instructions.Insert(i + 1, new CilInstruction(CilOpCodes.Ldfld, fe0.Field));
                                i++;
                            }
                        }
                    }
                }
            }
            return loc;
        }

        private void RewriteZeroPushesForLocal(CilLocalVariable loc, TypeSignature targetType)
        {
            var tk = Expr.KindOf(targetType);
            foreach (var (pushIns, zLoc) in _zeroInits)
            {
                if (zLoc != loc) continue;
                switch (tk)
                {
                    case ValueKind.Ref:
                        pushIns.OpCode = CilOpCodes.Ldnull;
                        pushIns.Operand = null;
                        break;
                    case ValueKind.R4:
                        pushIns.OpCode = CilOpCodes.Ldc_R4;
                        pushIns.Operand = 0f;
                        break;
                    case ValueKind.R8:
                        pushIns.OpCode = CilOpCodes.Ldc_R8;
                        pushIns.Operand = 0d;
                        break;
                    case ValueKind.I8:
                        pushIns.OpCode = CilOpCodes.Ldc_I8;
                        pushIns.Operand = 0L;
                        break;
                }
            }
        }

        public void SeedEmptyEntry(Block b)
        {
            _regs.Clear();
            if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) || !_shape.IsStatic)
                _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
        }

        public void BindCaughtException(EmitContext ctx, int caughtExFpOffset, TypeSignature? exType)
        {
            if (caughtExFpOffset == 0)
            {
                ctx.IL.Add(CilOpCodes.Pop);
                return;
            }
            // Standard ARMv7 prologue pushed at least {fp, lr} => fp at sp_entry - 8 (or compute from promoted keys near offset)
            long key = caughtExFpOffset - 8L;
            if (_frameAnalyzer.PromotedKeys.Contains(caughtExFpOffset - 16L)) key = caughtExFpOffset - 16L;
            else if (_frameAnalyzer.PromotedKeys.Contains(caughtExFpOffset - 8L)) key = caughtExFpOffset - 8L;
            var loc = GetOrCreatePromotedLocal(key, exType ?? _f.Object, ValueKind.Ref);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
        }

        public void EnterBlock(Block b, bool isEntry)
        {
            if (isEntry)
            {
                _regs.Clear();
                _slots.Clear();
                var rIdx = 0;
                var stackOff = 0L;
                void PlaceArgExpr(Expr expr, int words, bool align8)
                {
                    if (align8)
                    {
                        if (rIdx < 4 && (rIdx & 1) != 0) rIdx++;
                        else if (rIdx >= 4 && (stackOff & 7) != 0) stackOff += 4;
                    }
                    if (words == 2)
                    {
                        var isDbl = expr.Kind == ValueKind.R8;
                        Expr lo = isDbl ? new DoubleToHalfExpr(expr, false) : new Half64Expr(expr, false);
                        Expr hi = isDbl ? new DoubleToHalfExpr(expr, true) : new Half64Expr(expr, true);
                        if (rIdx + 1 < 4)
                        {
                            _regs[$"r{rIdx++}"] = lo;
                            _regs[$"r{rIdx++}"] = hi;
                        }
                        else
                        {
                            rIdx = 4;
                            _slots[stackOff] = lo;
                            _slots[stackOff + 4] = hi;
                            stackOff += 8;
                        }
                        return;
                    }
                    if (rIdx < 4) _regs[$"r{rIdx++}"] = expr;
                    else
                    {
                        _slots[stackOff] = expr;
                        stackOff += 4;
                    }
                }

                if (_shape.HasReturnBuffer)
                {
                    _retBuf = NewLocal(_shape.ReturnType);
                    PlaceArgExpr(new AddressExpr(new LocalExpr(_retBuf)), 1, false);
                }
                if (!_shape.IsStatic)
                {
                    var dt = _method.DeclaringType!;
                    TypeSignature declType = dt.GenericParameters.Count > 0
                        ? new GenericInstanceTypeSignature(dt, _shape.DeclaringIsValueType,
                            [.. Enumerable.Range(0, dt.GenericParameters.Count).Select(gi => new GenericParameterSignature(GenericParameterType.Type, gi))])
                        : dt.ToTypeSignature(_shape.DeclaringIsValueType);
                    var thisE = _shape.DeclaringIsValueType
                        ? new AddressExpr(new ThisStructExpr(declType))
                        : (Expr)new ArgExpr(_method.Parameters.ThisParameter!, declType);
                    PlaceArgExpr(thisE, 1, false);
                }
                else if (_sym.Metadata.Version.StaticMethodsTakeDummyThis)
                {
                    PlaceArgExpr(new ConstExpr(0, ValueKind.I4), 1, false);
                }

                for (var p = 0; p < _shape.Parameters.Count && p < _method.Parameters.Count; p++)
                {
                    var pt = _shape.Parameters[p];
                    var arg = new ArgExpr(_method.Parameters[p], pt);
                    var pk = Expr.KindOf(pt);
                    if (pt is ByReferenceTypeSignature)
                    {
                        PlaceArgExpr(arg, 1, false);
                    }
                    else if (pk is ValueKind.I8 or ValueKind.R8)
                    {
                        PlaceArgExpr(arg, 2, align8: true);
                    }
                    else if (pk == ValueKind.Struct)
                    {
                        var sz = _mem.ValueSize(pt);
                        if (sz > 4)
                        {
                            var words = (sz + 3) / 4;
                            // AAPCS32 passes multi-word structs directly in rIdx.. / caller stack
                            if (sz <= 16)
                            {
                                var addrArg = new AddressExpr(arg);
                                PlaceArgExpr(addrArg, 1, false);
                                for (var w = 1; w < words; w++)
                                    PlaceArgExpr(_mem.Load(addrArg, null, 1, w * 4L, 4) ?? new ConstExpr(0, ValueKind.I4), 1, false);
                            }
                            else
                            {
                                PlaceArgExpr(new AddressExpr(arg), 1, false);
                            }
                        }
                        else
                        {
                            PlaceArgExpr(arg, 1, false);
                        }
                    }
                    else
                    {
                        PlaceArgExpr(arg, 1, false);
                    }
                }
                PlaceArgExpr(new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method"), 1, false);
                return;
            }

            var donePreds = b.Predecessors.Where(_exit.ContainsKey).ToList();
            if (donePreds.Count == 0)
            {
                _blockLocalSlotValues.Clear();
                if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) && !_regs.ContainsKey("fp"))
                    _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
                return;
            }
            _regs.Clear();
            _blockLocalSlotValues.Clear();
            if (donePreds.Count == 1)
            {
                foreach (var kv in _exit[donePreds[0]]) _regs[kv.Key] = kv.Value;
                if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) && !_regs.ContainsKey("fp"))
                    _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
                return;
            }
            var commonKeys = _exit[donePreds[0]].Keys.Where(k => donePreds.All(p => _exit[p].ContainsKey(k))).ToList();
            foreach (var r in commonKeys)
            {
                var vals = donePreds.Select(p => _exit[p][r]).ToList();
                var first = vals[0];
                if (vals.All(v => SameValue(v, first)))
                {
                    _regs[r] = first;
                    continue;
                }
                if (vals.All(v => v is LocalExpr) && vals.Cast<LocalExpr>().Select(l => l.Local).Distinct().ToList() is [var sameLocal])
                {
                    _regs[r] = new LocalExpr(sameLocal);
                    (_entryLocals[b] = _entryLocals.TryGetValue(b, out var m0) ? m0 : [])[r] = sameLocal;
                    continue;
                }
                var phiType = JoinPhiHelpers.ChooseSlotPhiType(vals, _f, _mem);
                if (phiType is null)
                {
                    if (vals.Any(v => v.Kind == ValueKind.I4) && vals.All(v => v.Kind is ValueKind.I4 or ValueKind.Ref))
                        phiType = _f.Int32;
                    else if (vals.All(v => v.Kind == ValueKind.Ref))
                        phiType = _f.Object;
                    else
                        phiType = first.Kind == ValueKind.R8 ? _f.Double : first.Kind == ValueKind.R4 ? _f.Single : first.Kind == ValueKind.I8 ? _f.Int64 : first.Kind == ValueKind.Ref ? _f.Object : _f.Int32;
                }
                var phiLocal = NewLocal(phiType);
                (_entryLocals[b] = _entryLocals.TryGetValue(b, out var m) ? m : [])[r] = phiLocal;
                foreach (var p in donePreds)
                {
                    var val = _exit[p][r];
                    if (val is LocalExpr le && le.Local == phiLocal) continue;
                    if (_exitAnchors.TryGetValue(p, out var exitInfo))
                        SpliceArm32PhiStore(exitInfo.Ctx, p, val, phiLocal);
                }
                _regs[r] = new LocalExpr(phiLocal);
            }
            if (_frameAnalyzer.Slots.Keys.Any(k => k < 0) && !_regs.ContainsKey("fp"))
                _regs["fp"] = new StackAddrPlaceholder(_fpSlotKey);
        }

        public void TranslateBlockStatementsOnly(EmitContext ctx, IReadOnlyList<Arm32Insn> insns, Block b)
        {
            for (var i = b.Start; i < b.End; i++)
            {
                if (_elided.Contains(i)) { Elided++; continue; }
                TranslateOne(ctx, insns[i]);
            }
        }

        public void TranslateBlock(
            EmitContext ctx, IReadOnlyList<Arm32Insn> insns, Block b, Block? nextInEmit, HashSet<Block> emitted,
            CilInstructionLabel? leaveTarget = null, Func<Block, bool>? leaveWhenBranchTo = null)
        {
            void JumpTo(Block targetB)
            {
                if (leaveTarget is not null && leaveWhenBranchTo is not null && leaveWhenBranchTo(targetB))
                    ctx.IL.Add(CilOpCodes.Leave, leaveTarget);
                else if (emitted.Contains(targetB) && targetB != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, targetB.Label);
            }

            for (var i = b.Start; i < b.End; i++)
            {
                if (_elided.Contains(i)) { Elided++; continue; }
                var ins = insns[i];
                if (IsReturn(ins))
                {
                    EmitReturn(ctx);
                    return;
                }
                if (TryBranchTarget(ins, out var cond, out var target))
                {
                    if (cond is null && i + 1 < insns.Count && target == insns[i + 1].Address)
                        continue;
                    if (cond is null)
                    {
                        if (target < _funcStart || target >= _funcEnd) { EmitCallTarget(ctx, target); EmitReturn(ctx); return; }
                        SpillOut(ctx, b);
                        if (b.Successors.Count == 1)
                            JumpTo(b.Successors[0]);
                        return;
                    }
                    var targetBlock = b.Successors.FirstOrDefault(s => s.Va == target && (emitted.Contains(s) || (leaveWhenBranchTo?.Invoke(s) ?? false)));
                    var ft = b.Successors.FirstOrDefault(s => s != targetBlock && (emitted.Contains(s) || (leaveWhenBranchTo?.Invoke(s) ?? false)))
                        ?? (b.Successors.Count > 1 ? b.Successors[1] : null);
                    if (targetBlock is null)
                    {
                        Elided++;
                        continue;
                    }
                    var cmpExpr = BuildBranchCondition(ins, cond);
                    SpillOut(ctx, b);
                    if (cmpExpr is MarkerExpr { Marker: MarkerKind.InitFlag } mf)
                    {
                        Elided++;
                        if (mf.Describe() == "cctor_guard")
                            JumpTo(targetBlock);
                        else
                        {
                            if (cond == "ne") JumpTo(targetBlock);
                            else if (ft is not null) JumpTo(ft);
                        }
                        return;
                    }
                    cmpExpr.Emit(ctx);
                    if (leaveTarget is not null && leaveWhenBranchTo is not null && leaveWhenBranchTo(targetBlock))
                    {
                        var skipLeave = new CilInstructionLabel();
                        ctx.IL.Add(CilOpCodes.Brfalse, skipLeave);
                        ctx.IL.Add(CilOpCodes.Leave, leaveTarget);
                        skipLeave.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    }
                    else
                    {
                        ctx.IL.Add(CilOpCodes.Brtrue, targetBlock.Label);
                    }
                    if (ft is not null) JumpTo(ft);
                    return;
                }
                TranslateOne(ctx, ins);
            }
            SpillOut(ctx, b);
            if (b.Successors.Count == 1)
                JumpTo(b.Successors[0]);
        }

        private void TranslateOne(EmitContext ctx, in Arm32Insn ins)
        {
            var m = ins.Mnemonic;
            if (m is "dmb" or "dsb" or "isb" or "clrex")
            {
                // Memory/exclusive-monitor barriers are ordering semantics; keep them visible residue
                // instead of silently dropping them.
                Unsupported++;
                ctx.IL.Add(CilOpCodes.Ldstr, $"{m} {ins.Operands}".Trim());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                return;
            }
            if (m is "push" or "vpush" or "pop" or "vpop" or "nop" or "pld")
            {
                if (m is "push" or "vpush" or "pop" or "vpop")
                {
                    var delta = Math.Max(4, (ins.Operands.Split(',').Length) * (m.StartsWith('v') ? 8 : 4));
                    _spDelta += m.EndsWith("push") ? delta : -delta;
                }
                return;
            }
            if (m is "udf" or "bkpt")
            {
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                return;
            }
            if (m is "bl" or "blx")
            {
                if (TryParseHexOrDec(ins.Operands, out var target))
                    EmitCallTarget(ctx, target);
                else if (_regs.TryGetValue(ins.Operands.Trim(), out var targetExpr) && targetExpr is ConstExpr tc && tc.Value != 0)
                    EmitCallTarget(ctx, unchecked((uint)tc.Value));
                else if (_regs.TryGetValue(ins.Operands.Trim(), out var mExpr) && mExpr is MarkerExpr { Marker: MarkerKind.MethodInfo } mi)
                {
                    var (miIdx, spIdx) = mi.Usage switch
                    {
                        { Kind: MetadataUsageKind.MethodDef } md => (md.Index, -1),
                        { Kind: MetadataUsageKind.MethodRef } mr when (uint)mr.Index < (uint)_sym.Registration.MethodSpecs.Count =>
                            (_sym.Registration.MethodSpecs[mr.Index].MethodDefinitionIndex, mr.Index),
                        _ => (mi.Index, -1),
                    };
                    if (!EmitManagedCall(ctx, miIdx, spIdx))
                    {
                        Unresolved++;
                        ctx.IL.Add(CilOpCodes.Ldstr, $"arm32_indirect@{ins.Address:X}");
                        Emit4Args(ctx);
                        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                        _regs["r0"] = StoreI64ToI32(ctx);
                    }
                }
                else
                {
                    Unresolved++;
                    ctx.IL.Add(CilOpCodes.Ldstr, $"arm32_indirect@{ins.Address:X}");
                    Emit4Args(ctx);
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                    _regs["r0"] = StoreI64ToI32(ctx);
                }
                _flagKind = Arm32FlagKind.Unknown;
                _flagL = _flagR = null;
                return;
            }
            if (m is "vmrs" or "vmsr")
            {
                // FPSCR transfer: the destination register (vmrs) must not keep its stale value, and
                // writing FPSCR (vmsr) changes rounding/exception state. Both stay visible residue.
                Unsupported++;
                var vmOps = SplitArgs(ins.Operands);
                if (m == "vmrs" && vmOps.Length >= 1 && IsRegisterName(vmOps[0]))
                    _regs[vmOps[0]] = new NativeExpr($"unhandled:{m}", ValueKind.I4);
                else
                {
                    ctx.IL.Add(CilOpCodes.Ldstr, $"{m} {ins.Operands}".Trim());
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                }
                return;
            }

            var baseMnem = StripConditionSuffix(m, out var condSuffix);
            var setsFlags = false;
            var flagSetting = baseMnem is "movs" or "adds" or "subs" or "adcs" or "sbcs" or "rsbs" or "muls" or "ands" or "orrs" or "eors" or "bics" or "mvns" or "lsls" or "lsrs" or "asrs" or "rors";
            var flagSettingMnemonic = flagSetting ? baseMnem : null;
            if (flagSetting)
            {
                setsFlags = baseMnem is "adds" or "subs";
                baseMnem = baseMnem[..^1];
            }

            CilInstructionLabel? skipCond = null;
            if (condSuffix is not null && BuildBranchCondition(ins, condSuffix) is { } condExpr)
            {
                if (baseMnem == "mov")
                {
                    var parts = SplitArgs(ins.Operands);
                    if (parts.Length >= 2)
                    {
                        var dst = parts[0];
                        var cur = _regs.TryGetValue(dst, out var existing) ? existing : new ConstExpr(0, ValueKind.I4);
                        var newVal = parts.Length == 3 ? ReadShiftedOperand(ins, parts, 1) : ReadOperand(ins, parts[1], preferFloat: false);
                        var t = newVal.Type ?? cur.Type ?? _f.Int32;
                        var l = NewLocal(t);
                        var elseLbl = new CilInstructionLabel();
                        var endLbl = new CilInstructionLabel();
                        condExpr.Emit(ctx);
                        ctx.IL.Add(CilOpCodes.Brfalse, elseLbl);
                        Expr.EmitAs(ctx, newVal, t);
                        ctx.IL.Add(CilOpCodes.Stloc, l);
                        ctx.IL.Add(CilOpCodes.Br, endLbl);
                        elseLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                        Expr.EmitAs(ctx, cur, t);
                        ctx.IL.Add(CilOpCodes.Stloc, l);
                        endLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                        _regs[dst] = new LocalExpr(l);
                        return;
                    }
                }
                skipCond = new CilInstructionLabel();
                condExpr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Brfalse, skipCond);
            }

            var ops = SplitArgs(ins.Operands);
            switch (baseMnem)
            {
                case "mov" or "movw" when ops.Length is 2 or 3:
                {
                    var val = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], preferFloat: false);
                    if (ops[0] == "sp")
                    {
                        if (val is StackAddrPlaceholder sp) _spDelta = -sp.Key;
                    }
                    else if (ops[1] == "sp" && ops.Length == 2)
                    {
                        var spSlot = new StackAddrPlaceholder(-_spDelta);
                        _regs[ops[0]] = spSlot;
                        if (ops[0] == "fp") _fpSlotKey = spSlot.Key;
                    }
                    else
                    {
                        _regs[ops[0]] = val;
                    }
                    break;
                }
                case "movt" when ops.Length == 2:
                    if (TryParseImm(ops[1], out var hi16))
                    {
                        var lo16 = _regs.TryGetValue(ops[0], out var prev) && prev is ConstExpr lc ? (uint)lc.Value & 0xFFFFu : 0u;
                        _regs[ops[0]] = new ConstExpr(unchecked((int)(((uint)hi16 << 16) | lo16)), ValueKind.I4);
                    }
                    break;
                case "mvn" when ops.Length is 2 or 3:
                {
                    var rhs = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], preferFloat: false);
                    _regs[ops[0]] = rhs is ConstExpr rc
                        ? new ConstExpr(unchecked((int)~(uint)rc.Value), ValueKind.I4)
                        : new UnaryExpr(CilOpCodes.Not, rhs);
                    break;
                }
                case "vmov" or "vmov.f32" or "vmov.f64" when ops.Length == 2:
                {
                    // Preserve softfp int <-> single typing seamlessly without losing float or int type info!
                    var dst = ops[0];
                    var src = ops[1];
                    if (src.StartsWith('#'))
                    {
                        _regs[dst] = ReadOperand(ins, src, preferFloat: true, isDouble: baseMnem == "vmov.f64" || dst.StartsWith('d'));
                    }
                    else
                    {
                        var srcExpr = ReadReg(src);
                        if (dst.StartsWith('s') && srcExpr is ConstExpr cBits && cBits.Value != 0)
                            _regs[dst] = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cBits.Value)), true);
                        else if (dst.StartsWith('d') && srcExpr is ConstExpr cZero && cZero.Value == 0)
                            _regs[dst] = new FloatExpr(0d, false);
                        else
                            _regs[dst] = srcExpr;
                    }
                    break;
                }
                case "vmov" or "vmov.i32" or "vmov.i16" or "vmov.i8" or "vmov.i64" when ops.Length == 2 && ops[0].StartsWith('q'):
                {
                    var val = ReadOperand(ins, ops[1], preferFloat: false);
                    _regs[ops[0]] = val;
                    if (int.TryParse(ops[0][1..], out var qIdx))
                    {
                        _regs[$"d{qIdx * 2}"] = val;
                        _regs[$"d{qIdx * 2 + 1}"] = val;
                    }
                    break;
                }
                case "vmov" or "vmov.i32" or "vmov.i16" or "vmov.i8" or "vmov.i64" when ops.Length == 2:
                    _regs[ops[0]] = ReadOperand(ins, ops[1], preferFloat: false);
                    break;
                case "vmov" when ops.Length == 3:
                {
                    // `vmov dN, rLo, rHi` OR `vmov rLo, rHi, dN`
                    if (ops[0].StartsWith('d'))
                    {
                        var lo = ReadReg(ops[1]);
                        var hi = ReadReg(ops[2]);
                        _regs[ops[0]] = CombineDoublePair(lo, hi);
                    }
                    else if (ops[2].StartsWith('d'))
                    {
                        var d = ReadReg(ops[2]);
                        if (d is FloatExpr fe && fe.Kind == ValueKind.R8)
                        {
                            var bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(fe.Value));
                            _regs[ops[0]] = new ConstExpr(unchecked((int)(uint)bits), ValueKind.I4);
                            _regs[ops[1]] = new ConstExpr(unchecked((int)(uint)(bits >> 32)), ValueKind.I4);
                        }
                        else
                        {
                            _regs[ops[0]] = new DoubleToHalfExpr(d, false);
                            _regs[ops[1]] = new DoubleToHalfExpr(d, true);
                        }
                    }
                    break;
                }
                case "add" when ops.Length is 3 or 4:
                {
                    if (ops.Length == 3 && ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adj)) { _spDelta -= adj; break; }
                    if (ops.Length == 3 && ops[1] == "pc")
                    {
                        var off = ReadOperand(ins, ops[2], false) is ConstExpr c ? c.Value : 0;
                        var targetVa = unchecked((uint)((long)PcVal(ins.Address) + off));
                        if (_v16InitFlags.Contains(targetVa)) _regs[ops[0]] = new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{targetVa:X}");
                        else if (_v16Usages.TryGetValue(targetVa, out var u16)) _regs[ops[0]] = UsageValue(u16);
                        else if (_sym.TryGetUsage(targetVa, out var u)) _regs[ops[0]] = UsageValue(u);
                        else _regs[ops[0]] = new ConstExpr(targetVa, ValueKind.I4);
                        break;
                    }
                    if (ops.Length == 3 && ops[1] == "sp" && TryParseImm(ops[2], out var spOff))
                    {
                        var spSlot = new StackAddrPlaceholder(spOff - _spDelta);
                        _regs[ops[0]] = spSlot;
                        if (ops[0] == "fp") _fpSlotKey = spSlot.Key;
                        break;
                    }
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    if (l is ConstExpr lc && r is ConstExpr rcAdd)
                    {
                        var sum = unchecked(lc.Value + rcAdd.Value);
                        _regs[ops[0]] = new ConstExpr(sum, ValueKind.I4);
                        if (setsFlags)
                        {
                            var carry = ((ulong)(uint)lc.Value + (ulong)(uint)rcAdd.Value) >> 32;
                            _carryExpr = new ConstExpr((long)carry, ValueKind.I4);
                            _carryIsBorrow = false;
                        }
                    }
                    else if (l is StackAddrPlaceholder lsp && r is ConstExpr rcSp)
                    {
                        _regs[ops[0]] = new StackAddrPlaceholder(lsp.Key + rcSp.Value);
                    }
                    else if (r is ConstExpr rc && _mem.ResolveFieldAddress(l, rc.Value) is { } fa)
                    {
                        _regs[ops[0]] = fa;
                    }
                    else
                    {
                        var addRes = new BinaryExpr(CilOpCodes.Add, l, r, ValueKind.I4);
                        if (setsFlags)
                        {
                            var sumLoc = NewLocal(_f.UInt32);
                            Expr.EmitAs(ctx, l, _f.UInt32);
                            Expr.EmitAs(ctx, r, _f.UInt32);
                            ctx.IL.Add(CilOpCodes.Add);
                            ctx.IL.Add(CilOpCodes.Stloc, sumLoc);
                            var sumE = new LocalExpr(sumLoc);
                            _regs[ops[0]] = sumE;
                            _carryExpr = new CompareExpr(Condition.LtUn, sumE, l);
                            _carryIsBorrow = false;
                        }
                        else
                        {
                            _regs[ops[0]] = addRes;
                        }
                    }
                    break;
                }
                case "adc" when ops.Length is 3 or 4:
                {
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    var sum = (l is ConstExpr lc && r is ConstExpr rc)
                        ? new ConstExpr(unchecked(lc.Value + rc.Value), ValueKind.I4)
                        : (Expr)new BinaryExpr(CilOpCodes.Add, l, r, ValueKind.I4);
                    if (_carryExpr is not null && !_carryIsBorrow)
                        _regs[ops[0]] = _carryExpr is ConstExpr { Value: 0 } ? sum : new BinaryExpr(CilOpCodes.Add, sum, _carryExpr, ValueKind.I4);
                    else
                        _regs[ops[0]] = sum;
                    break;
                }
                case "sub" or "rsb" when ops.Length is 3 or 4:
                {
                    var isRsb = baseMnem == "rsb";
                    if (!isRsb && ops.Length == 3 && ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adj)) { _spDelta += adj; break; }
                    if (!isRsb && ops.Length == 3 && ops[0] == "sp" && ReadOperand(ins, ops[1], false) is StackAddrPlaceholder sp && TryParseImm(ops[2], out var spAdj))
                    {
                        _spDelta = -(sp.Key - spAdj);
                        break;
                    }
                    var rawL = ReadOperand(ins, ops[1], false);
                    var rawR = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    var sl = isRsb ? rawR : rawL;
                    var sr = isRsb ? rawL : rawR;
                    if (setsFlags || flagSettingMnemonic == "rsbs")
                    {
                        // subs/rsbs flags are a full compare of the subtraction operands.
                        _flagKind = Arm32FlagKind.Compare;
                        _flagL = sl;
                        _flagR = sr;
                    }
                    if (sl is ConstExpr slc && sr is ConstExpr src)
                    {
                        _regs[ops[0]] = new ConstExpr(unchecked(slc.Value - src.Value), ValueKind.I4);
                        if (setsFlags)
                        {
                            _carryExpr = new ConstExpr((uint)slc.Value < (uint)src.Value ? 1L : 0L, ValueKind.I4);
                            _carryIsBorrow = true;
                        }
                    }
                    else if (sl is StackAddrPlaceholder ssp && sr is ConstExpr sRc)
                    {
                        _regs[ops[0]] = new StackAddrPlaceholder(ssp.Key - sRc.Value);
                    }
                    else
                    {
                        if (setsFlags)
                        {
                            var diffLoc = NewLocal(_f.UInt32);
                            Expr.EmitAs(ctx, sl, _f.UInt32);
                            Expr.EmitAs(ctx, sr, _f.UInt32);
                            ctx.IL.Add(CilOpCodes.Sub);
                            ctx.IL.Add(CilOpCodes.Stloc, diffLoc);
                            _regs[ops[0]] = new LocalExpr(diffLoc);
                            _carryExpr = new CompareExpr(Condition.LtUn, sl, sr);
                            _carryIsBorrow = true;
                        }
                        else
                        {
                            _regs[ops[0]] = new BinaryExpr(CilOpCodes.Sub, sl, sr, ValueKind.I4);
                        }
                    }
                    break;
                }
                case "sbc" when ops.Length is 3 or 4:
                {
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    var diff = new BinaryExpr(CilOpCodes.Sub, l, r, ValueKind.I4);
                    if (_carryExpr is not null && _carryIsBorrow)
                        _regs[ops[0]] = _carryExpr is ConstExpr { Value: 0 } ? diff : new BinaryExpr(CilOpCodes.Sub, diff, _carryExpr, ValueKind.I4);
                    else
                        _regs[ops[0]] = diff;
                    break;
                }
                case "sxtb" or "uxtb" or "sxth" or "uxth" when ops.Length >= 2:
                {
                    var src = ReadOperand(ins, ops[1], false);
                    if (baseMnem == "uxtb" && src is BinaryExpr { Op.Code: CilCode.And, Right: ConstExpr { Value: 1 } })
                        _regs[ops[0]] = src;
                    else
                    {
                        var targetSig = baseMnem switch
                        {
                            "sxtb" => _f.SByte,
                            "uxtb" => _f.Byte,
                            "sxth" => _f.Int16,
                            _ => _f.UInt16,
                        };
                        _regs[ops[0]] = new ConvExpr(src, targetSig);
                    }
                    break;
                }
                case "sxtab" or "uxtab" or "sxtah" or "uxtah" when ops.Length >= 3:
                {
                    var baseVal = ReadOperand(ins, ops[1], false);
                    var src = ReadOperand(ins, ops[2], false);
                    var targetSig = baseMnem is "sxtab" ? _f.SByte : baseMnem is "uxtab" ? _f.Byte : baseMnem is "sxtah" ? _f.Int16 : _f.UInt16;
                    _regs[ops[0]] = new BinaryExpr(CilOpCodes.Add, baseVal, new ConvExpr(src, targetSig), ValueKind.I4);
                    break;
                }
                case "bfc" when ops.Length == 3 && TryParseImm(ops[1], out var lsb) && TryParseImm(ops[2], out var width):
                {
                    var cur = ReadReg(ops[0]);
                    var mask = width >= 32 ? 0xFFFFFFFFu : (((1u << (int)width) - 1u) << (int)lsb);
                    var keep = unchecked((int)~mask);
                    _regs[ops[0]] = cur is ConstExpr cc
                        ? new ConstExpr(unchecked(cc.Value & keep), ValueKind.I4)
                        : new BinaryExpr(CilOpCodes.And, cur, new ConstExpr(keep, ValueKind.I4), ValueKind.I4);
                    break;
                }
                case "bfi" when ops.Length == 4 && TryParseImm(ops[2], out var bfiLsb) && TryParseImm(ops[3], out var bfiW):
                {
                    var dst = ReadReg(ops[0]);
                    var src = ReadReg(ops[1]);
                    var mask = bfiW >= 32 ? 0xFFFFFFFFu : (((1u << (int)bfiW) - 1u) << (int)bfiLsb);
                    var unmasked = bfiW >= 32 ? 0xFFFFFFFFu : ((1u << (int)bfiW) - 1u);
                    var cleared = new BinaryExpr(CilOpCodes.And, dst, new ConstExpr(unchecked((int)~mask), ValueKind.I4), ValueKind.I4);
                    var part = new BinaryExpr(CilOpCodes.And, src, new ConstExpr(unchecked((int)unmasked), ValueKind.I4), ValueKind.I4);
                    var shifted = bfiLsb == 0 ? (Expr)part : new BinaryExpr(CilOpCodes.Shl, part, new ConstExpr((int)bfiLsb, ValueKind.I4), ValueKind.I4);
                    _regs[ops[0]] = new BinaryExpr(CilOpCodes.Or, cleared, shifted, ValueKind.I4);
                    break;
                }
                case "ubfx" or "sbfx" when ops.Length == 4 && TryParseImm(ops[2], out var fxLsb) && TryParseImm(ops[3], out var fxW):
                {
                    var src = ReadReg(ops[1]);
                    if (baseMnem == "ubfx")
                    {
                        var shifted = fxLsb == 0 ? src : new BinaryExpr(CilOpCodes.Shr_Un, src, new ConstExpr((int)fxLsb, ValueKind.I4), ValueKind.I4);
                        var mask = fxW >= 32 ? 0xFFFFFFFFu : ((1u << (int)fxW) - 1u);
                        _regs[ops[0]] = fxW >= 32 ? shifted : new BinaryExpr(CilOpCodes.And, shifted, new ConstExpr(unchecked((int)mask), ValueKind.I4), ValueKind.I4);
                    }
                    else
                    {
                        var lsh = Math.Max(0, 32 - (int)fxLsb - (int)fxW);
                        var rsh = Math.Max(0, 32 - (int)fxW);
                        var s1 = lsh == 0 ? src : new BinaryExpr(CilOpCodes.Shl, src, new ConstExpr(lsh, ValueKind.I4), ValueKind.I4);
                        _regs[ops[0]] = rsh == 0 ? s1 : new BinaryExpr(CilOpCodes.Shr, s1, new ConstExpr(rsh, ValueKind.I4), ValueKind.I4);
                    }
                    break;
                }
                case "mul" or "and" or "orr" or "eor" or "bic" or "lsl" or "lsr" or "asr" or "sdiv" or "udiv" when ops.Length is 3 or 4:
                {
                    var al = ReadOperand(ins, ops[1], false);
                    var ar = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    if (baseMnem == "and" && ar is ConstExpr { Value: 1 } && (al is MarkerExpr { Marker: MarkerKind.InitFlag } || al.Type?.FullName == "System.Boolean"))
                    {
                        _regs[ops[0]] = al;
                        break;
                    }
                    if (baseMnem == "bic")
                    {
                        var inv = ar is ConstExpr ac ? (Expr)new ConstExpr(unchecked((int)~(uint)ac.Value), ValueKind.I4) : new UnaryExpr(CilOpCodes.Not, ar);
                        _regs[ops[0]] = (al is ConstExpr lc && inv is ConstExpr ic)
                            ? new ConstExpr(lc.Value & ic.Value, ValueKind.I4)
                            : new BinaryExpr(CilOpCodes.And, al, inv, ValueKind.I4);
                        break;
                    }
                    if (al is ConstExpr c1 && ar is ConstExpr c2 && baseMnem is "and" or "orr" or "eor" or "lsl" or "lsr" or "asr" or "mul")
                    {
                        var folded = baseMnem switch
                        {
                            "mul" => unchecked(c1.Value * c2.Value),
                            "and" => c1.Value & c2.Value,
                            "orr" => c1.Value | c2.Value,
                            "eor" => c1.Value ^ c2.Value,
                            "lsl" => unchecked((int)((uint)c1.Value << (int)(c2.Value & 31))),
                            "lsr" => unchecked((int)((uint)c1.Value >> (int)(c2.Value & 31))),
                            _ => c1.Value >> (int)(c2.Value & 31),
                        };
                        _regs[ops[0]] = new ConstExpr(folded, ValueKind.I4);
                        break;
                    }
                    var cil = baseMnem switch
                    {
                        "mul" => CilOpCodes.Mul, "and" => CilOpCodes.And, "orr" => CilOpCodes.Or, "eor" => CilOpCodes.Xor,
                        "lsl" => CilOpCodes.Shl, "asr" => CilOpCodes.Shr, "sdiv" => CilOpCodes.Div, "udiv" => CilOpCodes.Div_Un, _ => CilOpCodes.Shr_Un,
                    };
                    _regs[ops[0]] = new BinaryExpr(cil, al, ar, ValueKind.I4);
                    break;
                }
                case "mla" or "mls" when ops.Length == 4:
                {
                    var rn = ReadOperand(ins, ops[1], false);
                    var rm = ReadOperand(ins, ops[2], false);
                    var ra = ReadOperand(ins, ops[3], false);
                    var prod = new BinaryExpr(CilOpCodes.Mul, rn, rm, ValueKind.I4);
                    _regs[ops[0]] = baseMnem == "mla"
                        ? new BinaryExpr(CilOpCodes.Add, prod, ra, ValueKind.I4)
                        : new BinaryExpr(CilOpCodes.Sub, ra, prod, ValueKind.I4);
                    break;
                }
                case "umull" or "smull" when ops.Length == 4:
                {
                    var isSigned = baseMnem == "smull";
                    var rn = ReadOperand(ins, ops[2], false);
                    var rm = ReadOperand(ins, ops[3], false);
                    var mulLoc = NewLocal(isSigned ? _f.Int64 : _f.UInt64);
                    Expr.EmitAs(ctx, rn, isSigned ? _f.Int64 : _f.UInt32);
                    if (!isSigned) ctx.IL.Add(CilOpCodes.Conv_U8);
                    Expr.EmitAs(ctx, rm, isSigned ? _f.Int64 : _f.UInt32);
                    if (!isSigned) ctx.IL.Add(CilOpCodes.Conv_U8);
                    ctx.IL.Add(CilOpCodes.Mul);
                    ctx.IL.Add(CilOpCodes.Stloc, mulLoc);
                    var prodExpr = new LocalExpr(mulLoc);
                    _regs[ops[0]] = new Half64Expr(prodExpr, false);
                    _regs[ops[1]] = new Half64Expr(prodExpr, true);
                    break;
                }
                case "vadd.f32" or "vsub.f32" or "vmul.f32" or "vdiv.f32" or "vadd.f64" or "vsub.f64" or "vmul.f64" or "vdiv.f64" when ops.Length == 3:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var cil = baseMnem[..4] switch
                    {
                        "vadd" => CilOpCodes.Add, "vsub" => CilOpCodes.Sub, "vmul" => CilOpCodes.Mul, _ => CilOpCodes.Div,
                    };
                    _regs[ops[0]] = new BinaryExpr(cil, ReadOperand(ins, ops[1], true, isD), ReadOperand(ins, ops[2], true, isD), isD ? ValueKind.R8 : ValueKind.R4);
                    break;
                }
                case "vnmul.f32" or "vnmul.f64" when ops.Length == 3:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var prod = new BinaryExpr(CilOpCodes.Mul, ReadOperand(ins, ops[1], true, isD), ReadOperand(ins, ops[2], true, isD), isD ? ValueKind.R8 : ValueKind.R4);
                    _regs[ops[0]] = new UnaryExpr(CilOpCodes.Neg, prod);
                    break;
                }
                case "vneg.f32" or "vneg.f64" when ops.Length == 2:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var v = ReadOperand(ins, ops[1], true, isD);
                    _regs[ops[0]] = v is FloatExpr fe ? new FloatExpr(-fe.Value, !isD) : new UnaryExpr(CilOpCodes.Neg, v);
                    break;
                }
                case "vabs.f32" or "vabs.f64" or "vsqrt.f32" or "vsqrt.f64" when ops.Length == 2:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var isAbs = baseMnem.StartsWith("vabs", StringComparison.Ordinal);
                    var arg = ReadOperand(ins, ops[1], true, isD);
                    var sysMath = new TypeReference(_f.CorLibScope, "System", "Math");
                    var ft = isD ? _f.Double : _f.Single;
                    var mathParamType = isD || !isAbs ? _f.Double : _f.Single;
                    var mr = new MemberReference(sysMath, isAbs ? "Abs" : "Sqrt", MethodSignature.CreateStatic(mathParamType, [mathParamType]));
                    var loc = NewLocal(ft);
                    Expr.EmitAs(ctx, arg, mathParamType);
                    ctx.IL.Add(CilOpCodes.Call, mr);
                    if (!isD && !isAbs) ctx.IL.Add(CilOpCodes.Conv_R4);
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                    _regs[ops[0]] = new LocalExpr(loc);
                    break;
                }
                case "vmla.f32" or "vmls.f32" or "vnmla.f32" or "vnmls.f32" or "vmla.f64" or "vmls.f64" or "vnmla.f64" or "vnmls.f64" when ops.Length == 3:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var vk = isD ? ValueKind.R8 : ValueKind.R4;
                    var d = ReadOperand(ins, ops[0], true, isD);
                    var n = ReadOperand(ins, ops[1], true, isD);
                    var m2 = ReadOperand(ins, ops[2], true, isD);
                    var prod = new BinaryExpr(CilOpCodes.Mul, n, m2, vk);
                    _regs[ops[0]] = baseMnem[..^4] switch
                    {
                        "vmla" => new BinaryExpr(CilOpCodes.Add, d, prod, vk),
                        "vmls" => new BinaryExpr(CilOpCodes.Sub, d, prod, vk),
                        "vnmls" => new BinaryExpr(CilOpCodes.Sub, prod, d, vk),
                        _ => new UnaryExpr(CilOpCodes.Neg, new BinaryExpr(CilOpCodes.Add, d, prod, vk)),
                    };
                    break;
                }
                case "vcvt.f32.s32" or "vcvt.f32.u32" or "vcvt.s32.f32" or "vcvt.u32.f32"
                    or "vcvt.f64.s32" or "vcvt.f64.u32" or "vcvt.s32.f64" or "vcvt.u32.f64"
                    or "vcvt.f64.f32" or "vcvt.f32.f64" or "vcvtr.s32.f32" or "vcvtr.s32.f64" when ops.Length == 2:
                {
                    var srcPreferFloat = !baseMnem.EndsWith(".s32", StringComparison.Ordinal) && !baseMnem.EndsWith(".u32", StringComparison.Ordinal);
                    var srcIsDouble = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var src = ReadOperand(ins, ops[1], srcPreferFloat, srcIsDouble);
                    // Undo softfp bitcast if src was moved from an integer register cleanly
                    if (!srcPreferFloat && src is FloatExpr feBits && feBits.Kind == ValueKind.R4)
                        src = new ConstExpr(BitConverter.SingleToInt32Bits((float)feBits.Value), ValueKind.I4);
                    var targetSig = baseMnem switch
                    {
                        "vcvt.f32.s32" or "vcvt.f32.u32" or "vcvt.f32.f64" => _f.Single,
                        "vcvt.f64.s32" or "vcvt.f64.u32" or "vcvt.f64.f32" => _f.Double,
                        "vcvt.u32.f32" or "vcvt.u32.f64" => _f.UInt32,
                        _ => _f.Int32,
                    };
                    _regs[ops[0]] = new ConvExpr(src, targetSig);
                    break;
                }
                case "cmp" when ops.Length is 2 or 3:
                    _flagKind = Arm32FlagKind.Compare;
                    _flagL = ReadOperand(ins, ops[0], false);
                    _flagR = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], false);
                    break;
                case "cmn" when ops.Length is 2 or 3:
                {
                    // Flags come from the sum; only its sign/zero are modeled exactly.
                    var cmnL = ReadOperand(ins, ops[0], false);
                    var cmnR = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], false);
                    _flagKind = Arm32FlagKind.ResultSignZero;
                    _flagL = new BinaryExpr(CilOpCodes.Add, cmnL, cmnR, ValueKind.I4);
                    _flagR = new ConstExpr(0, ValueKind.I4);
                    break;
                }
                case "tst" or "teq" when ops.Length is 2 or 3:
                {
                    var tl = ReadOperand(ins, ops[0], false);
                    var tr = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], false);
                    _flagKind = Arm32FlagKind.ResultSignZero;
                    if (baseMnem == "tst" && tr is ConstExpr { Value: 1 } && (tl is MarkerExpr { Marker: MarkerKind.InitFlag } || tl.Type?.FullName == "System.Boolean"
                        || tl is BinaryExpr { Op.Code: CilCode.And, Right: ConstExpr { Value: 1 } }))
                    {
                        _flagL = tl;
                    }
                    else
                    {
                        _flagL = new BinaryExpr(baseMnem == "tst" ? CilOpCodes.And : CilOpCodes.Xor, tl, tr, ValueKind.I4);
                    }
                    _flagR = new ConstExpr(0, ValueKind.I4);
                    break;
                }
                case "vcmp.f32" or "vcmpe.f32" or "vcmp.f64" or "vcmpe.f64" when ops.Length == 2:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    _flagKind = Arm32FlagKind.FloatCompare;
                    _flagL = ReadOperand(ins, ops[0], true, isD);
                    _flagR = ReadOperand(ins, ops[1], true, isD);
                    break;
                }
                case "vld1.32" or "vld1.64" or "vld1.8" when ops.Length >= 2:
                {
                    var firstD = ops[0].Trim('{', '}', ' ').Split(',')[0].Trim();
                    ParseMem(string.Join(", ", ops[1..]), out var bReg, out _, out var disp);
                    var bExpr = ReadReg(bReg);
                    if (bExpr is AddressExpr ae && disp == 0)
                        _regs[firstD] = ae.Target;
                    else if (bExpr is StackAddrPlaceholder sp && _slots.TryGetValue(sp.Key + disp, out var sv))
                        _regs[firstD] = sv;
                    break;
                }
                case "vst1.32" or "vst1.64" or "vst1.8" when ops.Length >= 2:
                {
                    var regsIn = ops[0].Trim('{', '}', ' ').Split(',');
                    var srcVal = ReadReg(regsIn[0].Trim());
                    ParseMem(string.Join(", ", ops[1..]), out var bReg, out _, out var disp);
                    var bExpr = ReadReg(bReg);
                    if (bExpr is StackAddrPlaceholder sp)
                    {
                        var totalWords = regsIn.Length * 2;
                        for (var wi = 0; wi < totalWords; wi++)
                            _slots[sp.Key + disp + wi * 4L] = srcVal;
                    }
                    else if (bExpr.Kind == ValueKind.Ref && _mem.TypeDefOf(bExpr.Type) is >= 0)
                    {
                        _mem.Store(ctx, bExpr, null, 1, disp, regsIn.Length * 8, srcVal);
                    }
                    break;
                }
                case "vldmia" or "vldm" or "vstmia" or "vstm" when ops.Length >= 2:
                {
                    var baseToken = ops[0].TrimEnd('!');
                    var baseExpr = ReadReg(baseToken);
                    var regList = ExpandVfpRegList(string.Join(", ", ops[1..]));
                    var isLoad = baseMnem.StartsWith("vld", StringComparison.Ordinal);
                    var off = 0L;
                    for (var ri = 0; ri < regList.Count; ri++)
                    {
                        var isF = regList[ri].StartsWith('s');
                        var sz = isF ? 4 : 8;
                        if (isLoad)
                        {
                            _regs[regList[ri]] = baseExpr is StackAddrPlaceholder sp
                                ? ReadFrameOrSlot(sp.Key + off, isF ? ValueKind.R4 : ValueKind.R8)
                                : (_mem.Load(baseExpr, null, 1, off, sz) ?? new NativeExpr($"*({baseExpr.Describe()}+0x{off:X})", isF ? ValueKind.R4 : ValueKind.R8));
                        }
                        else
                        {
                            var val = ReadReg(regList[ri]);
                            if (baseExpr is StackAddrPlaceholder sp) _slots[sp.Key + off] = val;
                            else _mem.Store(ctx, baseExpr, null, 1, off, sz, val);
                        }
                        off += sz;
                    }
                    break;
                }
                case "ldr" or "ldrb" or "ldrh" or "ldrsh" or "ldrsb" or "vldr" when ops.Length >= 2:
                {
                    var dst = ops[0];
                    var isD = baseMnem == "vldr" && dst.StartsWith('d');
                    var size = baseMnem is "ldrb" or "ldrsb" ? 1 : baseMnem is "ldrh" or "ldrsh" ? 2 : isD ? 8 : 4;
                    var isF = baseMnem == "vldr" || dst.StartsWith('s') || dst.StartsWith('d');
                    var memStr = string.Join(", ", ops[1..]);
                    _regs[dst] = LoadMemory(ins.Address, memStr, size, isF, isD);
                    break;
                }
                case "str" or "strb" or "strh" or "vstr" when ops.Length >= 2:
                {
                    var isD = baseMnem == "vstr" && ops[0].StartsWith('d');
                    var isF = baseMnem == "vstr" || ops[0].StartsWith('s') || ops[0].StartsWith('d');
                    var size = baseMnem == "strb" ? 1 : baseMnem == "strh" ? 2 : isD ? 8 : 4;
                    var memStr = string.Join(", ", ops[1..]);
                    StoreMemory(ctx, ins, memStr, size, ReadOperand(ins, ops[0], isF, isD));
                    break;
                }
                default:
                {
                    // Unsupported instruction: its destination must not keep the stale previous
                    // value, and any memory/ordering effect stays visible residue.
                    Unsupported++;
                    _notes.Add($"unsupported instruction at 0x{ins.Address - _sym.Registration.Reader.ImageBase:X}: {m} {ins.Operands}");
                    ctx.IL.Add(CilOpCodes.Ldstr, $"{m} {ins.Operands}".Trim());
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                    if (ops.Length >= 1 && IsRegisterName(ops[0]))
                        _regs[ops[0]] = new NativeExpr($"unhandled:{baseMnem}",
                            ops[0].StartsWith('d') ? ValueKind.R8 : ops[0].StartsWith('s') ? ValueKind.R4 : ValueKind.I4);
                    _flagKind = Arm32FlagKind.Unknown;
                    _flagL = _flagR = null;
                    break;
                }
            }

            // Flag-setting data-processing instructions update NZCV from their result (subs is a
            // full compare of its operands). A conditionally executed flag update is not modeled:
            // the flags afterwards are unknown rather than the unconditional result.
            if (flagSettingMnemonic is not null || baseMnem is "cmp" or "cmn" or "tst" or "teq"
                || baseMnem.StartsWith("vcmp", StringComparison.Ordinal))
            {
                if (condSuffix is not null)
                {
                    _flagKind = Arm32FlagKind.Unknown;
                    _flagL = _flagR = null;
                }
                else if (flagSettingMnemonic is not null and not ("subs" or "rsbs") && ops.Length >= 1
                         && ops[0] is not ("sp" or "pc")
                         && _regs.TryGetValue(ops[0], out var flagResult))
                {
                    _flagKind = Arm32FlagKind.ResultSignZero;
                    _flagL = flagResult;
                    _flagR = new ConstExpr(0, ValueKind.I4);
                }
            }

            if (skipCond is not null) skipCond.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        }

        private Expr ReadShiftedOperand(in Arm32Insn ins, string[] ops, int startIdx)
        {
            var rm = ReadOperand(ins, ops[startIdx], false);
            if (startIdx + 1 >= ops.Length) return rm;
            var shiftSpec = ops[startIdx + 1].Trim();
            if (shiftSpec.Equals("rrx", StringComparison.OrdinalIgnoreCase))
                return new BinaryExpr(CilOpCodes.Shr_Un, rm, new ConstExpr(1, ValueKind.I4), ValueKind.I4);
            var spIdx = shiftSpec.IndexOf(' ');
            if (spIdx <= 0) return rm;
            var shiftOp = shiftSpec[..spIdx].Trim().ToLowerInvariant();
            var amountExpr = ReadOperand(ins, shiftSpec[(spIdx + 1)..].Trim(), false);
            if (amountExpr is ConstExpr { Value: 0 }) return rm;

            if (rm is ConstExpr rc && amountExpr is ConstExpr ac)
            {
                var sh = (int)(ac.Value & 31);
                var v = shiftOp switch
                {
                    "lsl" => unchecked((int)((uint)rc.Value << sh)),
                    "lsr" => unchecked((int)((uint)rc.Value >> sh)),
                    "asr" => rc.Value >> sh,
                    "ror" => unchecked((int)(((uint)rc.Value >> sh) | ((uint)rc.Value << (32 - sh)))),
                    _ => rc.Value,
                };
                return new ConstExpr(v, ValueKind.I4);
            }
            if (shiftOp == "ror" && amountExpr is ConstExpr rac)
            {
                var sh = (int)(rac.Value & 31);
                var hiPart = new BinaryExpr(CilOpCodes.Shr_Un, rm, new ConstExpr(sh, ValueKind.I4), ValueKind.I4);
                var loPart = new BinaryExpr(CilOpCodes.Shl, rm, new ConstExpr(32 - sh, ValueKind.I4), ValueKind.I4);
                return new BinaryExpr(CilOpCodes.Or, hiPart, loPart, ValueKind.I4);
            }
            var cil = shiftOp switch
            {
                "lsl" => CilOpCodes.Shl,
                "asr" => CilOpCodes.Shr,
                _ => CilOpCodes.Shr_Un,
            };
            return new BinaryExpr(cil, rm, amountExpr, ValueKind.I4);
        }

        private Expr ReadFrameOrSlot(long key, ValueKind fallbackKind)
        {
            if (_pendingNewObjAtSlot.TryGetValue(key, out var pending))
                return pending;
            if (_constSlotValues.TryGetValue(key, out var constVal))
                return constVal;
            if (_blockLocalSlotValues.TryGetValue(key, out var localVal))
                return localVal;
            if (_frameAnalyzer.PromotedKeys.Contains(key))
                return new LocalExpr(GetOrCreatePromotedLocal(key, null, fallbackKind));
            if (_promotedLocals.TryGetValue(key, out var existingLoc))
                return new LocalExpr(existingLoc);
            return _slots.GetValueOrDefault(key) ?? new NativeExpr($"stack[0x{key:X}]", fallbackKind);
        }

        private Expr LoadMemory(ulong pc, string memStr, int size, bool isF, bool isD = false)
        {
            ParseMem(memStr, out var baseReg, out var idxReg, out var disp);
            if (baseReg == "pc")
            {
                var pcVal = PcVal(pc);
                if (idxReg is not null && ReadReg(idxReg) is ConstExpr cOff) disp = cOff.Value;
                var targetVa = unchecked((uint)((long)pcVal + disp));
                if (_v16Usages.TryGetValue(targetVa, out var vu1)) return UsageValue(vu1);
                if (_sym.TryGetUsage(targetVa, out var u)) return UsageValue(u);
                var rdr = _sym.Registration.Reader;
                if (isD && size == 8 && rdr.IsMapped(targetVa))
                {
                    var lo = rdr.ReadU32(targetVa);
                    var hi = rdr.IsMapped(targetVa + 4) ? rdr.ReadU32(targetVa + 4) : 0u;
                    var dVal = BitConverter.Int64BitsToDouble(unchecked((long)(((ulong)hi << 32) | lo)));
                    return new FloatExpr(dVal, false);
                }
                var val = rdr.IsMapped(targetVa) ? rdr.ReadU32(targetVa) : 0;
                if (idxReg is null && _v16Usages.TryGetValue(val, out var vu2)) return UsageValue(vu2);
                if (idxReg is null && _sym.TryGetUsage(val, out var u2)) return UsageValue(u2);
                if (idxReg is not null && rdr.IsWritableData(targetVa) && (_v16Usages.TryGetValue(val, out var vgu) ? vgu : (_sym.TryGetUsage(val, out var gu) ? gu : (MetadataUsage?)null)) is { } gotU)
                {
                    var ge = UsageValue(gotU);
                    _gotValues.Add(ge);
                    return ge;
                }
                return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
            }
            if (baseReg == "sp")
                return ProjectScalarFromStruct(ReadFrameOrSlot(disp - _spDelta, isD ? ValueKind.R8 : isF ? ValueKind.R4 : ValueKind.I4), size, isF, isD);

            var baseExpr = ReadReg(baseReg);
            if (baseExpr is ConstExpr cb)
            {
                var idxConst = idxReg is null ? 0L : (ReadReg(idxReg) is ConstExpr ic ? ic.Value : long.MinValue);
                if (idxConst != long.MinValue)
                {
                    var addr = unchecked((uint)(cb.Value + idxConst + disp));
                    if (_v16InitFlags.Contains(addr)) return new MarkerExpr(MarkerKind.InitFlag, -1, "init_flag");
                    if (idxReg is null && disp == 0 && _v16Usages.TryGetValue(addr, out var lu)) return UsageValue(lu);
                    if (_sym.TryGetUsage(addr, out var u)) return UsageValue(u);
                    var rdr = _sym.Registration.Reader;
                    if (idxReg is not null && size == 4 && rdr.IsMapped(addr))
                    {
                        var val = rdr.ReadU32(addr);
                        if (_v16InitFlags.Contains(val)) return new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{val:X}");
                        if (_v16Usages.TryGetValue(val, out var v16gu)) { var ge = UsageValue(v16gu); _gotValues.Add(ge); return ge; }
                        if (_sym.TryGetUsage(val, out var gu)) { var ge = UsageValue(gu); _gotValues.Add(ge); return ge; }
                        return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
                    }
                    if (idxReg is null && disp == 0 && size == 4 && rdr.IsMapped(addr) && !rdr.IsWritableData(addr))
                    {
                        var val = rdr.ReadU32(addr);
                        if (_v16Usages.TryGetValue(val, out var vlu)) return UsageValue(vlu);
                        if (_sym.TryGetUsage(val, out var vsu)) return UsageValue(vsu);
                        return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
                    }
                    if (size == 1 && rdr.IsWritableData(addr)) return new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{addr:X}");
                }
            }
            if (baseExpr is MarkerExpr { Marker: MarkerKind.TypeInfo } && idxReg is null && disp is 0xAD or 0x60 or 0xBF or 0x70)
                return new MarkerExpr(MarkerKind.InitFlag, -1, "cctor_guard");
            if (_gotValues.Contains(baseExpr) && disp == 0 && idxReg is null) return baseExpr;
            if (baseExpr is Array2DElementPtrExpr ptr2d && idxReg is null && disp == 0)
                return new Array2DGetExpr(ptr2d.Array, ptr2d.Idx0, ptr2d.Idx1, ptr2d.ElemType);
            if (baseExpr is StackAddrPlaceholder sp && idxReg is null)
                return ProjectScalarFromStruct(ReadFrameOrSlot(sp.Key + disp, isD ? ValueKind.R8 : isF ? ValueKind.R4 : ValueKind.I4), size, isF, isD);
            var idx = idxReg is null ? null : ReadReg(idxReg);
            return _mem.Load(baseExpr, idx, 1, disp, size)
                   ?? new NativeExpr($"*({baseExpr.Describe()}+0x{disp:X})", isD ? ValueKind.R8 : isF ? ValueKind.R4 : ValueKind.I4);
        }

        private Expr ProjectScalarFromStruct(Expr val, int size, bool isF, bool isD)
        {
            if (val.Kind == ValueKind.Struct && val.Type is not null
                && (size <= 4 || (size == 8 && (isD || isF)))
                && _mem.TypeDefOf(val.Type) is >= 0 and var td
                && _mem.StructField(val, td, 0) is { } fieldExpr)
            {
                return fieldExpr;
            }
            return val;
        }

        private void WriteFrameOrSlot(EmitContext ctx, long key, Expr value, int size)
        {
            if (value is NewObjExpr { IsMaterialized: false } newObj)
            {
                _constSlotValues.Remove(key);
                _pendingNewObjAtSlot[key] = newObj;
                _slots[key] = newObj;
                return;
            }
            _pendingNewObjAtSlot.Remove(key);

            if (value is ConstExpr ce && _frameAnalyzer.Slots.TryGetValue(key, out var si)
                && si.WriteCount <= 1 && !si.WrittenInLoop && !si.AddressTakenForCall)
            {
                _constSlotValues[key] = ce;
                _slots[key] = ce;
                return;
            }
            _constSlotValues.Remove(key);

            if (_frameAnalyzer.PromotedKeys.Contains(key) || _promotedLocals.ContainsKey(key))
            {
                var hintType = value is ConstExpr { Value: 0 } ? null : value.Type;
                if (hintType is null && size == 1) hintType = _f.Boolean;
                else if (hintType is null && value.Kind == ValueKind.R4) hintType = _f.Single;
                else if (hintType is null && value.Kind == ValueKind.R8) hintType = _f.Double;
                else if (hintType is null && value.Kind == ValueKind.I8) hintType = _f.Int64;
                else if (hintType is null && value is not ConstExpr { Value: 0 })
                    hintType = value.Kind == ValueKind.Ref ? _f.Object : _f.Int32;
                var loc = GetOrCreatePromotedLocal(key, hintType, value.Kind);
                if (value is ConstExpr { Value: 0 })
                {
                    var zeroIns = Expr.KindOf(loc.VariableType) switch
                    {
                        ValueKind.Ref => ctx.IL.Add(CilOpCodes.Ldnull),
                        ValueKind.R4 => ctx.IL.Add(CilOpCodes.Ldc_R4, 0f),
                        ValueKind.R8 => ctx.IL.Add(CilOpCodes.Ldc_R8, 0d),
                        ValueKind.I8 => ctx.IL.Add(CilOpCodes.Ldc_I8, 0L),
                        _ => ctx.IL.Add(CilOpCodes.Ldc_I4_0),
                    };
                    if (_promotedZeroOnly.GetValueOrDefault(key))
                        _zeroInits.Add((zeroIns, loc));
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                }
                else
                {
                    Expr.EmitAs(ctx, value, loc.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                }
                _slots[key] = new LocalExpr(loc);
                if (value is ConstExpr or MarkerExpr)
                    _blockLocalSlotValues[key] = value;
                else
                    _blockLocalSlotValues.Remove(key);
                return;
            }
            _blockLocalSlotValues.Remove(key);
            _slots[key] = value;
        }

        private void SnapshotMemoryReads(EmitContext ctx, Expr skipBase, Expr skipVal)
        {
            static bool NeedsSnapshot(Expr e) => e is IndirectExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr;
            var cache = new Dictionary<Expr, LocalExpr>(ReferenceEqualityComparer.Instance);
            LocalExpr Materialize(Expr e)
            {
                if (cache.TryGetValue(e, out var existing)) return existing;
                var t = e.Type ?? (e.Kind == ValueKind.R8 ? _f.Double : e.Kind == ValueKind.R4 ? _f.Single : e.Kind == ValueKind.I8 ? _f.Int64 : e.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                var loc = NewLocal(t);
                Expr.EmitAs(ctx, e, t);
                ctx.IL.Add(CilOpCodes.Stloc, loc);
                var le = new LocalExpr(loc);
                cache[e] = le;
                return le;
            }
            foreach (var k in _slots.Keys.ToList())
            {
                var e = _slots[k];
                if (!ReferenceEquals(e, skipBase) && !ReferenceEquals(e, skipVal) && NeedsSnapshot(e))
                    _slots[k] = Materialize(e);
            }
            foreach (var r in _regs.Keys.ToList())
            {
                var e = _regs[r];
                if (!ReferenceEquals(e, skipBase) && !ReferenceEquals(e, skipVal) && NeedsSnapshot(e))
                    _regs[r] = Materialize(e);
            }
        }

        private void StoreMemory(EmitContext ctx, in Arm32Insn ins, string memStr, int size, Expr value)
        {
            ParseMem(memStr, out var baseReg, out var idxReg, out var disp);
            if (baseReg == "sp")
            {
                WriteFrameOrSlot(ctx, disp - _spDelta, value, size);
                return;
            }
            var baseExpr = ReadReg(baseReg);
            if (baseExpr is ConstExpr or MarkerExpr) return;
            if (baseExpr is Array2DElementPtrExpr ptr2d && idxReg is null && disp == 0)
            {
                SnapshotMemoryReads(ctx, baseExpr, value);
                ptr2d.Array.Emit(ctx);
                Expr.EmitAs(ctx, ptr2d.Idx0, _f.Int32);
                Expr.EmitAs(ctx, ptr2d.Idx1, _f.Int32);
                Expr.EmitAs(ctx, value, ptr2d.ElemType);
                var arrSig = ptr2d.Array.Type as ArrayTypeSignature ?? new ArrayTypeSignature(ptr2d.ElemType, 2);
                var mr = new MemberReference(new TypeSpecification(arrSig), "Set",
                    MethodSignature.CreateInstance(_f.Void, [_f.Int32, _f.Int32, ptr2d.ElemType]));
                ctx.IL.Add(CilOpCodes.Call, mr);
                return;
            }
            if (baseExpr is StackAddrPlaceholder sp && idxReg is null)
            {
                WriteFrameOrSlot(ctx, sp.Key + disp, value, size);
                return;
            }
            if (idxReg is null && baseExpr.Kind == ValueKind.Ref && _mem.TypeDefOf(baseExpr.Type) is var ownerTd and >= 0)
            {
                if (_writtenStructSlice.Contains((ownerTd, disp))) return;
                if (value is FieldExpr { Instance: var srcStruct } && Expr.KindOf(srcStruct.Type) == ValueKind.Struct
                    && _mem.FindInstanceField(ownerTd, disp) is { } dstF && _mem.FieldRef(dstF) is { } dstFr
                    && _mem.FieldType(dstF, baseExpr.Type).FullName == srcStruct.Type?.FullName)
                {
                    baseExpr.Emit(ctx);
                    Expr.EmitAs(ctx, srcStruct, srcStruct.Type!);
                    ctx.IL.Add(CilOpCodes.Stfld, dstFr);
                    var structSz = _mem.ValueSize(srcStruct.Type!);
                    for (var off = 4; off < structSz; off += 4)
                        _writtenStructSlice.Add((ownerTd, disp + off));
                    return;
                }
            }
            var idx = idxReg is null ? null : ReadReg(idxReg);
            SnapshotMemoryReads(ctx, baseExpr, value);
            if (_mem.Store(ctx, baseExpr, idx, 1, disp, size, value)) return;
            Unsupported++;
            ctx.IL.Add(CilOpCodes.Ldstr, $"{ins.Mnemonic} {ins.Operands} ; value = {value.Describe()}");
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        }

        private void EmitCallTarget(EmitContext ctx, ulong targetVa)
        {
            if (_sym.Map.SymbolAt(targetVa) is not null)
            {
                var r0 = ReadReg("r0");
                var recvType = r0 is NewObjExpr no ? no.Type : r0 is AddressExpr ae ? ae.Target.Type : r0.Type;
                var td = _mem.TypeDefOf(recvType);
                var icfCtx = new IcfCallContext(
                    CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                    CallerMethodIndex: _shape.MethodIndex,
                    CrossCallerProfile: _helpers?.IcfProfile);
                var s = IcfResolver.Choose(_sym.Map.CandidatesAt(targetVa), td, _sym.Metadata, _sym.Registration, _sym.Names, ctx.InfoLog,
                    receiverIsNewObject: r0 is NewObjExpr { IsMaterialized: false },
                    receiverType: recvType, stubs: _stubs, module: _module,
                    context: icfCtx);
                if (s is not null && EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex)) return;
            }

            var helperKind = _classifier.ClassifyWithSymbol(targetVa, out var symName);
            switch (helperKind)
            {
                case Arm32HelperKind.ClassInit:
                {
                    var r0 = _regs.TryGetValue("r0", out var r0e) && r0e is MarkerExpr ? r0e : null;
                    Elided++;
                    ClobberVolatiles();
                    if (r0 is not null) _regs["r0"] = r0;
                    return;
                }
                case Arm32HelperKind.NullCheck or Arm32HelperKind.WriteBarrier
                    or Arm32HelperKind.V16MethodInfo or Arm32HelperKind.V16TypeInfo or Arm32HelperKind.V16StringLiteral
                    or Arm32HelperKind.V16Il2CppType or Arm32HelperKind.V16FieldInfo or Arm32HelperKind.ArrayElementStoreCheck:
                    Elided++;
                    ClobberVolatiles();
                    return;

                case Arm32HelperKind.IdentityPassThrough:
                {
                    var pass = ReadReg("r0");
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = pass;
                    return;
                }

                case Arm32HelperKind.ObjectNew:
                {
                    var r0 = ReadReg("r0");
                    if (ResolveTypeSigFromArg(r0, out var ot, out var otd))
                    {
                        Elided++;
                        ClobberVolatiles();
                        _regs["r0"] = new NewObjExpr(ot!, otd, new RegisterTracker(_body, _f));
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.ArrayNew:
                {
                    var r0 = ReadReg("r0");
                    var len = ReadReg("r1");
                    if (ResolveTypeSigFromArg(r0, out var arrSig, out _) && arrSig is SzArrayTypeSignature sz)
                    {
                        Elided++;
                        Expr.EmitAs(ctx, len, _f.Int32);
                        ctx.IL.Add(CilOpCodes.Newarr, Expr.TypeToken(sz.BaseType));
                        var arrLoc = NewLocal(sz);
                        ctx.IL.Add(CilOpCodes.Stloc, arrLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(arrLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.ArrayNew2:
                {
                    var r0 = ReadReg("r0");
                    var d0 = ReadReg("r1");
                    var d1 = ReadReg("r2");
                    if (ResolveTypeSigFromArg(r0, out var arrSig, out _) && arrSig is ArrayTypeSignature mdArr)
                    {
                        Elided++;
                        Expr.EmitAs(ctx, d0, _f.Int32);
                        Expr.EmitAs(ctx, d1, _f.Int32);
                        var ctor = new MemberReference(new TypeSpecification(mdArr), ".ctor",
                            MethodSignature.CreateInstance(_f.Void, [_f.Int32, _f.Int32]));
                        ctx.IL.Add(CilOpCodes.Newobj, ctor);
                        var arrLoc = NewLocal(mdArr);
                        ctx.IL.Add(CilOpCodes.Stloc, arrLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(arrLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.Array2DAddress:
                {
                    var arr = ReadReg("r0");
                    var i0 = ReadReg("r1");
                    var i1 = ReadReg("r2");
                    var elemType = arr.Type is ArrayTypeSignature a2 ? a2.BaseType : _f.Object;
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = new Array2DElementPtrExpr(arr, i0, i1, elemType);
                    return;
                }

                case Arm32HelperKind.InitObj:
                {
                    var tArg = ReadReg("r0");
                    var ptrArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var initType, out _))
                    {
                        Elided++;
                        if (ptrArg is StackAddrPlaceholder sp)
                        {
                            var loc = GetOrCreatePromotedLocal(sp.Key, initType, Expr.KindOf(initType));
                            if (initType is GenericParameterSignature || Expr.KindOf(initType) == ValueKind.Struct)
                            {
                                ctx.IL.Add(CilOpCodes.Ldloca, loc);
                                ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(initType));
                            }
                            else
                            {
                                EmitDefaultValueForType(ctx, initType);
                                ctx.IL.Add(CilOpCodes.Stloc, loc);
                            }
                        }
                        else if (ptrArg.Type is ByReferenceTypeSignature || ptrArg is AddressExpr)
                        {
                            ptrArg.Emit(ctx);
                            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(initType));
                        }
                        ClobberVolatiles();
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.Box:
                {
                    var tArg = ReadReg("r0");
                    var ptrArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var boxType, out _))
                    {
                        Elided++;
                        Expr val = ptrArg is StackAddrPlaceholder sp
                            ? ReadFrameOrSlot(sp.Key, Expr.KindOf(boxType))
                            : ptrArg;
                        Expr.EmitAs(ctx, val, boxType);
                        ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(boxType));
                        var boxLoc = NewLocal(_f.Object);
                        ctx.IL.Add(CilOpCodes.Stloc, boxLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(boxLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.Unbox or Arm32HelperKind.UnboxNullable:
                {
                    var obj = ReadReg("r0");
                    var tArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var valSig, out _))
                    {
                        Elided++;
                        Expr.EmitAs(ctx, obj, _f.Object);
                        ctx.IL.Add(CilOpCodes.Unbox_Any, Expr.TypeToken(valSig));
                        var unboxLoc = NewLocal(valSig);
                        ctx.IL.Add(CilOpCodes.Stloc, unboxLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new AddressExpr(new LocalExpr(unboxLoc));
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.IsInst or Arm32HelperKind.Castclass:
                {
                    var obj = ReadReg("r0");
                    var tArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var targetSig, out _))
                    {
                        Elided++;
                        Expr.EmitAs(ctx, obj, _f.Object);
                        ctx.IL.Add(helperKind == Arm32HelperKind.IsInst ? CilOpCodes.Isinst : CilOpCodes.Castclass, Expr.TypeToken(targetSig));
                        var resLoc = NewLocal(targetSig);
                        ctx.IL.Add(CilOpCodes.Stloc, resLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(resLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.IsAssignableFrom:
                {
                    // Runtime type check helper: the result is not modeled, so it stays visible
                    // residue instead of a fabricated constant false.
                    Unresolved++;
                    ClobberVolatiles();
                    _regs["r0"] = new NativeExpr("is_assignable_from", ValueKind.I4);
                    return;
                }

                case Arm32HelperKind.IndexOutOfRange:
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = new NewObjExpr(_module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "IndexOutOfRangeException").ToTypeSignature(false), null, new RegisterTracker(_body, _f));
                    return;

                case Arm32HelperKind.RaiseException:
                {
                    var ex = ReadReg("r0");
                    Elided++;
                    if (ex.Kind == ValueKind.Ref && ex.Type is not null && !ex.IsMarker)
                        ex.Emit(ctx);
                    else
                        ctx.IL.Add(CilOpCodes.Ldnull);
                    ClobberVolatiles();
                    ctx.IL.Add(CilOpCodes.Throw);
                    return;
                }

                case Arm32HelperKind.VirtInvoke:
                {
                    if (ReadReg("r0") is ConstExpr { Value: >= 0 and var slotLong })
                    {
                        var slot = (int)slotLong;
                        var obj = ReadReg("r1");
                        var td = _mem.TypeDefOf(obj.Type);
                        if (td >= 0 && VTableResolver.Resolve(_sym.Metadata, td, slot, _sym.Registration, _sym.Names) is { } vt)
                        {
                            if (EmitManagedCall(ctx, vt.MethodIndex, vt.SpecIndex, argOffset: 1))
                                return;
                        }
                    }
                    else if (ReadReg("r1") is ConstExpr { Value: >= 0 and var sretSlot })
                    {
                        var slot = (int)sretSlot;
                        var obj = ReadReg("r2");
                        var td = _mem.TypeDefOf(obj.Type);
                        if (td >= 0 && VTableResolver.Resolve(_sym.Metadata, td, slot, _sym.Registration, _sym.Names) is { } vt)
                        {
                            if (EmitManagedCall(ctx, vt.MethodIndex, vt.SpecIndex, argOffset: 2, sretWordOverride: 0))
                                return;
                        }
                    }
                    break;
                }

                case Arm32HelperKind.IfaceInvoke:
                {
                    if (ReadReg("r0") is ConstExpr { Value: >= 0 and var slotLong }
                        && ReadReg("r1") is MarkerExpr { Marker: MarkerKind.TypeInfo } ifaceM
                        && VTableResolver.Resolve(_sym.Metadata, ifaceM.Index, (int)slotLong, _sym.Registration, _sym.Names) is { } invT)
                    {
                        if (EmitManagedCall(ctx, invT.MethodIndex, invT.SpecIndex, argOffset: 2))
                            return;
                    }
                    break;
                }

                case Arm32HelperKind.Memset:
                {
                    var dst = ReadReg("r0");
                    var fill = ReadReg("r1");
                    if (fill is ConstExpr { Value: 0 } && dst is StackAddrPlaceholder sp && _promotedLocals.TryGetValue(sp.Key, out var loc))
                    {
                        EmitDefaultValueForType(ctx, loc.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, loc);
                        Elided++;
                    }
                    else
                    {
                        // The memory write is not modeled; keep it visible residue instead of
                        // eliding a side effect.
                        Unresolved++;
                        ctx.IL.Add(CilOpCodes.Ldstr, $"memset({dst.Describe()}, {fill.Describe()}, {ReadReg("r2").Describe()})");
                        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                    }
                    ClobberVolatiles();
                    _regs["r0"] = dst;
                    return;
                }

                case Arm32HelperKind.Memcpy:
                {
                    var dst = ReadReg("r0");
                    Unresolved++;
                    ctx.IL.Add(CilOpCodes.Ldstr, $"memcpy({dst.Describe()}, {ReadReg("r1").Describe()}, {ReadReg("r2").Describe()})");
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                    ClobberVolatiles();
                    _regs["r0"] = dst;
                    return;
                }

                case Arm32HelperKind.DivI32 or Arm32HelperKind.ModI32 or Arm32HelperKind.DivU32 or Arm32HelperKind.ModU32:
                {
                    var a = ReadReg("r0");
                    var b = ReadReg("r1");
                    var op = helperKind switch
                    {
                        Arm32HelperKind.DivI32 => CilOpCodes.Div,
                        Arm32HelperKind.ModI32 => CilOpCodes.Rem,
                        Arm32HelperKind.DivU32 => CilOpCodes.Div_Un,
                        _ => CilOpCodes.Rem_Un,
                    };
                    var expr = new BinaryExpr(op, a, b, ValueKind.I4);
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = expr;
                    return;
                }

                case Arm32HelperKind.DivI64 or Arm32HelperKind.ModI64 or Arm32HelperKind.DivU64 or Arm32HelperKind.ModU64:
                {
                    var isSigned = helperKind is Arm32HelperKind.DivI64 or Arm32HelperKind.ModI64;
                    var a64 = Combine64Pair(ReadReg("r0"), ReadReg("r1"));
                    var b64 = Combine64Pair(ReadReg("r2"), ReadReg("r3"));
                    var isDivMod = helperKind is Arm32HelperKind.DivI64 or Arm32HelperKind.DivU64;
                    var t64 = isSigned ? _f.Int64 : _f.UInt64;
                    var qLoc = NewLocal(t64);
                    var rLoc = NewLocal(t64);
                    Expr.EmitAs(ctx, a64, t64);
                    Expr.EmitAs(ctx, b64, t64);
                    if (isDivMod)
                    {
                        ctx.IL.Add(isSigned ? CilOpCodes.Div : CilOpCodes.Div_Un);
                        ctx.IL.Add(CilOpCodes.Stloc, qLoc);
                        // Also compute remainder into (r2, r3) per AAPCS __aeabi_ldivmod spec
                        Expr.EmitAs(ctx, a64, t64);
                        Expr.EmitAs(ctx, b64, t64);
                        ctx.IL.Add(isSigned ? CilOpCodes.Rem : CilOpCodes.Rem_Un);
                        ctx.IL.Add(CilOpCodes.Stloc, rLoc);
                        Elided++;
                        ClobberVolatiles();
                        var qe = new LocalExpr(qLoc);
                        var re = new LocalExpr(rLoc);
                        _regs["r0"] = new Half64Expr(qe, false);
                        _regs["r1"] = new Half64Expr(qe, true);
                        _regs["r2"] = new Half64Expr(re, false);
                        _regs["r3"] = new Half64Expr(re, true);
                    }
                    else
                    {
                        ctx.IL.Add(isSigned ? CilOpCodes.Rem : CilOpCodes.Rem_Un);
                        ctx.IL.Add(CilOpCodes.Stloc, rLoc);
                        Elided++;
                        ClobberVolatiles();
                        var re = new LocalExpr(rLoc);
                        _regs["r0"] = new Half64Expr(re, false);
                        _regs["r1"] = new Half64Expr(re, true);
                    }
                    return;
                }

                case Arm32HelperKind.ConstFloat when _classifier.TryGetConstFloatBits(targetVa, out var fBits):
                {
                    var fe = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)fBits)), true);
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = fe;
                    _regs["s0"] = fe;
                    return;
                }

                case Arm32HelperKind.CrtMath when symName is not null:
                {
                    if (TryEmitCrtMathCall(ctx, symName))
                        return;
                    break;
                }
            }

            if (_helpers?.KindOf(targetVa) is Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.WriteBarrier)
            {
                Elided++;
                ClobberVolatiles();
                return;
            }
            Unresolved++;
            var name = symName ?? _helpers?.ExportNames.GetValueOrDefault(targetVa) ?? $"sub_{targetVa - _sym.Registration.Reader.ImageBase:X}";
            ctx.IL.Add(CilOpCodes.Ldstr, name);
            Emit4Args(ctx);
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
            _regs["r0"] = StoreI64ToI32(ctx);
            ClobberVolatiles();
        }

        private bool TryEmitCrtMathCall(EmitContext ctx, string symName)
        {
            var isFloat32 = symName.EndsWith('f') && symName is not "modf" and not "erf";
            var argCount = Runtime.CrtMath.ArgCount(symName);
            if (argCount == 0) return false;
            // Softfp calling convention: float args live in r0, r1 (doubles in r0:r1, r2:r3).
            // The shared CRT table gives the expression its C semantics (fmod is the
            // truncating remainder, round is ties away from zero).
            var args = new Expr[argCount];
            for (var i = 0; i < argCount; i++)
            {
                args[i] = isFloat32
                    ? new ConvExpr(AsSingleExpr(ReadReg(i == 0 ? "r0" : "r1")), _f.Double)
                    : CombineDoublePair(ReadReg(i == 0 ? "r0" : "r2"), ReadReg(i == 0 ? "r1" : "r3"));
            }
            if (Runtime.CrtMath.BuildFromDoubleArgs(symName, args, _f) is not { } call) return false;
            if (isFloat32)
            {
                Expr.EmitAs(ctx, new ConvExpr(call, _f.Single), _f.Single);
                var loc = NewLocal(_f.Single);
                ctx.IL.Add(CilOpCodes.Stloc, loc);
                Elided++;
                ClobberVolatiles();
                _regs["r0"] = new LocalExpr(loc);
                _regs["s0"] = _regs["r0"];
            }
            else
            {
                Expr.EmitAs(ctx, call, _f.Double);
                var loc = NewLocal(_f.Double);
                ctx.IL.Add(CilOpCodes.Stloc, loc);
                Elided++;
                ClobberVolatiles();
                var de = new LocalExpr(loc);
                _regs["r0"] = new DoubleToHalfExpr(de, false);
                _regs["r1"] = new DoubleToHalfExpr(de, true);
                _regs["d0"] = de;
            }
            return true;
        }

        private static Expr AsSingleExpr(Expr e)
        {
            if (e.Kind == ValueKind.R4) return e;
            if (e is ConstExpr c) return new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)c.Value)), true);
            return e;
        }

        private bool ResolveTypeSigFromArg(Expr arg, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out TypeSignature? sig, out TypeDefinition? td)
        {
            sig = null;
            td = null;
            if (arg is MarkerExpr { Marker: MarkerKind.TypeInfo or MarkerKind.Klass or MarkerKind.Il2CppType } tm)
            {
                if (tm.Usage is { Kind: MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType } tu)
                    sig = _stubs.ToSig(_module, tu.Index);
                else if (tm.Index >= 0)
                    sig = _stubs.TypeRefFor(_module, tm.Index)?.ToTypeSignature(false);
                if (tm.Index >= 0)
                    td = _stubs.GetTypeDef(tm.Index);
                return sig is not null;
            }
            return false;
        }

        private static void EmitDefaultValueForType(EmitContext ctx, TypeSignature t)
        {
            switch (Expr.KindOf(t))
            {
                case ValueKind.Ref: ctx.IL.Add(CilOpCodes.Ldnull); break;
                case ValueKind.R4: ctx.IL.Add(CilOpCodes.Ldc_R4, 0f); break;
                case ValueKind.R8: ctx.IL.Add(CilOpCodes.Ldc_R8, 0d); break;
                case ValueKind.I8: ctx.IL.Add(CilOpCodes.Ldc_I8, 0L); break;
                default: ctx.IL.Add(CilOpCodes.Ldc_I4_0); break;
            }
        }

        private void ReplaceExprEverywhere(Expr oldExpr, Expr newExpr)
        {
            foreach (var k in _regs.Keys.ToList())
                if (ReferenceEquals(_regs[k], oldExpr))
                    _regs[k] = newExpr;
            foreach (var k in _slots.Keys.ToList())
                if (ReferenceEquals(_slots[k], oldExpr))
                    _slots[k] = newExpr;
            foreach (var k in _pendingNewObjAtSlot.Keys.ToList())
            {
                if (ReferenceEquals(_pendingNewObjAtSlot[k], oldExpr))
                    _pendingNewObjAtSlot.Remove(k);
            }
        }

        private IMethodDescriptor? DelegateCtorFor(NewObjExpr obj, IMethodDescriptor resolved)
        {
            if (resolved.Signature is not MethodSignature { ParameterTypes.Count: 2 } sig
                || sig.ParameterTypes[0].ElementType != ElementType.Object
                || sig.ParameterTypes[1].ElementType != ElementType.I) return null;
            if (resolved.DeclaringType is { } dt && dt.FullName == obj.Type.FullName) return null;
            return new MemberReference(obj.Type.ToTypeDefOrRef(), ".ctor", sig);
        }

        private IMethodDescriptor? FunctionPointer(MetadataUsage u) => u.Kind switch
        {
            MetadataUsageKind.MethodDef => _stubs.MethodRefFor(_module, u.Index),
            MetadataUsageKind.MethodRef when (uint)u.Index < (uint)_sym.Registration.MethodSpecs.Count =>
                _stubs.MethodRefFor(_module, _sym.Registration.MethodSpecs[u.Index].MethodDefinitionIndex, u.Index),
            _ => null,
        };

        private bool EmitManagedCall(EmitContext ctx, int methodIndex, int specIndex, int argOffset = 0, int? sretWordOverride = null)
        {
            if (methodIndex < 0 && specIndex >= 0 && specIndex < _sym.Registration.MethodSpecs.Count)
                methodIndex = _sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
            if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;

            Expr ReadArgWord(int pos, bool isFloatHint = false) =>
                pos < 4 ? ReadReg($"r{pos}") : (_slots.GetValueOrDefault(4L * (pos - 4) - _spDelta) ?? new ConstExpr(0, isFloatHint ? ValueKind.R4 : ValueKind.I4));

            var baseShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);
            var dummyThisWord = baseShape.IsStatic && _sym.Metadata.Version.StaticMethodsTakeDummyThis ? 1 : 0;
            var rPos = argOffset + (baseShape.HasReturnBuffer && sretWordOverride is null ? 1 : 0) + (baseShape.IsStatic ? dummyThisWord : 1);
            for (var p = 0; p < baseShape.Parameters.Count; p++)
            {
                var pt = baseShape.Parameters[p];
                var pk = Expr.KindOf(pt);
                if (pt is ByReferenceTypeSignature) rPos++;
                else if (pk is ValueKind.I8 or ValueKind.R8) { if ((rPos & 1) != 0) rPos++; rPos += 2; }
                else if (pk == ValueKind.Struct) rPos += Math.Max(1, (_mem.ValueSize(pt) + 3) / 4);
                else rPos++;
            }
            var miExpr = ReadArgWord(rPos);
            if (miExpr is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } mu }
                && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count && _sym.Registration.MethodSpecs[mu.Index].MethodDefinitionIndex == methodIndex)
                specIndex = mu.Index;

            var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
            if (target is null) return false;
            var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);

            var rIdx = argOffset;
            var retPtr = shape.HasReturnBuffer ? ReadArgWord(sretWordOverride ?? rIdx++) : null;
            var thisExpr = shape.IsStatic ? null : ReadArgWord(rIdx++);
            if (shape.IsStatic && _sym.Metadata.Version.StaticMethodsTakeDummyThis) rIdx++;
            CallEmitter.RebindReceiverGeneric(ref target, ref shape, thisExpr, _sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);

            // Collapse object_new + .ctor into `newobj T(...)`
            var isCtor = _sym.Metadata.GetString(_sym.Metadata.Methods[methodIndex].NameIndex) == ".ctor";
            if (thisExpr is NewObjExpr { IsMaterialized: false } inlined && isCtor
                && DelegateCtorFor(inlined, target) is null
                && inlined.Definition is not null && _stubs.GetMethodDef(methodIndex)?.DeclaringType != inlined.Definition)
            {
                // Derived constructor inlined: materialize the uninitialized allocation and let the
                // normal call path below run the base constructor with its real arguments.
                var mat = inlined.Materialize(ctx);
                ReplaceExprEverywhere(inlined, mat);
                thisExpr = mat;
            }
            var collapsingCtor = thisExpr is NewObjExpr { IsMaterialized: false } pendingNew && isCtor ? pendingNew : null;

            if (thisExpr is not null && collapsingCtor is null)
            {
                var baseTarget = target is MethodSpecification ms ? ms.Method : target;
                var declSig = baseTarget is MemberReference { Parent: TypeSpecification { Signature: { } ts } }
                    ? ts
                    : _stubs.TypeRefFor(_module, _sym.Metadata.Methods[methodIndex].DeclaringType)?.ToTypeSignature(shape.DeclaringIsValueType);
                if (shape.DeclaringIsValueType) new AddressExpr(thisExpr).Emit(ctx);
                else if (thisExpr is ConstExpr { Value: 0 }) ctx.IL.Add(CilOpCodes.Ldnull);
                else if (declSig is not null) Expr.EmitAs(ctx, thisExpr, declSig);
                else thisExpr.Emit(ctx);
            }

            for (var p = 0; p < shape.Parameters.Count; p++)
            {
                var pt = shape.Parameters[p];
                var pk = Expr.KindOf(pt);
                if (pt is ByReferenceTypeSignature br)
                {
                    var arg = ReadArgWord(rIdx++);
                    if (arg is StackAddrPlaceholder sp)
                    {
                        var refLoc = GetOrCreatePromotedLocal(sp.Key, br.BaseType, Expr.KindOf(br.BaseType));
                        arg = new AddressExpr(new LocalExpr(refLoc));
                    }
                    if (arg is AddressExpr { Target: not NativeExpr } || arg.Type is ByReferenceTypeSignature)
                        arg.Emit(ctx);
                    else
                        Expr.EmitAs(ctx, arg, pt);
                    continue;
                }
                if (pk is ValueKind.I8 or ValueKind.R8)
                {
                    if ((rIdx & 1) != 0) rIdx++;
                    var lo = ReadArgWord(rIdx++);
                    var hi = ReadArgWord(rIdx++);
                    var arg64 = pk == ValueKind.R8 ? CombineDoublePair(lo, hi) : Combine64Pair(lo, hi);
                    Expr.EmitAs(ctx, arg64, pt);
                    continue;
                }
                if (pk == ValueKind.Struct)
                {
                    var arg = ReadArgWord(rIdx);
                    var wordCount = Math.Max(1, (_mem.ValueSize(pt) + 3) / 4);
                    if (arg is FieldExpr { Instance: var srcStruct } && srcStruct.Type?.FullName == pt.FullName)
                    {
                        arg = srcStruct;
                    }
                    else if (pt.FullName is "UnityEngine.Vector2" or "UnityEngine.Vector3" or "UnityEngine.Vector4" or "UnityEngine.Quaternion" or "UnityEngine.Color"
                        && wordCount is 2 or 3 or 4)
                    {
                        var lanes = new List<Expr>(wordCount);
                        var allFloat = true;
                        for (var c = 0; c < wordCount; c++)
                        {
                            var raw = ReadArgWord(rIdx + c, isFloatHint: true);
                            var fl = PackedFloatHelpers.AsFloat32(raw);
                            if (fl is null) { allFloat = false; break; }
                            lanes.Add(fl);
                        }
                        if (allFloat && PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx, pt, lanes))
                        {
                            rIdx += wordCount;
                            continue;
                        }
                    }
                    rIdx += wordCount;
                    Expr.EmitAs(ctx, arg, pt);
                    continue;
                }

                var arg1 = ReadArgWord(rIdx++, pk == ValueKind.R4);
                // Delegate (object, IntPtr method): MethodInfo* becomes ldftn
                if (pk == ValueKind.Native && arg1 is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } fnUsage } && FunctionPointer(fnUsage) is { } fnPtr)
                {
                    ctx.IL.Add(CilOpCodes.Ldftn, fnPtr);
                    continue;
                }
                if (pt.FullName == "System.RuntimeTypeHandle" && arg1 is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu }
                    && _stubs.ToSig(_module, tu.Index) is { } typeSig)
                {
                    ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(typeSig));
                    continue;
                }
                if (pt.FullName == "System.RuntimeFieldHandle" && arg1 is MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { } fu })
                {
                    IFieldDescriptor? fRef = null;
                    if (fu.Index < 0)
                    {
                        var absIdx = fu.Index & int.MaxValue;
                        var td = _sym.Metadata.Fields.Length > 0 && (uint)absIdx < (uint)_sym.Metadata.Fields.Length
                            ? Enumerable.Range(0, _sym.Metadata.TypeDefinitions.Length).FirstOrDefault(ti =>
                            {
                                var def = _sym.Metadata.TypeDefinitions[ti];
                                return absIdx >= def.FieldStart && absIdx < def.FieldStart + def.FieldCount;
                            }, -1)
                            : -1;
                        if (td >= 0) fRef = _stubs.FieldRefFor(_module, absIdx, td);
                    }
                    else
                    {
                        fRef = _mem.ResolveFieldRefDescriptor(fu.Index);
                    }
                    if (fRef is not null)
                    {
                        ctx.IL.Add(CilOpCodes.Ldtoken, fRef);
                        continue;
                    }
                }
                if (pk == ValueKind.R4 && arg1 is ConstExpr cFloatBits && cFloatBits.Value != 0)
                    arg1 = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cFloatBits.Value)), true);
                Expr.EmitAs(ctx, arg1, pt);
            }

            if (collapsingCtor is not null)
            {
                var ctorTarget = DelegateCtorFor(collapsingCtor, target) ?? target;
                if (collapsingCtor.Type is GenericInstanceTypeSignature pgi
                    && (ctorTarget.DeclaringType is not TypeSpecification { Signature: var cts } || !SignatureComparer.Default.Equals(cts, pgi)))
                {
                    ctorTarget = new MemberReference(new TypeSpecification(pgi), ctorTarget.Name, ctorTarget.Signature as MethodSignature);
                }
                ctx.IL.Add(CilOpCodes.Newobj, ctorTarget);
                ClobberVolatiles();
                var obj = NewLocal(collapsingCtor.Type);
                ctx.IL.Add(CilOpCodes.Stloc, obj);
                var rep = new LocalExpr(obj);
                ReplaceExprEverywhere(collapsingCtor, rep);
                return true;
            }

            ctx.IL.Add(!shape.IsStatic && !shape.DeclaringIsValueType && target.Name != ".ctor" ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
            ClobberVolatiles();

            var rk = Expr.KindOf(shape.ReturnType);
            if (rk == ValueKind.Void) return true;
            if (shape.HasReturnBuffer && retPtr is AddressExpr { Target: LocalExpr sretLocal }
                && SignatureComparer.Default.Equals(sretLocal.Local.VariableType, shape.ReturnType))
            {
                ctx.IL.Add(CilOpCodes.Stloc, sretLocal.Local);
                _regs["r0"] = new AddressExpr(new LocalExpr(sretLocal.Local));
                return true;
            }
            if (shape.HasReturnBuffer && retPtr is StackAddrPlaceholder rsp)
            {
                var local = NewLocal(shape.ReturnType);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                var td = _mem.TypeDefOf(shape.ReturnType);
                if (td >= 0)
                {
                    var le = new LocalExpr(local);
                    foreach (var fl in _mem.FieldsOf(td).Where(f => !f.IsStatic))
                        if (_mem.StructField(le, td, fl.Offset) is { } sf) _slots[rsp.Key + fl.Offset] = sf;
                }
                _regs["r0"] = new AddressExpr(new LocalExpr(local));
                return true;
            }
            var res = NewLocal(shape.ReturnType);
            ctx.IL.Add(CilOpCodes.Stloc, res);
            var resExpr = new LocalExpr(res);
            if (rk == ValueKind.I8)
            {
                _regs["r0"] = new Half64Expr(resExpr, false);
                _regs["r1"] = new Half64Expr(resExpr, true);
            }
            else if (rk == ValueKind.R8)
            {
                _regs["r0"] = new DoubleToHalfExpr(resExpr, false);
                _regs["r1"] = new DoubleToHalfExpr(resExpr, true);
                _regs["d0"] = resExpr;
            }
            else
            {
                _regs["r0"] = resExpr;
                if (rk == ValueKind.R4) _regs["s0"] = resExpr;
            }
            return true;
        }

        private Expr Combine64Pair(Expr lo, Expr hi)
        {
            if (lo is Half64Expr { Source: var s0, IsHigh: false } && hi is Half64Expr { Source: var s1, IsHigh: true } && ReferenceEquals(s0, s1))
                return s0;
            if (lo is ConstExpr lc && hi is ConstExpr hc)
                return new ConstExpr(unchecked((long)(((ulong)(uint)hc.Value << 32) | (uint)lc.Value)), ValueKind.I8);
            return new Pair64Expr(lo, hi);
        }

        private Expr CombineDoublePair(Expr lo, Expr hi)
        {
            if (lo is DoubleToHalfExpr { Source: var s0, IsHigh: false } && hi is DoubleToHalfExpr { Source: var s1, IsHigh: true } && ReferenceEquals(s0, s1))
                return s0;
            if (lo is ConstExpr lc && hi is ConstExpr hc)
            {
                var bits = unchecked((long)(((ulong)(uint)hc.Value << 32) | (uint)lc.Value));
                return new FloatExpr(BitConverter.Int64BitsToDouble(bits), false);
            }
            return new PairToDoubleExpr(lo, hi);
        }

        private void EmitReturn(EmitContext ctx)
        {
            var ret = _shape.ReturnType;
            var k = Expr.KindOf(ret);
            if (k == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
            if (_shape.HasReturnBuffer && _retBuf is not null) { ctx.IL.Add(CilOpCodes.Ldloc, _retBuf); ctx.IL.Add(CilOpCodes.Ret); return; }
            if (k == ValueKind.I8)
            {
                Expr.EmitAs(ctx, Combine64Pair(ReadReg("r0"), ReadReg("r1")), ret);
                ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            if (k == ValueKind.R8)
            {
                var dRet = _regs.TryGetValue("d0", out var d0) && d0.Kind == ValueKind.R8 ? d0 : CombineDoublePair(ReadReg("r0"), ReadReg("r1"));
                Expr.EmitAs(ctx, dRet, ret);
                ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            var retExpr = ReadReg(MethodShape.IsFloat(ret) && _regs.ContainsKey("s0") ? "s0" : "r0");
            if (k == ValueKind.R4 && retExpr is ConstExpr cr && cr.Value != 0)
                retExpr = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cr.Value)), true);
            Expr.EmitAs(ctx, retExpr, ret);
            ctx.IL.Add(CilOpCodes.Ret);
        }

        public void EmitDefaultReturn(EmitContext ctx)
        {
            var k = Expr.KindOf(_shape.ReturnType);
            if (k == ValueKind.I8) ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            else if (k == ValueKind.R4) ctx.IL.Add(CilOpCodes.Ldc_R4, 0f);
            else if (k == ValueKind.R8) ctx.IL.Add(CilOpCodes.Ldc_R8, 0d);
            else if (k == ValueKind.Ref) ctx.IL.Add(CilOpCodes.Ldnull);
            else if (k != ValueKind.Void) ctx.IL.Add(CilOpCodes.Ldc_I4_0);
            ctx.IL.Add(CilOpCodes.Ret);
        }

        private void SpillOut(EmitContext ctx, Block b)
        {
            _blockLocalSlotValues.Clear();
            var ex = _exit[b] = [];
            foreach (var (r, e) in _regs)
            {
                var preEntry = b.Successors
                    .Select(s => _entryLocals.TryGetValue(s, out var m) && m.TryGetValue(r, out var el) ? el : null)
                    .FirstOrDefault(el => el is not null);
                if (preEntry is not null)
                {
                    if (!(e is LocalExpr preLe && preLe.Local == preEntry))
                    {
                        JoinPhiHelpers.EmitPhiValue(ctx, e, preEntry.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, preEntry);
                    }
                    ex[r] = new LocalExpr(preEntry);
                    continue;
                }
                if (!RegisterTracker.IsStorable(e) || e is ArgExpr or ConstExpr or FloatExpr or StringExpr or StackAddrPlaceholder) { ex[r] = e; continue; }
                var t = e.Type ?? (e.Kind == ValueKind.R8 ? _f.Double : e.Kind == ValueKind.R4 ? _f.Single : e.Kind == ValueKind.I8 ? _f.Int64 : e.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                var spillKey = (r, e.Kind, t.FullName ?? "");
                if (!_spill.TryGetValue(spillKey, out var l)) { l = NewLocal(t); _spill[spillKey] = l; }
                if (e is LocalExpr le && le.Local == l) { ex[r] = e; continue; }
                if (!JoinPhiHelpers.AreCompatiblePhiTypes(l.VariableType, t, e, _mem))
                {
                    ex[r] = e;
                    continue;
                }
                Expr.EmitAs(ctx, e, l.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, l);
                ex[r] = new LocalExpr(l);
            }
            _exitAnchors[b] = (ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null);
        }

        private void SpliceArm32PhiStore(EmitContext ctx, Block pred, Expr val, CilLocalVariable phiLocal)
        {
            var tempBody = new CilMethodBody();
            var tempCtx = new EmitContext(tempBody.Instructions, ctx.Module, ctx.Intrinsics)
            {
                Log = ctx.Log,
                InfoLog = ctx.InfoLog,
            };
            JoinPhiHelpers.EmitPhiValue(tempCtx, val, phiLocal.VariableType);
            tempBody.Instructions.Add(CilOpCodes.Stloc, phiLocal);
            var insList = tempBody.Instructions.ToArray();
            var anchor = _exitAnchors[pred].Anchor;
            var insertIdx = anchor is null ? 0 : -1;
            if (anchor is not null)
            {
                for (var i = 0; i < ctx.IL.Count; i++)
                    if (ReferenceEquals(ctx.IL[i], anchor)) { insertIdx = i + 1; break; }
                if (insertIdx < 0) insertIdx = ctx.IL.Count;
            }
            foreach (var ins in insList)
                ctx.IL.Insert(insertIdx++, ins);
            if (insList.Length > 0)
                _exitAnchors[pred] = (ctx, insList[^1]);
        }

        private static bool SameValue(Expr a, Expr b) => ReferenceEquals(a, b) || (a, b) switch
        {
            (LocalExpr x, LocalExpr y) => x.Local == y.Local,
            (ConstExpr x, ConstExpr y) => x.Value == y.Value && x.Kind == y.Kind,
            (FloatExpr x, FloatExpr y) => x.Value.Equals(y.Value) && x.Kind == y.Kind,
            (StringExpr x, StringExpr y) => x.Value == y.Value,
            (ArgExpr x, ArgExpr y) => x.Parameter == y.Parameter,
            (MarkerExpr x, MarkerExpr y) => x.Marker == y.Marker && x.Index == y.Index,
            (StackAddrPlaceholder x, StackAddrPlaceholder y) => x.Key == y.Key,
            (Half64Expr x, Half64Expr y) => x.IsHigh == y.IsHigh && SameValue(x.Source, y.Source),
            (DoubleToHalfExpr x, DoubleToHalfExpr y) => x.IsHigh == y.IsHigh && SameValue(x.Source, y.Source),
            _ => false,
        };

        private static List<string> ExpandVfpRegList(string listStr)
        {
            var inner = listStr.Trim().Trim('{', '}');
            var result = new List<string>();
            foreach (var part in inner.Split(','))
            {
                var tok = part.Trim();
                var dash = tok.IndexOf('-');
                if (dash > 0)
                {
                    var a = tok[..dash].Trim();
                    var b = tok[(dash + 1)..].Trim();
                    if (a.Length >= 2 && b.Length >= 2 && a[0] == b[0]
                        && int.TryParse(a[1..], out var start) && int.TryParse(b[1..], out var end)
                        && end >= start && end - start <= 32)
                    {
                        for (var k = start; k <= end; k++) result.Add($"{a[0]}{k}");
                        continue;
                    }
                }
                if (tok.Length > 0) result.Add(tok);
            }
            return result;
        }

        private Expr BuildBranchCondition(in Arm32Insn ins, string cond)
        {
            if (cond is "cbz" or "cbnz")
            {
                var rName = ins.Operands.Split(',')[0].Trim();
                var rv = ReadReg(rName);
                if (rv is MarkerExpr { Marker: MarkerKind.InitFlag }) return rv;
                return new CompareExpr(cond == "cbz" ? Condition.Eq : Condition.Ne, rv, new ConstExpr(0, rv.Kind == ValueKind.Ref ? ValueKind.Ref : ValueKind.I4));
            }
            if (_flagL is MarkerExpr { Marker: MarkerKind.InitFlag }) return _flagL;
            return Arm32Condition(_flagKind, _flagL, _flagR, cond);
        }

        private static bool IsRegisterName(string name) =>
            name.Length >= 2 && (name[0] is 'r' or 's' or 'd' or 'q')
            && name[1..].All(char.IsAsciiDigit);

        private Expr ReadOperand(in Arm32Insn ins, string text, bool preferFloat, bool isDouble = false)
        {
            text = text.Trim();
            if (text.StartsWith('#'))
            {
                var s = text.AsSpan(1).Trim();
                if (preferFloat && !s.StartsWith("0x", StringComparison.OrdinalIgnoreCase) && double.TryParse(s, NumberStyles.Float, CultureInfo.InvariantCulture, out var d))
                    return new FloatExpr(d, !isDouble);
                if (TryParseImm(text, out var imm))
                    return preferFloat ? new FloatExpr(imm, !isDouble) : new ConstExpr(imm, ValueKind.I4);
            }
            return ReadReg(text);
        }

        private Expr ReadReg(string name)
        {
            name = name.Trim();
            if (_regs.TryGetValue(name, out var e)) return e;
            return new NativeExpr(name, name.StartsWith('d') ? ValueKind.R8 : name.StartsWith('s') ? ValueKind.R4 : ValueKind.I4);
        }

        private Expr UsageValue(MetadataUsage u) => u.Kind switch
        {
            MetadataUsageKind.StringLiteral => new StringExpr(_sym.Metadata.GetStringLiteral(u.Index), _f.String),
            MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => new MarkerExpr(
                u.Kind == MetadataUsageKind.TypeInfo ? MarkerKind.TypeInfo : MarkerKind.Il2CppType,
                _sym.Registration.TryGetType(u.Index, out var t) ? _sym.Names.ResolveTypeDefIndex(t) : -1, _sym.DescribeUsage(u), usage: u),
            MetadataUsageKind.FieldInfo => new MarkerExpr(MarkerKind.FieldInfo, u.Index & int.MaxValue, "field", usage: u),
            _ => new MarkerExpr(MarkerKind.MethodInfo, u.Index, _sym.DescribeUsage(u), usage: u),
        };

        private ulong PcVal(ulong insAddr) => _isThumb ? ((insAddr + 4) & ~3UL) : (insAddr + 8);
        private LocalExpr StoreI64ToI32(EmitContext ctx) { var l = NewLocal(_f.Int64); ctx.IL.Add(CilOpCodes.Stloc, l); return new LocalExpr(l); }
        private void Emit4Args(EmitContext ctx)
        {
            for (var i = 0; i < 4; i++)
            {
                if (_regs.TryGetValue($"r{i}", out var e) && !e.IsMarker) Expr.EmitAs(ctx, e, _f.Int64);
                else ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            }
        }
        private void ClobberVolatiles()
        {
            foreach (var r in new[] { "r0", "r1", "r2", "r3", "r12", "s0", "s1", "s2", "s3", "d0", "d1" })
                _regs.Remove(r);
        }

        private static string StripConditionSuffix(string m, out string? cond)
        {
            cond = null;
            if (m.Length >= 5 && !IsNonCondMnemonic(m))
            {
                var tail = m[^2..];
                if (tail is "eq" or "ne" or "lt" or "le" or "gt" or "ge" or "hi" or "ls" or "hs" or "cs" or "lo" or "cc" or "mi" or "pl" or "vs" or "vc")
                {
                    cond = tail;
                    return m[..^2];
                }
            }
            return m;
        }

        private static string[] SplitArgs(string ops)
        {
            var result = new List<string>();
            var depth = 0;
            var start = 0;
            for (var i = 0; i < ops.Length; i++)
            {
                if (ops[i] is '[' or '{') depth++;
                else if (ops[i] is ']' or '}') depth--;
                else if (ops[i] == ',' && depth == 0) { result.Add(ops[start..i].Trim()); start = i + 1; }
            }
            if (start < ops.Length) result.Add(ops[start..].Trim());
            return [.. result];
        }

        private static void ParseMem(string memStr, out string baseReg, out string? indexReg, out long disp)
        {
            baseReg = "r0"; indexReg = null; disp = 0;
            var l = memStr.IndexOf('[');
            var r = memStr.IndexOf(']');
            if (l < 0 || r <= l) return;
            var inner = memStr[(l + 1)..r].Split(',');
            baseReg = inner[0].Trim();
            if (inner.Length >= 2)
            {
                var p1 = inner[1].Trim();
                if (TryParseImm(p1, out var imm)) disp = imm;
                else indexReg = p1;
            }
        }

        private static bool TryParseImm(string text, out long val)
        {
            val = 0;
            var s = text.AsSpan().Trim();
            if (s.StartsWith("#")) s = s[1..].Trim();
            var neg = s.StartsWith("-");
            if (neg) s = s[1..];
            var ok = s.StartsWith("0x", StringComparison.OrdinalIgnoreCase)
                ? long.TryParse(s[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out val)
                : long.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture, out val);
            if (ok && neg) val = -val;
            return ok;
        }
    }
}
