using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed record Arm64Insn(ulong Address, Arm64Instruction Ins);

internal sealed record Arm64JumpTable(int IndexReg, ulong[] Targets, ulong DefaultTargetVa);

internal sealed record Arm64InterfaceCall(int IfaceReg, int Slot, int CallReg, ulong SkipLdpVa,
    ulong SkipAddVa = 0, int ReceiverReg = -1, bool IsTail = false,
    int CountReg = -1, ulong CountLoadVa = 0);

internal sealed class Arm64Block(int start, ulong va)
{
    public int Start { get; } = start;
    public int End { get; set; }
    public ulong Va { get; } = va;
    public CilInstructionLabel Label { get; } = new();
    public List<Arm64Block> Successors { get; } = [];
    public List<Arm64Block> Predecessors { get; } = [];
    public HashSet<int> Use { get; } = [];
    public HashSet<int> Def { get; } = [];
    public HashSet<int> LiveIn { get; } = [];
    public HashSet<int> LiveOut { get; } = [];
    public HashSet<int> NonZeroDispRegs { get; } = [];
    public HashSet<int> WrittenOrEscapedRegs { get; } = [];
    public bool IsTrap { get; set; }
    public Arm64JumpTable? JumpTable { get; set; }
    public Arm64Block? InterfaceRedirect { get; set; }
    public Arm64InterfaceCall? InterfaceCall { get; set; }
}

/// <summary>
/// AAPCS64 (ARM64) native method lifter using the managed AsmArm64 decoder, lifting directly into
/// shared Unified IR expressions and CIL method bodies for Android arm64-v8a (and Switch NSO).
/// </summary>
public sealed class Arm64Lifter(NativeSymbolizer sym, StubAssemblyBuilder stubs, IDiagnosticSink sink,
    Runtime.RuntimeHelperMap? helpers = null, IReadOnlyDictionary<ulong, string>? symbolNames = null) : IMethodLifter
{
    private readonly Dictionary<string, int> _typeIndex = MemoryResolver.BuildTypeIndex(sym.Model);
    private readonly IReadOnlyDictionary<ulong, string>? _anchoredNames = BuildAnchoredNames(sym, symbolNames);

    // Exported runtime helpers are branch thunks; generated code
    // usually calls the implementation directly, where the name is
    // otherwise lost. Anchor each implementation to its export name
    // when exactly one runtime-API export thunks to it: two names
    // for one body would make the identity ambiguous, so a
    // conflicted implementation stays anonymous.
    internal static IReadOnlyDictionary<ulong, string>? BuildAnchoredNames(
        NativeSymbolizer sym, IReadOnlyDictionary<ulong, string>? symbolNames)
    {
        if (symbolNames is null) return null;
        var merged = new Dictionary<ulong, string>(symbolNames);
        var implNames = new Dictionary<ulong, string>();
        var conflicted = new HashSet<ulong>();
        foreach (var (va, name) in symbolNames)
        {
            if (!name.StartsWith("il2cpp_", StringComparison.Ordinal)) continue;
            // A branch thunk anchors its target directly; a call
            // wrapper (save link register, call, restore, return)
            // anchors its callee, and a branch thunk behind that
            // callee anchors the implementation behind both.
            var impl = Runtime.RuntimeHelperAnchors.Arm64BranchThunkTarget(
                sym.Registration.Reader.Slice(va, 12), va);
            if (impl is null
                && Runtime.RuntimeHelperAnchors.Arm64CallWrapperTarget(
                    sym.Registration.Reader.Slice(va, 28), va) is { } callee)
            {
                impl = callee;
                if (Runtime.RuntimeHelperAnchors.Arm64BranchThunkTarget(
                        sym.Registration.Reader.Slice(callee, 12), callee) is { } behind
                    && behind != callee)
                {
                    if (implNames.TryGetValue(behind, out var behindExisting) && behindExisting != name)
                        conflicted.Add(behind);
                    else
                        implNames[behind] = name;
                }
            }
            if (impl is null || impl == va) continue;
            if (implNames.TryGetValue(impl.Value, out var existing) && existing != name)
                conflicted.Add(impl.Value);
            else
                implNames[impl.Value] = name;
        }
        foreach (var (impl, name) in implNames)
            if (!conflicted.Contains(impl))
                merged.TryAdd(impl, name);
        return merged;
    }
    private readonly ConcurrentDictionary<ulong, Arm64HelperKind> _helperCache = SeedHelperCache(sym, symbolNames);
    private readonly IcfCrossCallerProfile _icfProfile = BuildIcfProfile(sym);

    // Cross-caller profile for folded direct-call targets: caller
    // assembly/namespace/type and return-register use per site. Evidence
    // only; identity still needs the resolver's discriminating margin.
    private static IcfCrossCallerProfile BuildIcfProfile(NativeSymbolizer sym)
    {
        var profile = new IcfCrossCallerProfile();
        try
        {
            var callers = sym.Map.Symbols.Values.Where(s => s.MethodSpecIndex < 0)
                .GroupBy(s => s.Va).Select(g => g.OrderBy(s => s.MethodIndex).First())
                .OrderBy(s => s.Va).ToList();
            var reader = sym.Registration.Reader;
            Parallel.ForEach(callers, caller =>
            {
                var (start, end) = sym.Map.GetFunctionBounds(caller.Va, 0x10000);
                var code = reader.Slice(start, (int)Math.Min(end - start, 0x10000UL));
                var insns = Arm64TraitCensus.Decode(code, start);
                var callerTd = (uint)caller.MethodIndex < (uint)sym.Metadata.Methods.Length
                    ? sym.Metadata.Methods[caller.MethodIndex].DeclaringType : -1;
                for (var i = 0; i < insns.Count; i++)
                {
                    if (insns[i].Ins.Mnemonic != Arm64Mnemonic.BL) continue;
                    var target = BranchTarget(insns[i].Address, insns[i].Ins, 0);
                    if (target == 0 || sym.Map.CandidatesAt(target).Count < 2) continue;
                    var stats = profile.GetOrAdd(target);
                    lock (stats)
                    {
                        stats.SiteCount++;
                        if (callerTd >= 0)
                        {
                            stats.CallerTypeDefCounts.AddOrUpdate(callerTd, 1, (_, c) => c + 1);
                            var img = IcfResolver.ResolveImageIndex(sym.Metadata, callerTd);
                            if (img >= 0) stats.CallerAssemblyCounts.AddOrUpdate(img, 1, (_, c) => c + 1);
                            if ((uint)callerTd < (uint)sym.Metadata.TypeDefinitions.Length)
                            {
                                var ns = sym.Metadata.GetString(sym.Metadata.TypeDefinitions[callerTd].NamespaceIndex);
                                stats.CallerNamespaceCounts.AddOrUpdate(ns, 1, (_, c) => c + 1);
                            }
                        }
                        var defs = new List<int>();
                        var reads = new List<int>();
                        for (var k = i + 1; k < Math.Min(insns.Count, i + 9); k++)
                        {
                            defs.Clear(); reads.Clear();
                            ClassifyOperands(insns[k].Ins, defs, reads);
                            if (reads.Contains(0)) { stats.ReturnIntUsedCount++; break; }
                            if (reads.Contains(32)) { stats.ReturnFloatUsedCount++; break; }
                            if (defs.Contains(0) || defs.Contains(32)) { stats.ReturnUnusedCount++; break; }
                            if (insns[k].Ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                                or Arm64Mnemonic.RET or Arm64Mnemonic.B or Arm64Mnemonic.BR) break;
                        }
                    }
                }
            });
        }
        catch
        {
            // Profile evidence is an identification aid, never a lift blocker.
        }
        return profile;
    }

    // Trait-census elision seeds (singleton write-barrier/class-init
    // candidates) fill only addresses the body-shape classifier leaves
    // Unknown; body proof always wins over trait evidence.
    private static ConcurrentDictionary<ulong, Arm64HelperKind> SeedHelperCache(
        NativeSymbolizer sym, IReadOnlyDictionary<ulong, string>? symbolNames)
    {
        var cache = new ConcurrentDictionary<ulong, Arm64HelperKind>();
        try
        {
            var census = Arm64TraitCensus.Scan(sym, symbolNames);
            foreach (var (va, kind) in Arm64TraitCensus.ElisionSeeds(census))
            {
                var anchor = Arm64BlockTranslator.ClassifyNativeHelper(
                    sym.Registration.Reader, cache, va, symbolNames);
                if (anchor == Arm64HelperKind.Unknown) cache[va] = kind;
            }
        }
        catch
        {
            // Trait seeding is an identification aid, never a lift blocker.
        }
        return cache;
    }

    public bool SupportsParallelLifting => true;

    public LiftResult Lift(int methodIndex)
    {
        using var _abiScope = ArgumentLocations.Push(NativeAbi.SysV);
        var md = sym.Metadata;
        var image = stubs.ImageOfType(md.Methods[methodIndex].DeclaringType);
        if (image < 0) return new(methodIndex, false, 0, 0, 0, 0, 0, "no image");
        var stub = stubs.GetModule(image);
        var method = stubs.GetMethodDef(methodIndex);
        var va = sym.Map.GetMethodVa(methodIndex);
        var donorSpec = -1;
        if (va == 0 && method is not null && !method.IsAbstract
            && !StubAssemblyBuilder.IsDelegateRuntimeMethod(method)
            && sym.Map.TryGetGenericDonor(methodIndex, out var donorVa, out var specIdx))
        {
            // A generic definition has no code pointer of its own:
            // the shared instantiation body the address map ranked
            // as its donor is the definition's body, lifted in
            // definition form and reparameterised below. A generic
            // delegate definition stays a declaration: its donor
            // body is the runtime wrapper, not source logic.
            va = donorVa;
            donorSpec = specIdx;
            Diagnostics.ShapeCounters.Hit("arm64-generic-donor:hit");
        }
        if (method is null || va == 0 || method.IsAbstract) return new(methodIndex, false, 0, 0, 0, 0, 0, "no native code");

        var loc = (ulong ip) => new DiagnosticLocation { Rva = ip - sym.Registration.Reader.ImageBase, MethodName = sym.MethodName(methodIndex) };
        try
        {
            var (start, end) = sym.Map.GetFunctionBounds(va, 0x10000);
            var (_, fullEnd) = sym.Map.GetFunctionBoundsUncapped(va);
            var reader = sym.Registration.Reader;
            if (reader.TryGetRangeEnd(start, out var rangeEnd) && rangeEnd < fullEnd) fullEnd = rangeEnd;
            var totalBytes = fullEnd > start ? fullEnd - start : 0;
            var sliceLength = (int)Math.Min(Math.Min(end - start, 0x10000UL), (ulong)int.MaxValue);
            var code = reader.Slice(start, sliceLength);
            var capped = totalBytes > (ulong)sliceLength;
            var capUnread = capped ? (int)Math.Min(int.MaxValue, totalBytes - (ulong)sliceLength) : 0;
            var insns = DecodeFunction(reader, code, start, out var failedVa, out var failedBytesHex);
            var failedUnread = failedVa != 0
                ? (int)Math.Min(int.MaxValue, start + (ulong)sliceLength - failedVa)
                : 0;
            var unreadBytes = (int)Math.Min(int.MaxValue, (long)capUnread + failedUnread);
            if (failedVa != 0)
            {
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyFailed,
                    $"ARM64 decode failed at RVA 0x{failedVa - reader.ImageBase:X} (offset +0x{failedVa - start:X}): raw bytes [{failedBytesHex}]",
                    loc(failedVa));
            }
            if (capped)
            {
                sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.DisassemblyTruncated,
                    $"ARM64 disassembly truncated at 0x10000 byte limit: {capUnread} byte(s) unread",
                    loc(start));
            }
            if (insns.Count == 0)
                return new(methodIndex, false, 0, 0, 0, 0, 0, "empty function")
                {
                    Ledger = Provenance.LedgerBuilder.Unlifted(null, 0, Provenance.LedgerReasonCodes.LiftFailed,
                        "ARM64 disassembly produced no instructions", unreadBytes),
                };

            var blocks = BuildBlocks(insns, start, sym, _helperCache, symbolNames);
            ComputeLiveness(insns, blocks, start, end);
            var typeTests = Arm64TypeTestRecovery.Annotate(insns, blocks,
                (long)MemoryResolver.TypeHierarchyDepthOffset64For(md.Version.Major, sym.HasTypeObjectField),
                (long)MemoryResolver.TypeHierarchyOffset64For(md.Version.Major));

            var body = new CilMethodBody { InitializeLocals = true };
            var notes = new List<string>();
            var ctx = new EmitContext(body.Instructions, stub.Module, stub.Intrinsics) { Log = notes.Add };
            var mem = new MemoryResolver(md, sym.Model, sym.Registration, sym.Names, stubs, stub.Module, _typeIndex, pointerSize: 8, hasTypeObjectField: sym.HasTypeObjectField);
            var shape = MethodShape.Create(md, sym.Registration, stubs, mem, stub.Module, methodIndex, -1);
            var tr = new Arm64BlockTranslator(sym, stubs, stub.Module, method, shape, mem, body, helpers, loc, sink, notes, start, end, _helperCache, _anchoredNames, _icfProfile, typeTests);

            var order = TopologicalOrder(blocks);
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
                var nextInEmit = bi + 1 < order.Count ? order[bi + 1] : null;
                tr.TranslateBlock(ctx, insns, b, nextInEmit, emitted);
            }

            if (body.Instructions.Count == 0 || body.Instructions[^1].OpCode.Code is not (CilCode.Ret or CilCode.Throw or CilCode.Br))
                tr.EmitDefaultReturn(ctx);

            ProvenNullLocals.Apply(body, stub.Intrinsics);
            SlotWitnessPropagation.Apply(body, stub.Intrinsics, stub.Module,
                shape.Parameters, shape.IsStatic, mem.FirstFieldOfType, mem.FirstFieldPrimitive);
            body.Instructions.OptimizeMacros();
            if (donorSpec >= 0)
                GenericBodyReparameterizer.Apply(body, stub.Module, sym.Registration, stubs, donorSpec, method);
            method.CilMethodBody = body;
            stub.MarkLifted(methodIndex);

            return new LiftResult(methodIndex, true, insns.Count, body.Instructions.Count, tr.Unsupported, tr.Unresolved, tr.Elided, null)
            {
                Notes = notes,
                AliasNotes = ctx.AliasNotes,
                Ledger = Provenance.LedgerBuilder.FromCounts(null, insns.Count, tr.Unsupported, tr.Unresolved, tr.Elided,
                    unreadBytes: unreadBytes),
            };
        }
        catch (Exception ex)
        {
            StubAssemblyBuilder.SetPlaceholderBody(method);
            sink.Warn(DiagnosticCategory.Lifting, DiagnosticCodes.LiftFailed, $"ARM64 lifting failed: {ex.Message}", loc(va), ex);
            return new(methodIndex, false, 0, 0, 0, 0, 0, ex.Message);
        }
    }

    private static List<Arm64Insn> DecodeFunction(Binary.VirtualReader reader, ReadOnlySpan<byte> code, ulong startVa, out ulong failedVa, out string? failedBytesHex)
    {
        failedVa = 0;
        failedBytesHex = null;
        var list = new List<Arm64Insn>(code.Length / 4);
        var aligned = code.Length & ~3;
        var endVa = startVa + (ulong)aligned;
        var maxBranchTarget = startVa;
        var hasIndirectBranch = false;

        for (var off = 0; off < aligned; off += 4)
        {
            var raw = BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(off, 4));
            if (raw == 0) break;
            var ins = Arm64Instruction.Decode(raw);
            if (ins.Id == Arm64InstructionId.Invalid)
            {
                if (list.Count == 0 || !IsArm64Terminator(list[^1].Ins))
                {
                    failedVa = startVa + (ulong)off;
                    failedBytesHex = Convert.ToHexString(code.Slice(off, 4));
                }
                break;
            }
            var va = startVa + (ulong)off;
            if (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 1 && ins.GetOperand(0).Kind == Arm64OperandKind.Label)
            {
                var target = BranchTarget(va, ins, 0);
                if ((target < startVa || target >= endVa) && TryInlineCortexA53Veneer(reader, va, target, out var inlined))
                    ins = inlined;
            }
            list.Add(new Arm64Insn(va, ins));

            if (ins.Mnemonic == Arm64Mnemonic.BR)
            {
                hasIndirectBranch = true;
            }
            else if (ins.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
            {
                for (var oi = 0; oi < ins.OperandCount; oi++)
                {
                    if (ins.GetOperand(oi).Kind == Arm64OperandKind.Label)
                    {
                        var target = BranchTarget(va, ins, oi);
                        if (target >= startVa && target < endVa && target > maxBranchTarget)
                            maxBranchTarget = target;
                    }
                }
            }

            if (!hasIndirectBranch && va + 4 > maxBranchTarget && IsUnconditionalArm64Terminator(ins))
                break;
        }
        return list;
    }

    private static bool TryInlineCortexA53Veneer(Binary.VirtualReader reader, ulong callSiteVa, ulong veneerVa, out Arm64Instruction inlined)
    {
        inlined = default;
        if (!reader.IsMapped(veneerVa) || !reader.IsMapped(veneerVa + 7)) return false;
        var bytes = reader.Slice(veneerVa, 8);
        if (bytes.Length < 8) return false;
        var v0 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes[..4]));
        var v1 = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(bytes.Slice(4, 4)));
        if (v0.Id == Arm64InstructionId.Invalid || IsArm64Terminator(v0)) return false;
        if (v0.Mnemonic is Arm64Mnemonic.ADRP or Arm64Mnemonic.ADR) return false;
        if (v0.OperandCount >= 2 && v0.GetOperand(1).Kind == Arm64OperandKind.Label) return false;
        if (v1.Mnemonic != Arm64Mnemonic.B || v1.OperandCount != 1 || BranchTarget(veneerVa + 4, v1, 0) != callSiteVa + 4)
            return false;
        inlined = v0;
        return true;
    }

    private static bool IsUnconditionalArm64Terminator(Arm64Instruction ins) =>
        (ins.Mnemonic != Arm64Mnemonic.B || ins.OperandCount == 1) && IsArm64Terminator(ins);

    private static bool IsArm64Terminator(Arm64Instruction ins) =>
        ins.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.BRK or Arm64Mnemonic.UDF
        || ins.Mnemonic.ToString() is "RETAA" or "RETAB" or "BRAA" or "BRAB" or "BRAAZ" or "BRABZ" or "HLT";

    private static List<Arm64Block> BuildBlocks(List<Arm64Insn> insns, ulong funcStart, NativeSymbolizer sym,
        ConcurrentDictionary<ulong, Arm64HelperKind> helperCache, IReadOnlyDictionary<ulong, string>? symbolNames)
    {
        var indexAtVa = new Dictionary<ulong, int>(insns.Count);
        for (var i = 0; i < insns.Count; i++) indexAtVa[insns[i].Address] = i;
        var funcEnd = insns[^1].Address + 4;
        var effectiveEnd = insns.Count;
        while (effectiveEnd > 0 && insns[effectiveEnd - 1].Ins.Mnemonic == Arm64Mnemonic.NOP)
            effectiveEnd--;
        var reader = sym.Registration.Reader;

        bool IsTrapAt(ulong targetVa)
        {
            if (!indexAtVa.TryGetValue(targetVa, out var idx)) return false;
            var limit = Math.Min(effectiveEnd, idx + 10);
            var hasCall = false;
            var k = idx;
            for (; k < limit; k++)
            {
                var ins = insns[k].Ins;
                var m = ins.Mnemonic;
                if (m is Arm64Mnemonic.RET or Arm64Mnemonic.BR) return false;
                if (m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                    || (m == Arm64Mnemonic.B && ins.OperandCount == 2))
                    return false;
                if (m is Arm64Mnemonic.BRK or Arm64Mnemonic.UDF) return true;
                if (m == Arm64Mnemonic.BL)
                {
                    var target = BranchTarget(insns[k].Address, ins, 0);
                    if (sym.Map.SymbolAt(target) is not null) return false;
                    if (Arm64BlockTranslator.ClassifyNativeHelper(reader, helperCache, target, symbolNames) == Arm64HelperKind.NoReturn)
                        return true;
                    hasCall = true;
                    continue;
                }
                if (m == Arm64Mnemonic.B)
                {
                    var target = BranchTarget(insns[k].Address, ins, 0);
                    if (sym.Map.SymbolAt(target) is not null) return false;
                    if ((target < funcStart || target >= funcEnd)
                        && Arm64BlockTranslator.ClassifyNativeHelper(reader, helperCache, target, symbolNames) == Arm64HelperKind.NoReturn)
                        return true;
                    return false;
                }
            }
            return hasCall && k >= effectiveEnd;
        }

        bool IsMathErrnoBranch(int i)
        {
            if (i <= 0) return false;
            var ins = insns[i].Ins;
            if (ins.Mnemonic != Arm64Mnemonic.B || ins.OperandCount != 2) return false;
            if (((Arm64EnumOperand)ins.GetOperand(0)).AsConditional != Arm64ConditionalKind.VS) return false;
            var prev = insns[i - 1].Ins;
            return prev.Mnemonic is Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE
                && prev.OperandCount >= 2
                && prev.GetOperand(0).Kind == Arm64OperandKind.Register
                && prev.GetOperand(1).Kind == Arm64OperandKind.Register
                && RawRegKey(((Arm64RegisterOperand)prev.GetOperand(0)).Value) == RawRegKey(((Arm64RegisterOperand)prev.GetOperand(1)).Value);
        }

        bool IsColdInitFallthrough(int branchIdx, ulong targetVa)
        {
            if (!indexAtVa.TryGetValue(targetVa, out var targetIdx) || targetIdx <= branchIdx + 1 || targetIdx - branchIdx > 10)
                return false;
            var bi = insns[branchIdx].Ins;
            if (bi.Mnemonic is Arm64Mnemonic.TBNZ && bi.OperandCount >= 3 && ((Arm64ImmediateOperand)bi.GetOperand(1)).Value == 0)
            {
                var hasInitCall = false;
                for (var k = branchIdx + 1; k < targetIdx; k++)
                {
                    var km = insns[k].Ins.Mnemonic;
                    if (km is Arm64Mnemonic.RET or Arm64Mnemonic.BR or Arm64Mnemonic.B) return false;
                    if (km == Arm64Mnemonic.BL)
                    {
                        if (sym.Map.SymbolAt(BranchTarget(insns[k].Address, insns[k].Ins, 0)) is not null) return false;
                        hasInitCall = true;
                    }
                }
                return hasInitCall && insns[targetIdx - 1].Ins.Mnemonic == Arm64Mnemonic.STRB;
            }
            if (bi.Mnemonic == Arm64Mnemonic.TBZ && bi.OperandCount >= 3 && ((Arm64ImmediateOperand)bi.GetOperand(1)).Value == 1)
            {
                if (insns[targetIdx - 1].Ins.Mnemonic == Arm64Mnemonic.BL
                    && sym.Map.SymbolAt(BranchTarget(insns[targetIdx - 1].Address, insns[targetIdx - 1].Ins, 0)) is null
                    && Enumerable.Range(branchIdx + 1, targetIdx - branchIdx - 2).All(k =>
                        insns[k].Ins.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.CBNZ))
                    return true;
                if (targetIdx == branchIdx + 3
                    && insns[branchIdx + 1].Ins.Mnemonic == Arm64Mnemonic.LDR
                    && insns[branchIdx + 2].Ins.Mnemonic == Arm64Mnemonic.CBZ)
                {
                    var coldVa = BranchTarget(insns[branchIdx + 2].Address, insns[branchIdx + 2].Ins, 1);
                    if (indexAtVa.TryGetValue(coldVa, out var coldIdx)
                        && insns[coldIdx].Ins.Mnemonic == Arm64Mnemonic.BL
                        && sym.Map.SymbolAt(BranchTarget(insns[coldIdx].Address, insns[coldIdx].Ins, 0)) is null)
                        return true;
                }
            }
            if (bi.Mnemonic == Arm64Mnemonic.CBNZ)
            {
                if (insns[targetIdx - 1].Ins.Mnemonic != Arm64Mnemonic.BL) return false;
                if (sym.Map.SymbolAt(BranchTarget(insns[targetIdx - 1].Address, insns[targetIdx - 1].Ins, 0)) is not null) return false;
                for (var k = branchIdx + 1; k < targetIdx - 1; k++)
                {
                    var km = insns[k].Ins.Mnemonic;
                    if (km is not (Arm64Mnemonic.LDR or Arm64Mnemonic.CBNZ)) return false;
                    if (km == Arm64Mnemonic.CBNZ && BranchTarget(insns[k].Address, insns[k].Ins, 1) != targetVa) return false;
                }
                return true;
            }
            return false;
        }

        var leaders = new SortedSet<int> { 0 };
        var jumpTablesByBrIdx = new Dictionary<int, Arm64JumpTable>();
        for (var i = 0; i < insns.Count; i++)
        {
            var ins = insns[i].Ins;
            var pc = insns[i].Address;
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.B when ins.OperandCount == 2: // b.cond
                {
                    if (IsMathErrnoBranch(i)) break;
                    var target = BranchTarget(pc, ins, 1);
                    if (!IsTrapAt(target) && indexAtVa.TryGetValue(target, out var ti))
                    {
                        leaders.Add(ti);
                        if (i + 1 < insns.Count) leaders.Add(i + 1);
                    }
                    break;
                }
                case Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ:
                {
                    var target = BranchTarget(pc, ins, 1);
                    if (!IsTrapAt(target) && indexAtVa.TryGetValue(target, out var ti))
                    {
                        leaders.Add(ti);
                        if (i + 1 < insns.Count) leaders.Add(i + 1);
                    }
                    break;
                }
                case Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ:
                {
                    var target = BranchTarget(pc, ins, 2);
                    if (!IsTrapAt(target) && indexAtVa.TryGetValue(target, out var ti))
                    {
                        leaders.Add(ti);
                        if (i + 1 < insns.Count) leaders.Add(i + 1);
                    }
                    break;
                }
                case Arm64Mnemonic.B when ins.OperandCount == 1:
                {
                    var target = BranchTarget(pc, ins, 0);
                    if (indexAtVa.TryGetValue(target, out var ti)) leaders.Add(ti);
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                    break;
                }
                case Arm64Mnemonic.BR:
                {
                    if (TryDecodeJumpTable(insns, i, indexAtVa, reader) is { } jt)
                    {
                        jumpTablesByBrIdx[i] = jt;
                        foreach (var tVa in jt.Targets)
                            if (indexAtVa.TryGetValue(tVa, out var ti)) leaders.Add(ti);
                        if (jt.DefaultTargetVa != 0 && !IsTrapAt(jt.DefaultTargetVa) && indexAtVa.TryGetValue(jt.DefaultTargetVa, out var di))
                            leaders.Add(di);
                    }
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                    break;
                }
                case Arm64Mnemonic.RET or Arm64Mnemonic.BRK or Arm64Mnemonic.UDF:
                    if (i + 1 < insns.Count) leaders.Add(i + 1);
                    break;
            }
        }

        var leaderList = leaders.ToList();
        var blocks = new List<Arm64Block>(leaderList.Count);
        var blockAtVa = new Dictionary<ulong, Arm64Block>(leaderList.Count);
        for (var bi = 0; bi < leaderList.Count; bi++)
        {
            var start = leaderList[bi];
            var end = bi + 1 < leaderList.Count ? leaderList[bi + 1] : insns.Count;
            var b = new Arm64Block(start, insns[start].Address) { End = end };
            if (end > start && jumpTablesByBrIdx.TryGetValue(end - 1, out var jt))
                b.JumpTable = jt;
            blocks.Add(b);
            blockAtVa[b.Va] = b;
        }

        // Mark cold trap blocks first so no unconditional or fallthrough edge ever targets a skipped trap block.
        foreach (var b in blocks)
        {
            if (b.End <= b.Start || b == blocks[0]) continue;
            var lastIdx = b.End - 1;
            if (lastIdx - b.Start <= 8 && IsTrapAt(b.Va))
                b.IsTrap = true;
        }

        for (var bi = 0; bi < blocks.Count; bi++)
        {
            var b = blocks[bi];
            if (b.End <= b.Start || b.IsTrap) continue;
            var lastIdx = b.End - 1;
            var last = insns[lastIdx];
            var m = last.Ins.Mnemonic;
            if (m == Arm64Mnemonic.BR && b.JumpTable is { } jt)
            {
                foreach (var tVa in jt.Targets.Distinct())
                {
                    if (blockAtVa.TryGetValue(tVa, out var tb) && !tb.IsTrap && !IsTrapAt(tVa))
                        b.Successors.Add(tb);
                }
                if (jt.DefaultTargetVa != 0 && blockAtVa.TryGetValue(jt.DefaultTargetVa, out var db) && !db.IsTrap && !IsTrapAt(jt.DefaultTargetVa) && !b.Successors.Contains(db))
                    b.Successors.Add(db);
                continue;
            }
            if (m is Arm64Mnemonic.RET or Arm64Mnemonic.BR or Arm64Mnemonic.BRK or Arm64Mnemonic.UDF) continue;
            if (m == Arm64Mnemonic.B && last.Ins.OperandCount == 1)
            {
                var target = BranchTarget(last.Address, last.Ins, 0);
                if (target >= funcStart && target < funcEnd && blockAtVa.TryGetValue(target, out var tb) && !tb.IsTrap && !IsTrapAt(target))
                    b.Successors.Add(tb);
                continue;
            }
            ulong condTarget = 0;
            var isCond = false;
            if (m == Arm64Mnemonic.B && last.Ins.OperandCount == 2 && !IsMathErrnoBranch(lastIdx))
            { condTarget = BranchTarget(last.Address, last.Ins, 1); isCond = true; }
            else if (m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ) { condTarget = BranchTarget(last.Address, last.Ins, 1); isCond = true; }
            else if (m is Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ) { condTarget = BranchTarget(last.Address, last.Ins, 2); isCond = true; }

            var addedTarget = isCond && blockAtVa.TryGetValue(condTarget, out var cb) && !cb.IsTrap && !IsTrapAt(condTarget);
            if (addedTarget)
                b.Successors.Add(blockAtVa[condTarget]);
            if (bi + 1 < blocks.Count && !blocks[bi + 1].IsTrap && !(addedTarget && IsColdInitFallthrough(lastIdx, condTarget)))
                b.Successors.Add(blocks[bi + 1]);
        }

        CollapseInterfaceDiamonds(insns, blocks);

        var reachable = new HashSet<Arm64Block>();
        var q = new Queue<Arm64Block>();
        reachable.Add(blocks[0]);
        q.Enqueue(blocks[0]);
        while (q.Count > 0)
        {
            var cur = q.Dequeue();
            foreach (var s in cur.Successors)
                if (!s.IsTrap && reachable.Add(s)) q.Enqueue(s);
        }

        foreach (var b in blocks)
        {
            var definedHere = new HashSet<int>();
            for (var i = b.Start; i < b.End; i++)
            {
                var ins = insns[i].Ins;
                var m = ins.Mnemonic;
                for (var oi = 0; oi < ins.OperandCount; oi++)
                {
                    if (ins.GetOperand(oi).Kind != Arm64OperandKind.Memory) continue;
                    var acc = ((Arm64MemoryOperand)ins.GetOperand(oi)).Accessor;
                    var bk = RawRegKey(acc.BaseRegister);
                    if (acc.Immediate != 0 && acc.BaseRegister.Kind != Arm64RegisterKind.SP && bk >= 0)
                        b.NonZeroDispRegs.Add(bk);
                    if (bk >= 0 && bk != 99 && !definedHere.Contains(bk))
                    {
                        var isSimpleLoad = m is Arm64Mnemonic.LDR or Arm64Mnemonic.LDP or Arm64Mnemonic.LDUR
                            && !acc.IsPreIncrement
                            && (ins.OperandCount <= oi + 1 || ins.GetOperand(oi + 1).Kind != Arm64OperandKind.Immediate);
                        if (!isSimpleLoad)
                            b.WrittenOrEscapedRegs.Add(bk);
                    }
                    if (acc.HasIndexRegister)
                    {
                        var ik = RawRegKey(acc.IndexRegister);
                        if (ik >= 0 && ik != 99 && !definedHere.Contains(ik)) b.WrittenOrEscapedRegs.Add(ik);
                    }
                }
                var defs = new List<int>(2);
                var reads = new List<int>(4);
                ClassifyOperands(ins, defs, reads);
                foreach (var r in reads)
                {
                    if (!definedHere.Contains(r) && !(m is Arm64Mnemonic.LDR or Arm64Mnemonic.LDP or Arm64Mnemonic.LDUR))
                        b.WrittenOrEscapedRegs.Add(r);
                }
                if (m is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                {
                    for (var r = 0; r <= 7; r++)
                        if (!definedHere.Contains(r)) b.WrittenOrEscapedRegs.Add(r);
                    for (var r = 0; r <= 18; r++) definedHere.Add(r);
                }
                else if (m == Arm64Mnemonic.RET && !definedHere.Contains(0))
                    b.WrittenOrEscapedRegs.Add(0);
                foreach (var d in defs) definedHere.Add(d);
            }
            if (reachable.Contains(b))
                foreach (var s in b.Successors.Distinct())
                    s.Predecessors.Add(b);
        }
        return blocks;
    }

    // Interface-offset diamond collapse. The header tests the
    // interface_offsets_count, the loop compares each entry's interface
    // klass against the target interface register, the found (fast) block
    // and the runtime-helper (slow) block converge on one call block that
    // loads the invoke-data pair and calls through it. That convergence,
    // plus the interface identity in the compare register and the slot
    // carried by the slow path, is the dispatch proof; the helper itself
    // is never named. Two call-block codegen forms are recognised:
    //   classic: ldp xCall,xMethod,[x0] ... blr xCall
    //   variant: add x0,xKlassOff,#312 [got loads] ldp xCall,xMethod,[x0]
    //            mov x0,xReceiver [arg moves] blr|br xCall
    // where 312 is the vtable base offset within the klass and xKlassOff
    // is klass+interfaceOffset as left by either converging path. The
    // variant is only collapsed when x0 is restored from a receiver
    // register after the pair load (an adjustor delta on the restore, a
    // clobbered receiver register, or a slot disagreement
    // between the slow immediate, the fast offset arithmetic and the
    // pair-load displacement all decline, leaving visible residue).
    internal static void CollapseInterfaceDiamonds(List<Arm64Insn> insns, List<Arm64Block> blocks)
    {
        foreach (var hdr in blocks)
        {
            if (hdr.IsTrap || hdr.End - hdr.Start < 2 || hdr.Successors.Count != 2) continue;
            var last = insns[hdr.End - 1].Ins;
            if (last.Mnemonic is not (Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)) continue;

            // Header loads interface_offsets_count (ldrh w_, [rClass, #260..340]) before cbz -> slowBlock.
            var foundCountLoad = false;
            var countReg = -1;
            ulong countLoadVa = 0;
            var cbzReg = last.OperandCount >= 1 && last.GetOperand(0).Kind == Arm64OperandKind.Register
                ? RegKey((Arm64RegisterOperand)last.GetOperand(0)) : -1;
            for (var i = hdr.Start; i < hdr.End - 1; i++)
            {
                var ins = insns[i].Ins;
                if (ins.Mnemonic == Arm64Mnemonic.LDRH && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                    && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor is { BaseRegister.Kind: not Arm64RegisterKind.SP, Immediate: >= 260 and <= 340 } acc)
                {
                    foundCountLoad = true;
                    // The exact count place (interfaces_count /
                    // interface_offsets_count in the 64-bit layout)
                    // feeding the zero test, with no redefinition
                    // before it, is walk plumbing: the translator
                    // skips the load and never spills the count.
                    if (cbzReg >= 0 && acc.Immediate is 0x12C or 0x12E
                        && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                        && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == cbzReg
                        && !acc.HasIndexRegister && !acc.IsPreIncrement)
                    {
                        var redefined = false;
                        for (var j = i + 1; j < hdr.End - 1 && !redefined; j++)
                        {
                            var defs = new List<int>(2);
                            var reads = new List<int>(4);
                            ClassifyOperands(insns[j].Ins, defs, reads);
                            redefined = defs.Contains(cbzReg);
                        }
                        if (!redefined)
                        {
                            countReg = cbzReg;
                            countLoadVa = insns[i].Address;
                        }
                    }
                }
            }
            if (!foundCountLoad) continue;

            var slow = hdr.Successors[0];
            var loopInit = hdr.Successors[1];
            if (slow.IsTrap || loopInit.IsTrap || slow.Successors.Count != 1 || loopInit.Successors.Count != 1)
            { ShapeCounters.Hit("arm64-iface-diamond:decline:cfg-slow-init"); continue; }
            var callBlock = slow.Successors[0];
            var loopHead = loopInit.Successors[0];
            if (loopHead.Successors.Count != 2)
            { ShapeCounters.Hit("arm64-iface-diamond:decline:cfg-loop-head"); continue; }
            var fast = loopHead.Successors[0];
            var loopTail = loopHead.Successors[1];
            if (fast.Successors.Count != 1 || fast.Successors[0] != callBlock)
            { ShapeCounters.Hit("arm64-iface-diamond:decline:cfg-fast"); continue; }
            if (loopTail.Successors.Count != 2 || loopTail.Successors[0] != loopHead || loopTail.Successors[1] != slow)
            { ShapeCounters.Hit("arm64-iface-diamond:decline:cfg-loop-tail"); continue; }

            var ifaceReg = -1;
            for (var i = loopHead.Start; i < loopHead.End; i++)
            {
                var li = insns[i].Ins;
                if (li.Mnemonic == Arm64Mnemonic.CMP && li.OperandCount >= 2 && li.GetOperand(1).Kind == Arm64OperandKind.Register)
                    ifaceReg = RegKey((Arm64RegisterOperand)li.GetOperand(1));
            }
            var hasStride16 = false;
            for (var i = loopTail.Start; i < loopTail.End; i++)
            {
                var ti = insns[i].Ins;
                if (ti.Mnemonic == Arm64Mnemonic.ADD && ti.OperandCount >= 3 && ti.GetOperand(2).Kind == Arm64OperandKind.Immediate
                    && ((Arm64ImmediateOperand)ti.GetOperand(2)).Value == 16)
                    hasStride16 = true;
            }
            if (ifaceReg < 0 || !hasStride16 || callBlock.End - callBlock.Start < 2)
            { ShapeCounters.Hit($"arm64-iface-diamond:decline:cfg-iface-stride:iface{(ifaceReg >= 0 ? "yes" : "no")}:stride{(hasStride16 ? "yes" : "no")}"); continue; }

            void Decline(string reason) =>
                ShapeCounters.Hit($"arm64-iface-diamond:decline:{reason}");

            // Call-block prefix: optional vtable-base add and interleaved
            // GOT materialisation, then the invoke-data pair load through
            // x0. Anything else before the pair load declines.
            var ldpIdx = -1;
            ulong skipAddVa = 0;
            var prefixDefs = new HashSet<int>();
            var prefixOk = true;
            for (var i = callBlock.Start; i < callBlock.End; i++)
            {
                var ci = insns[i].Ins;
                if (ci.Mnemonic == Arm64Mnemonic.LDP && ci.OperandCount >= 3
                    && ci.GetOperand(2).Kind == Arm64OperandKind.Memory
                    && RawRegKey(((Arm64MemoryOperand)ci.GetOperand(2)).Accessor.BaseRegister) == 0)
                {
                    ldpIdx = i;
                    break;
                }
                var defs = new List<int>(2);
                var reads = new List<int>(4);
                ClassifyOperands(ci, defs, reads);
                var isVtableBaseAdd = ci.Mnemonic == Arm64Mnemonic.ADD && ci.OperandCount >= 3
                    && ci.GetOperand(0).Kind == Arm64OperandKind.Register
                    && RegKey((Arm64RegisterOperand)ci.GetOperand(0)) == 0
                    && ci.GetOperand(1).Kind == Arm64OperandKind.Register
                    && RegKey((Arm64RegisterOperand)ci.GetOperand(1)) > 0
                    && ci.GetOperand(2).Kind == Arm64OperandKind.Immediate
                    && ((Arm64ImmediateOperand)ci.GetOperand(2)).Value == 312;
                var isGotLoad = ci.Mnemonic is Arm64Mnemonic.ADRP or Arm64Mnemonic.LDR
                    && defs.Count == 1 && defs[0] > 0;
                var isImmMove = ci.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ
                    && ci.OperandCount >= 2 && ci.GetOperand(1).Kind == Arm64OperandKind.Immediate
                    && defs.Count == 1 && defs[0] > 0;
                if (isVtableBaseAdd && skipAddVa == 0)
                    skipAddVa = insns[i].Address;
                else if (!isGotLoad && !isImmMove)
                {
                    prefixOk = false;
                    break;
                }
                foreach (var d in defs) prefixDefs.Add(d);
            }
            if (!prefixOk || ldpIdx < 0)
            {
                Decline("call-prefix:"
                    + string.Join(",", Enumerable.Range(callBlock.Start,
                        Math.Min(8, callBlock.End - callBlock.Start))
                        .Select(i => insns[i].Ins.Mnemonic.ToString())));
                continue;
            }

            var ldp = insns[ldpIdx].Ins;
            var lane0 = ldp.GetOperand(0).Kind == Arm64OperandKind.Register
                ? RegKey((Arm64RegisterOperand)ldp.GetOperand(0)) : -1;
            var ldpImm = ((Arm64MemoryOperand)ldp.GetOperand(2)).Accessor.Immediate;
            if (lane0 <= 0 || ldpImm < 0 || ldpImm % 16 != 0)
            {
                Decline("pair-load");
                continue;
            }
            var ldpSlot = (int)(ldpImm / 16);

            // Between the pair load and the indirect call: an exact
            // receiver restore into x0 and argument moves. The call
            // register must be the pair's first lane or an exact copy of
            // it; a tail br must end the block.
            var callIdx = -1;
            var callReg = -1;
            var isTail = false;
            var receiverReg = -1;
            var defsBeforeRestore = new HashSet<int>(prefixDefs);
            var copies = new HashSet<int> { lane0 };
            var bodyOk = true;
            for (var i = ldpIdx + 1; i < callBlock.End; i++)
            {
                var ci = insns[i].Ins;
                if (ci.Mnemonic is Arm64Mnemonic.BLR or Arm64Mnemonic.BR)
                {
                    if (ci.OperandCount < 1 || ci.GetOperand(0).Kind != Arm64OperandKind.Register
                        || !copies.Contains(RegKey((Arm64RegisterOperand)ci.GetOperand(0)))
                        || (ci.Mnemonic == Arm64Mnemonic.BR && i != callBlock.End - 1))
                    {
                        bodyOk = false;
                        break;
                    }
                    callIdx = i;
                    callReg = RegKey((Arm64RegisterOperand)ci.GetOperand(0));
                    isTail = ci.Mnemonic == Arm64Mnemonic.BR;
                    break;
                }
                if (ci.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.B or Arm64Mnemonic.CBZ
                    or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.RET)
                {
                    bodyOk = false;
                    break;
                }
                var isRestore = ci.Mnemonic == Arm64Mnemonic.MOV && ci.OperandCount >= 2
                    && ci.GetOperand(0).Kind == Arm64OperandKind.Register
                    && RegKey((Arm64RegisterOperand)ci.GetOperand(0)) == 0
                    && ci.GetOperand(1).Kind == Arm64OperandKind.Register
                    && RegKey((Arm64RegisterOperand)ci.GetOperand(1)) > 0;
                if (isRestore && receiverReg < 0)
                {
                    receiverReg = RegKey((Arm64RegisterOperand)ci.GetOperand(1));
                    continue;
                }
                var defs = new List<int>(2);
                var reads = new List<int>(4);
                ClassifyOperands(ci, defs, reads);
                // Any other write to x0 (including an adjustor delta on
                // the receiver) or to the call-target lane destroys a
                // proof leg. The interface register may be reused by
                // argument moves: its marker is captured at block entry.
                if (defs.Contains(0) || defs.Contains(lane0))
                {
                    bodyOk = false;
                    break;
                }
                if (receiverReg < 0)
                    foreach (var d in defs) defsBeforeRestore.Add(d);
                if (ci.Mnemonic == Arm64Mnemonic.MOV && ci.OperandCount >= 2
                    && ci.GetOperand(0).Kind == Arm64OperandKind.Register
                    && ci.GetOperand(1).Kind == Arm64OperandKind.Register)
                {
                    var dst = RegKey((Arm64RegisterOperand)ci.GetOperand(0));
                    var src = RegKey((Arm64RegisterOperand)ci.GetOperand(1));
                    if (copies.Contains(src)) copies.Add(dst);
                    else copies.Remove(dst);
                }
            }
            if (!bodyOk || callIdx < 0)
            {
                Decline("call-body");
                continue;
            }
            // The variant overwrote x0 with the vtable base, so without
            // an exact restore the receiver provenance is gone. A restore
            // source clobbered earlier in the block is equally unproven.
            if (skipAddVa != 0 && receiverReg < 0)
            {
                Decline("no-restore");
                continue;
            }
            if (receiverReg >= 0 && (receiverReg == ifaceReg || receiverReg == lane0
                || defsBeforeRestore.Contains(receiverReg)))
            {
                Decline("receiver-clobbered");
                continue;
            }

            // Slot identity: the slow path carries it in w2 for the
            // helper; the fast path's constant offset arithmetic and the
            // pair-load displacement must agree with it (slot or slot*16
            // byte offset), never override it silently.
            var slowSlot = -1;
            var slowConflict = false;
            for (var i = slow.Start; i < slow.End; i++)
            {
                var si = insns[i].Ins;
                if (si.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ && si.OperandCount >= 2
                    && si.GetOperand(0).Kind == Arm64OperandKind.Register && RegKey((Arm64RegisterOperand)si.GetOperand(0)) == 2
                    && si.GetOperand(1).Kind == Arm64OperandKind.Immediate)
                {
                    var imm = (int)((Arm64ImmediateOperand)si.GetOperand(1)).Value;
                    if (slowSlot >= 0 && slowSlot != imm) slowConflict = true;
                    slowSlot = imm;
                }
            }
            var fastImms = new List<long>();
            for (var i = fast.Start; i < fast.End; i++)
            {
                var fi = insns[i].Ins;
                if (fi.Mnemonic == Arm64Mnemonic.ADD && fi.OperandCount >= 3 && fi.GetOperand(2).Kind == Arm64OperandKind.Immediate)
                {
                    var imm = ((Arm64ImmediateOperand)fi.GetOperand(2)).Value;
                    if (imm is > 0 and < 100) fastImms.Add(imm);
                }
            }
            int slot;
            if (slowConflict || slowSlot > 10000)
            {
                Decline("slot-conflict");
                continue;
            }
            if (ldpSlot > 0)
            {
                if (fastImms.Count > 0 || (slowSlot >= 0 && slowSlot != ldpSlot))
                {
                    Decline("slot-mismatch");
                    continue;
                }
                slot = ldpSlot;
            }
            else if (slowSlot >= 0)
            {
                if (fastImms.Any(imm => imm != slowSlot && imm != slowSlot * 16L))
                {
                    Decline("slot-mismatch");
                    continue;
                }
                slot = slowSlot;
            }
            else if (fastImms.Count == 0)
            {
                slot = 0;
            }
            else if (fastImms[^1] % 16 == 0)
            {
                // A lone multiple-of-16 fast offset is ambiguous between
                // a slot index and a slot byte offset without the slow
                // immediate to cross-check.
                Decline("slot-ambiguous");
                continue;
            }
            else
            {
                slot = (int)fastImms[^1];
            }

            ShapeCounters.Hit(
                $"arm64-iface-diamond:collapse:{(skipAddVa != 0 ? "variant" : "classic")}:{(isTail ? "tail-br" : "blr")}:slot{(slot <= 8 ? slot.ToString() : "large")}");
            hdr.Successors.Clear();
            hdr.Successors.Add(callBlock);
            hdr.InterfaceRedirect = callBlock;
            callBlock.InterfaceCall = new Arm64InterfaceCall(
                ifaceReg, slot, callReg, insns[ldpIdx].Address, skipAddVa, receiverReg, isTail,
                countReg, countLoadVa);
        }
    }

    private static List<Arm64Block> TopologicalOrder(List<Arm64Block> blocks)
    {
        var reachable = new HashSet<Arm64Block>();
        var queue = new Queue<Arm64Block>();
        reachable.Add(blocks[0]);
        queue.Enqueue(blocks[0]);
        while (queue.Count > 0)
        {
            var cur = queue.Dequeue();
            foreach (var s in cur.Successors)
                if (!s.IsTrap && reachable.Add(s)) queue.Enqueue(s);
        }
        return [.. blocks.Where(reachable.Contains)];
    }

    private static void ComputeLiveness(List<Arm64Insn> insns, List<Arm64Block> blocks, ulong funcStart, ulong funcEnd)
    {
        foreach (var b in blocks)
        {
            for (var i = b.Start; i < b.End; i++)
            {
                if (b.InterfaceCall is { } skipIc
                    && (insns[i].Address == skipIc.SkipLdpVa
                        || (skipIc.SkipAddVa != 0 && insns[i].Address == skipIc.SkipAddVa)))
                    continue;
                var ins = insns[i].Ins;
                // Mark register reads/writes conservatively across basic blocks.
                var defs = new List<int>(2);
                var reads = new List<int>(4);
                ClassifyOperands(ins, defs, reads);
                foreach (var r in reads) if (!b.Def.Contains(r)) b.Use.Add(r);
                foreach (var d in defs) b.Def.Add(d);
                var isTailCall = (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 1
                        && BranchTarget(insns[i].Address, ins, 0) is var bt && (bt < funcStart || bt >= funcEnd))
                    || (ins.Mnemonic == Arm64Mnemonic.BR && b.Successors.Count == 0);
                if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR || isTailCall)
                {
                    for (var r = 0; r <= 7; r++) if (!b.Def.Contains(r)) b.Use.Add(r);
                    for (var r = 32; r <= 39; r++) if (!b.Def.Contains(r)) b.Use.Add(r);
                    if (!b.Def.Contains(8)) b.Use.Add(8);
                    for (var r = 0; r <= 18; r++) b.Def.Add(r);
                    for (var r = 32; r <= 39; r++) b.Def.Add(r);
                }
                else if (ins.Mnemonic == Arm64Mnemonic.RET)
                {
                    if (!b.Def.Contains(0)) b.Use.Add(0);
                    for (var r = 32; r <= 35; r++) if (!b.Def.Contains(r)) b.Use.Add(r);
                }
            }
            if (b.JumpTable is { } jt && !b.Def.Contains(jt.IndexReg))
                b.Use.Add(jt.IndexReg);
            if (b.InterfaceCall is { } ic)
            {
                if (!b.Def.Contains(ic.IfaceReg)) b.Use.Add(ic.IfaceReg);
                if (!b.Def.Contains(0)) b.Use.Add(0);
                if (ic.ReceiverReg >= 0 && !b.Def.Contains(ic.ReceiverReg)) b.Use.Add(ic.ReceiverReg);
            }
        }
        bool changed;
        do
        {
            changed = false;
            for (var i = blocks.Count - 1; i >= 0; i--)
            {
                var b = blocks[i];
                foreach (var s in b.Successors)
                    foreach (var r in s.LiveIn)
                        changed |= b.LiveOut.Add(r);
                foreach (var r in b.Use) changed |= b.LiveIn.Add(r);
                foreach (var r in b.LiveOut)
                    if (!b.Def.Contains(r)) changed |= b.LiveIn.Add(r);
            }
        } while (changed);
        _ = funcStart;
        _ = funcEnd;
    }

    private static Arm64JumpTable? TryDecodeJumpTable(
        List<Arm64Insn> insns, int brIdx, Dictionary<ulong, int> indexAtVa, Binary.VirtualReader reader)
    {
        if (insns[brIdx].Ins.OperandCount < 1 || insns[brIdx].Ins.GetOperand(0).Kind != Arm64OperandKind.Register)
            return null;
        var targetReg = RegKey((Arm64RegisterOperand)insns[brIdx].Ins.GetOperand(0));
        if (targetReg < 0) return null;

        var earliest = brIdx;
        var floor = Math.Max(0, brIdx - 20);

        // 1. Optional `mov xTarget, xTmp` + `add xTarget, xBase, xOff(, shift/extend)`.
        var baseReg = -1;
        var offReg = -1;
        var addShift = 0;
        var addIdx = -1;
        for (var k = brIdx - 1; k >= floor; k--)
        {
            var ins = insns[k].Ins;
            var m = ins.Mnemonic;
            if (k < brIdx - 1 && (IsArm64Terminator(ins) || m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BL or Arm64Mnemonic.BLR))
                break;
            if (m == Arm64Mnemonic.MOV && ins.OperandCount == 2 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == targetReg)
            {
                targetReg = RegKey((Arm64RegisterOperand)ins.GetOperand(1));
                earliest = Math.Min(earliest, k);
                continue;
            }
            if (m == Arm64Mnemonic.ADD && ins.OperandCount >= 3 && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register && ins.GetOperand(2).Kind == Arm64OperandKind.Register
                && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == targetReg)
            {
                baseReg = RegKey((Arm64RegisterOperand)ins.GetOperand(1));
                offReg = RegKey((Arm64RegisterOperand)ins.GetOperand(2));
                if (ins.OperandCount >= 4)
                {
                    var op3 = ins.GetOperand(3);
                    if (op3.Kind == Arm64OperandKind.Shift) addShift = ((Arm64ShiftOperand)op3).Amount;
                    else if (op3.Kind == Arm64OperandKind.Extend) addShift = ((Arm64ExtendOperand)op3).Amount;
                }
                addIdx = k;
                earliest = Math.Min(earliest, k);
                break;
            }
        }
        if (addIdx < 0 || baseReg < 0 || offReg < 0) return null;

        // 2. Locate base address definition (`adr xBase, label` or `adrp + add`), offset load (`ldr* wOff, [xTable, xIdx]`),
        //    and table address (`adrp + add` or `adr`).
        ulong baseVa = 0;
        long baseAddImm = 0;
        var baseNeedsAdrp = false;
        var tableReg = -1;
        var idxReg = -1;
        var entrySize = 0;
        var isSigned = false;
        ulong tableVa = 0;
        long tableAddImm = 0;
        var tableNeedsAdrp = false;

        for (var k = addIdx - 1; k >= floor; k--)
        {
            var ins = insns[k].Ins;
            var pc = insns[k].Address;
            var m = ins.Mnemonic;
            if (IsArm64Terminator(ins) || m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
                break;

            if (baseVa == 0 && !baseNeedsAdrp && m == Arm64Mnemonic.ADR && ins.OperandCount >= 2
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == baseReg)
            {
                baseVa = BranchTarget(pc, ins, 1);
                earliest = Math.Min(earliest, k);
                continue;
            }
            if (baseVa == 0 && m == Arm64Mnemonic.ADD && ins.OperandCount >= 3
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == baseReg)
            {
                baseAddImm = ((Arm64ImmediateOperand)ins.GetOperand(2)).Value;
                if (ins.OperandCount >= 4 && ins.GetOperand(3).Kind == Arm64OperandKind.Shift)
                    baseAddImm <<= ((Arm64ShiftOperand)ins.GetOperand(3)).Amount;
                baseReg = RegKey((Arm64RegisterOperand)ins.GetOperand(1));
                baseNeedsAdrp = true;
                earliest = Math.Min(earliest, k);
                continue;
            }
            if (baseVa == 0 && m == Arm64Mnemonic.ADRP && ins.OperandCount >= 2
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == baseReg
                && ins.GetOperand(1).Kind == Arm64OperandKind.Label)
            {
                var lbl = (Arm64LabelOperand)ins.GetOperand(1);
                var page = (pc & ~0xFFFUL) + unchecked((ulong)lbl.Offset);
                baseVa = unchecked((ulong)((long)page + baseAddImm));
                baseNeedsAdrp = false;
                earliest = Math.Min(earliest, k);
                continue;
            }

            if (entrySize == 0 && m is Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDR
                && ins.OperandCount >= 2 && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == offReg)
            {
                var dstOp = (Arm64RegisterOperand)ins.GetOperand(0);
                var acc = ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor;
                if (acc.HasIndexRegister && acc.Immediate == 0)
                {
                    tableReg = RawRegKey(acc.BaseRegister);
                    idxReg = RawRegKey(acc.IndexRegister);
                    (entrySize, isSigned) = m switch
                    {
                        Arm64Mnemonic.LDRB => (1, false),
                        Arm64Mnemonic.LDRSB => (1, true),
                        Arm64Mnemonic.LDRH => (2, false),
                        Arm64Mnemonic.LDRSH => (2, true),
                        Arm64Mnemonic.LDRSW => (4, true),
                        Arm64Mnemonic.LDR when dstOp.Value.Kind == Arm64RegisterKind.W => (4, false),
                        _ => (0, false),
                    };
                    if (entrySize == 0) return null;
                    earliest = Math.Min(earliest, k);
                    continue;
                }
            }

            if (tableReg >= 0 && tableVa == 0)
            {
                if (!tableNeedsAdrp && m == Arm64Mnemonic.ADR && ins.OperandCount >= 2
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == tableReg)
                {
                    tableVa = BranchTarget(pc, ins, 1);
                    earliest = Math.Min(earliest, k);
                    continue;
                }
                if (!tableNeedsAdrp && m == Arm64Mnemonic.ADD && ins.OperandCount >= 3
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                    && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                    && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == tableReg)
                {
                    tableAddImm = ((Arm64ImmediateOperand)ins.GetOperand(2)).Value;
                    if (ins.OperandCount >= 4 && ins.GetOperand(3).Kind == Arm64OperandKind.Shift)
                        tableAddImm <<= ((Arm64ShiftOperand)ins.GetOperand(3)).Amount;
                    tableReg = RegKey((Arm64RegisterOperand)ins.GetOperand(1));
                    tableNeedsAdrp = true;
                    earliest = Math.Min(earliest, k);
                    continue;
                }
                if (m == Arm64Mnemonic.ADRP && ins.OperandCount >= 2
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == tableReg
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Label)
                {
                    var lbl = (Arm64LabelOperand)ins.GetOperand(1);
                    var page = (pc & ~0xFFFUL) + unchecked((ulong)lbl.Offset);
                    tableVa = unchecked((ulong)((long)page + tableAddImm));
                    tableNeedsAdrp = false;
                    earliest = Math.Min(earliest, k);
                    continue;
                }
            }
        }

        if (baseVa == 0 || tableVa == 0 || idxReg < 0 || entrySize == 0)
            return null;

        // 3. Locate the preceding `cmp wIdx, #maxVal` + `b.hi`/`b.hs defaultVa` bounds guard.
        ulong defaultVa = 0;
        var isHs = false;
        var guardBranchIdx = -1;
        var guardFloor = Math.Max(0, earliest - 12);
        for (var k = earliest - 1; k >= guardFloor; k--)
        {
            var ins = insns[k].Ins;
            var m = ins.Mnemonic;
            if (m == Arm64Mnemonic.B && ins.OperandCount == 2)
            {
                var cc = ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional;
                if (cc is Arm64ConditionalKind.HI or Arm64ConditionalKind.HS)
                {
                    defaultVa = BranchTarget(insns[k].Address, ins, 1);
                    isHs = cc == Arm64ConditionalKind.HS;
                    guardBranchIdx = k;
                    break;
                }
            }
            if (IsArm64Terminator(ins) || m is Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ)
                break;
        }
        if (guardBranchIdx < 0) return null;

        var maxVal = -1L;
        var cmpFloor = Math.Max(0, guardBranchIdx - 8);
        for (var k = guardBranchIdx - 1; k >= cmpFloor; k--)
        {
            var ins = insns[k].Ins;
            var m = ins.Mnemonic;
            if (m == Arm64Mnemonic.CMP && ins.OperandCount >= 2
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ins.GetOperand(1).Kind == Arm64OperandKind.Immediate
                && RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == idxReg)
            {
                maxVal = ((Arm64ImmediateOperand)ins.GetOperand(1)).Value;
                break;
            }
            if (m == Arm64Mnemonic.SUBS && ins.OperandCount >= 3
                && ins.GetOperand(0).Kind == Arm64OperandKind.Register && ((Arm64RegisterOperand)ins.GetOperand(0)).IsZeroRegister
                && ins.GetOperand(1).Kind == Arm64OperandKind.Register && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                && RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == idxReg)
            {
                maxVal = ((Arm64ImmediateOperand)ins.GetOperand(2)).Value;
                break;
            }
            if (IsArm64Terminator(ins) || m is Arm64Mnemonic.BL or Arm64Mnemonic.BLR or Arm64Mnemonic.CMP or Arm64Mnemonic.SUBS or Arm64Mnemonic.FCMP or Arm64Mnemonic.TST)
                break;
        }
        if (maxVal < 1 || maxVal > 511) return null;

        var count = isHs ? (int)maxVal : (int)maxVal + 1;
        if (count < 2 || count > 512) return null;
        var byteLen = count * entrySize;
        if (!reader.IsMapped(tableVa) || !reader.IsMapped(tableVa + (ulong)byteLen - 1))
            return null;
        var raw = reader.Slice(tableVa, byteLen);
        if (raw.Length < byteLen) return null;

        var targets = new ulong[count];
        for (var c = 0; c < count; c++)
        {
            var off = c * entrySize;
            long entry = entrySize switch
            {
                1 => isSigned ? unchecked((sbyte)raw[off]) : raw[off],
                2 => isSigned ? BinaryPrimitives.ReadInt16LittleEndian(raw.Slice(off, 2)) : BinaryPrimitives.ReadUInt16LittleEndian(raw.Slice(off, 2)),
                _ => isSigned ? BinaryPrimitives.ReadInt32LittleEndian(raw.Slice(off, 4)) : BinaryPrimitives.ReadUInt32LittleEndian(raw.Slice(off, 4)),
            };
            var tVa = unchecked((ulong)((long)baseVa + (entry << addShift)));
            if (!indexAtVa.ContainsKey(tVa)) return null;
            targets[c] = tVa;
        }
        return new Arm64JumpTable(idxReg, targets, defaultVa);
    }

    internal static void ClassifyOperands(in Arm64Instruction ins, List<int> defs, List<int> reads)
    {
        if (ins.OperandCount == 0) return;
        var m = ins.Mnemonic;
        var isStore = m is Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP;
        var isCompare = m is Arm64Mnemonic.CMP or Arm64Mnemonic.CMN or Arm64Mnemonic.TST or Arm64Mnemonic.FCMP or Arm64Mnemonic.FCMPE or Arm64Mnemonic.CCMP or Arm64Mnemonic.FCCMP;
        var isBranch = m is Arm64Mnemonic.B or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ or Arm64Mnemonic.BR or Arm64Mnemonic.BLR;
        var firstIsRead = isStore || isCompare || isBranch;
        // Accumulator forms read the destination lanes they overwrite.
        var firstIsAccumulator = m is Arm64Mnemonic.FMLA or Arm64Mnemonic.FMLS
            or Arm64Mnemonic.BIT or Arm64Mnemonic.BIF or Arm64Mnemonic.BSL;

        for (var oi = 0; oi < ins.OperandCount; oi++)
        {
            var op = ins.GetOperand(oi);
            if (op.Kind == Arm64OperandKind.Register)
            {
                var k = RegKey((Arm64RegisterOperand)op);
                if (k < 0 || k == 99) continue;
                if (oi == 0 && !firstIsRead)
                {
                    defs.Add(k);
                    if (firstIsAccumulator) reads.Add(k);
                }
                else if (m == Arm64Mnemonic.LDP && oi == 1) defs.Add(k);
                else reads.Add(k);
            }
            else if (op.Kind == Arm64OperandKind.Memory)
            {
                var acc = ((Arm64MemoryOperand)op).Accessor;
                var bk = RawRegKey(acc.BaseRegister);
                if (bk >= 0 && bk != 99)
                {
                    reads.Add(bk);
                    if (acc.IsPreIncrement || (ins.OperandCount > oi + 1 && ins.GetOperand(oi + 1).Kind == Arm64OperandKind.Immediate))
                        defs.Add(bk);
                }
                if (acc.HasIndexRegister)
                {
                    var ik = RawRegKey(acc.IndexRegister);
                    if (ik >= 0 && ik != 99) reads.Add(ik);
                }
            }
        }
    }

    internal static ulong BranchTarget(ulong pc, in Arm64Instruction ins, int opIndex)
    {
        if (opIndex >= ins.OperandCount) return 0;
        var op = ins.GetOperand(opIndex);
        if (op.Kind != Arm64OperandKind.Label) return 0;
        var lbl = (Arm64LabelOperand)op;
        return unchecked((ulong)((long)pc + lbl.Offset));
    }

    internal static int RegKey(in Arm64RegisterOperand rop) => rop.IsZeroRegister ? -1 : RawRegKey(rop.Value);

    internal static int RawRegKey(Arm64RegisterAny r) => r.Kind switch
    {
        Arm64RegisterKind.X or Arm64RegisterKind.W => r.Index == 31 ? -1 : r.Index,
        Arm64RegisterKind.SP or Arm64RegisterKind.WSP => 99,
        Arm64RegisterKind.Invalid or Arm64RegisterKind.C => -1,
        _ => 32 + (r.Index & 31),
    };
}
