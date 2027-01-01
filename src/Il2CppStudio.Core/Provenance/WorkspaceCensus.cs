using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// Builds the census report bundle for a loaded workspace from lift results, stub bodies and
/// declaration flags. Methods that were never lifted are booked as visible stubs (or
/// legit-empty for substituted assemblies), never omitted: the bundle accounts for every
/// method in the selected assemblies.
/// </summary>
public static class WorkspaceCensus
{
    /// <summary>
    /// Census over the selected assemblies (all when <paramref name="filter"/> is null).
    /// When <paramref name="ensureLifted"/> is set, selected non-substituted methods are
    /// lifted first, mirroring export; otherwise the current lift state is reported as-is.
    /// </summary>
    public static CensusReport Build(Il2CppWorkspace ws, Func<AssemblyModel, bool>? filter = null,
        bool ensureLifted = false, CancellationToken ct = default,
        IReadOnlySet<int>? methodIndices = null)
    {
        var assemblies = ws.Model.Assemblies
            .Where(a => filter is null || filter(a))
            .OrderBy(a => a.Name, StringComparer.Ordinal)
            .ToList();

        if (ensureLifted && ws.BodyProvider is { } provider)
        {
            var todo = new List<int>();
            foreach (var asm in assemblies)
            {
                if (IsSubstituted(ws, asm)) continue;
                foreach (var type in AllTypes(asm))
                    todo.AddRange(type.Methods.Select(m => m.Index)
                        .Where(i => methodIndices is null || methodIndices.Contains(i)));
            }
            if (todo.Count > 0) provider.EnsureLifted(todo, ct);
        }

        var results = ws.BodyProvider is LiftingBodyProvider lifting ? lifting.Results : null;
        var methods = new List<(string, CensusMethod)>();
        foreach (var asm in assemblies)
        {
            var substituted = IsSubstituted(ws, asm);
            foreach (var type in AllTypes(asm))
                foreach (var method in type.Methods)
                    if (methodIndices is null || methodIndices.Contains(method.Index))
                    methods.Add((asm.Name, Classify(ws, asm, type, method, substituted,
                        results is not null && results.TryGetValue(method.Index, out var r) ? r : null)));
        }
        GlobalCellPairing.DumpCounters();
        return CensusClassifier.BuildReport(methods);
    }

    private static bool IsSubstituted(Il2CppWorkspace ws, AssemblyModel asm) =>
        ws.SubstituteBcl && BclReferenceProvider.IsBclAssembly(asm.Name);

    private static IEnumerable<TypeModel> AllTypes(AssemblyModel asm)
    {
        foreach (var ns in asm.Namespaces)
            foreach (var type in ns.Types)
            {
                yield return type;
                foreach (var nested in Nested(type)) yield return nested;
            }

        static IEnumerable<TypeModel> Nested(TypeModel type)
        {
            foreach (var child in type.NestedTypes)
            {
                yield return child;
                foreach (var grandchild in Nested(child)) yield return grandchild;
            }
        }
    }

    private static CensusMethod Classify(Il2CppWorkspace ws, AssemblyModel asm, TypeModel type,
        MethodModel method, bool substituted, LiftResult? result)
    {
        var rva = ws.GetMethodRva(method);
        var identity = new MethodIdentity(
            asm.Name,
            type.FullName,
            method.Name,
            Signature(ws, method),
            $"0x{method.Token:X8}",
            rva != 0 ? $"0x{rva:X}" : null);

        var def = substituted ? null : ws.Stubs.GetMethodDef(method.Index);
        var body = def?.CilMethodBody;
        var significant = body is null ? [] : CilFeatures.Significant(body);
        var intrinsicCounts = CilFeatures.IntrinsicCounts(significant);
        var isPlaceholder = CilFeatures.IsGapBody(significant)
            || (significant.Count == 2
                && significant[0].OpCode.Code == CilCode.Ldnull
                && significant[1].OpCode.Code == CilCode.Throw);
        var isTrivial = body is null || CilFeatures.IsPlaceholderBody(significant);
        var nonMarker = significant.Count(ins => !CilFeatures.IsIntrinsicCall(ins) && !IsPlumbing(ins.OpCode.Code));
        var declarationOnly = method.IsAbstract
            || (method.ImplFlags & 0x1000) != 0
            || def is { IsPInvokeImpl: true }
            || (def is not null && (def.ImplAttributes & AsmResolver.PE.DotNet.Metadata.Tables.MethodImplAttributes.InternalCall) != 0)
            || StubAssemblyBuilder.IsDelegateRuntimeMethod(def);

        var ledger = result?.Ledger
            ?? (result is null
                ? LedgerBuilder.Unlifted(null, 0, LedgerReasonCodes.NotLifted,
                    substituted ? "assembly is substituted, not lifted" : "method was not selected for lifting")
                : LedgerBuilder.FromCounts(null, result.NativeInstructions, result.NativeFallbacks,
                    result.UnresolvedCalls, 0));
        ledger = EnrichEvidence(ws, method, body, ledger);

        // Ceiling instrument for the whole-game empty-silent class: a trivial-shaped
        // body from a successful lift of a non-trivial native body, by generic body
        // shape and ledger state only (no names). This separates genuine trivial
        // reconstruction (ledger fully reconstructed/elided) from silent loss
        // (unresolved instructions behind an empty body).
        if (isTrivial && !isPlaceholder && result is { Success: true }
            && ledger.TotalNativeInstructions > 2 && !declarationOnly && !substituted)
        {
            var shape = string.Join("+", significant.Select(ins => ins.OpCode.Code.ToString()));
            var nativeBucket = ledger.TotalNativeInstructions <= 8 ? "3-8"
                : ledger.TotalNativeInstructions <= 32 ? "9-32" : "33+";
            Diagnostics.ShapeCounters.Hit(
                $"empty-silent-shape:cil={shape}:native={nativeBucket}" +
                $":unresolved={(ledger.CountOf(LedgerDisposition.Unresolved) > 0 ? "yes" : "no")}" +
                $":intrinsics={(intrinsicCounts.Values.Sum() > 0 ? "yes" : "no")}");
        }

        if (Diagnostics.ShapeCounters.Enabled && def is not null
            && method.Name is "Invoke" or "BeginInvoke" or "EndInvoke"
            && !StubAssemblyBuilder.IsDelegateRuntimeMethod(def))
            Diagnostics.ShapeCounters.Hit(
                $"delegate-runtime-decline:{method.Name}:base{(def.DeclaringType?.BaseType?.FullName switch { "System.MulticastDelegate" => "multicast", "System.Delegate" => "delegate", "System.Object" => "object", null => "none", _ => "other" })}:methodGeneric{def.GenericParameters.Count}"
                + $":typeGeneric{def.DeclaringType?.GenericParameters.Count ?? -1}:static{(def.IsStatic ? "yes" : "no")}"
                + $":params{def.Signature?.ParameterTypes.Count ?? -1}");
        var extraReasons = new List<string>();
        if (result is not null)
            foreach (var note in result.Notes)
                if (note.StartsWith("probe-not-elided:", StringComparison.Ordinal))
                    extraReasons.Add(CensusReasonCodes.ProbeNotElided);

        var classified = CensusClassifier.Classify(new CensusMethodInput(
            identity,
            ledger,
            LiftAttempted: result is not null,
            LiftSucceeded: result?.Success ?? false,
            LiftError: result?.Error,
            HasBody: body is not null,
            IsPlaceholderBody: isPlaceholder,
            IsTrivialBody: isTrivial,
            CilInstructions: significant.Count,
            NonMarkerInstructions: nonMarker,
            IntrinsicCounts: intrinsicCounts,
            IsDeclarationOnly: declarationOnly,
            IsSubstitutedAssembly: substituted,
            ExtraReasonCodes: extraReasons));
        // Exception-region ceiling instrument: how many census methods carry
        // parseable handler metadata (try blocks / catch funclets), by category.
        // Generic counts only; sizes the region-recovery slice before it is built.
        Binary.X64ExceptionInfo? eh = null;
        if (Diagnostics.ShapeCounters.Enabled && rva != 0
            && ws.Binary is Binary.PeBinaryImage pe)
        {
            eh = pe.GetExceptionInfo((uint)rva);
            Diagnostics.ShapeCounters.Hit(eh is null
                ? $"eh-funcinfo:none:{classified.Category}"
                : $"eh-funcinfo:try{Math.Min(eh.TryBlocks.Count, 4)}:catch{Math.Min(eh.TryBlocks.Sum(t => t.Catches.Count), 4)}:{classified.Category}");
            if (eh is not null && eh.TryBlocks.Count > 0)
            {
                var ranges = eh.TryBlocks.Sum(t => eh.ProtectedRanges(t).Count);
                var continuations = eh.TryBlocks.Sum(t => t.Catches.Sum(c => c.ContinuationRvas?.Count ?? 0));
                Diagnostics.ShapeCounters.Hit(
                    $"eh-region:try{Math.Min(eh.TryBlocks.Count, 4)}:ranges{Math.Min(ranges, 4)}"
                    + $":continuations{Math.Min(continuations, 4)}:{classified.Category}");
                // Emission-readiness shape: the narrowest region form (one
                // try, one catch, one continuation, one protected range) is
                // the only slice whose proof obligations are currently
                // dischargeable; everything wider declines by shape, and a
                // filter can never be flattened into a plain catch.
                var catchTotal = eh.TryBlocks.Sum(t => t.Catches.Count);
                Diagnostics.ShapeCounters.Hit(
                    $"eh-emission-shape:try{Math.Min(eh.TryBlocks.Count, 4)}:catch{Math.Min(catchTotal, 4)}"
                    + $":ranges{Math.Min(ranges, 4)}:continuations{Math.Min(continuations, 4)}"
                    + $":intrinsics{(intrinsicCounts.Values.Sum() == 0 ? "0" : intrinsicCounts.Values.Sum() == 1 ? "1" : "many")}"
                    + $":{classified.Category}");
                // Handler-funclet attribution ceiling: where each catch funclet
                // and continuation sits relative to the owning method, and
                // whether catch typing evidence (type descriptor, catch-object
                // slot) is present at all. Relative buckets only.
                foreach (var clause in eh.TryBlocks.SelectMany(t => t.Catches))
                {
                    var handlerDelta = (long)clause.HandlerRva - (long)rva;
                    Diagnostics.ShapeCounters.Hit(
                        $"eh-funclet:handler{(clause.HandlerRva == 0 ? "none" : handlerDelta < 0 ? "before" : handlerDelta <= 0x1000 ? "near-after" : "far-after")}"
                        + $":continuations{Math.Min(clause.ContinuationRvas?.Count ?? 0, 4)}"
                        + $":typedesc{(clause.TypeDescriptorRva != 0 ? "yes" : "no")}"
                        + $":catchobj{(clause.CatchObjectDisplacement != 0 ? "slot" : "none")}"
                        + $":{classified.Category}");
                    foreach (var continuation in clause.ContinuationRvas ?? [])
                    {
                        var delta = (long)continuation - (long)rva;
                        Diagnostics.ShapeCounters.Hit(
                            $"eh-continuation:{(delta < 0 ? "before" : delta <= 0x1000 ? "near-after" : "far-after")}:{classified.Category}");
                    }
                    // Catch typing lives in the funclet dispatch code, not
                    // the metadata: scan the handler for the assignable-test
                    // sequence and count the proof outcome by generic shape.
                    if (clause.HandlerRva != 0 && ws.Disassembler is { } disassembler
                        && ws.Symbolizer is { } symbolizer)
                    {
                        try
                        {
                            var funclet = disassembler.Disassemble(
                                pe.ImageBase + clause.HandlerRva, maxBytes: 0x2000);
                            // Handler-emission plan shape: whether the proven
                            // single-catch slice also has a liftable handler
                            // body, one continuation and closed protected
                            // ranges, plus where the ranges and continuation
                            // sit inside the method and how its frame is set
                            // up. Generic buckets only.
                            var main = disassembler.Disassemble(pe.ImageBase + rva);
                            var plan = HandlerEmission.Analyze(
                                eh, eh.TryBlocks.First(t => t.Catches.Contains(clause)), clause,
                                funclet.Instructions,
                                va => symbolizer.TryGetUsage(va, out var usage) ? usage : null,
                                va => ws.RuntimeHelpers?.KindOf(va)
                                    ?? Lifting.Runtime.RuntimeHelperKind.Unknown,
                                pe.ImageBase, (uint)rva,
                                (uint)(main.EndVa - pe.ImageBase));
                            var tryRanges = eh.ProtectedRanges(
                                eh.TryBlocks.First(t => t.Catches.Contains(clause)));
                            var contRva = clause.ContinuationRvas is { Count: 1 } cs ? cs[0] : 0;
                            var contPos = contRva == 0 || tryRanges.Count == 0 ? "none"
                                : contRva < tryRanges[0].StartRva ? "before-try"
                                : contRva >= tryRanges[^1].EndRva ? "after-try" : "between-ranges";
                            var mainIps = main.Instructions.Select(x => x.IP).ToHashSet();
                            var aligned = tryRanges.All(x =>
                                    mainIps.Contains(pe.ImageBase + x.StartRva)
                                    && (mainIps.Contains(pe.ImageBase + x.EndRva)
                                        || pe.ImageBase + x.EndRva == main.EndVa))
                                && (contRva == 0 || mainIps.Contains(pe.ImageBase + contRva));
                            var prologue = "none";
                            var frameSub = "none";
                            foreach (var ins in main.Instructions.Take(16))
                            {
                                if (ins.Mnemonic == Iced.Intel.Mnemonic.Sub
                                    && ins.Op0Register == Iced.Intel.Register.RSP)
                                    frameSub = ins.GetImmediate(1) switch
                                    {
                                        <= 0x40 => "small", <= 0x100 => "mid", _ => "large",
                                    };
                                if (ins.Op0Register == Iced.Intel.Register.RBP
                                    && ins.Mnemonic is Iced.Intel.Mnemonic.Mov or Iced.Intel.Mnemonic.Lea)
                                    prologue = ins.Mnemonic == Iced.Intel.Mnemonic.Mov
                                        ? $"mov-rbp-{ins.Op1Register}" : $"lea-rbp-{ins.MemoryBase}";
                            }
                            Diagnostics.ShapeCounters.Hit(
                                $"eh-range-layout:plan{(plan.IsProven ? "proven" : "declined")}"
                                + $":ranges{Math.Min(tryRanges.Count, 4)}:continuation={contPos}"
                                + $":aligned{(aligned ? "yes" : "no")}:prologue={prologue}"
                                + $":framesub={frameSub}:{classified.Category}");
                            if (tryRanges.Count > 0)
                            {
                                static string Bucket(long n) => n <= 0x20 ? "tiny"
                                    : n <= 0x100 ? "small" : n <= 0x400 ? "mid" : "large";
                                var lens = string.Join("+", tryRanges.Select(
                                    x => Bucket((long)x.EndRva - x.StartRva)));
                                var gap = tryRanges.Count > 1
                                    ? Bucket((long)tryRanges[1].StartRva - tryRanges[0].EndRva)
                                    : "none";
                                var contInGap = contRva == 0 || tryRanges.Count < 2 ? "none"
                                    : contRva == tryRanges[0].EndRva ? "gap-start"
                                    : contRva > tryRanges[0].EndRva && contRva < tryRanges[1].StartRva
                                        ? "gap-mid" : "outside-gap";
                                Diagnostics.ShapeCounters.Hit(
                                    $"eh-range-detail:lens={lens}:gap={gap}"
                                    + $":continuation={contInGap}:plan{(plan.IsProven ? "proven" : "declined")}");
                            }
                        }
                        catch (Exception)
                        {
                            Diagnostics.ShapeCounters.Hit("eh-dispatch:decline=disassembly");
                        }
                    }
                }
            }
        }
        // Near-flip shape instrument: partials one intrinsic from complete,
        // by intrinsic kind, reason set, and handler-metadata presence.
        // Generic labels only; converts the exactly-one pool from a count
        // into recurring last-blocker shapes.
        var intrinsicTotal = intrinsicCounts.Values.Sum();
        if (Diagnostics.ShapeCounters.Enabled && classified.Category == CensusCategory.Partial && intrinsicTotal == 1)
        {
            var kind = intrinsicCounts.First(pair => pair.Value == 1).Key;
            var reasons = string.Join("+", classified.ReasonCodes.OrderBy(r => r, StringComparer.Ordinal));
            Diagnostics.ShapeCounters.Hit(
                $"exactly-one:kind={kind}:reasons={reasons}:eh={(eh is { TryBlocks.Count: > 0 } ? "try" : eh is not null ? "handler" : "none")}");
            Diagnostics.ShapeCounters.Hit($"exactly-one-shape:{ExactlyOneShape(significant)}");
            // Same shape by declaring root-type size (method count incl.
            // nested types, exact for large types): separates the
            // near-flip pool of a large priority class from the assembly
            // average without naming any type.
            var root = type;
            while (root.DeclaringType is { } parent) root = parent;
            var rootMethods = CountMethods(root);
            Diagnostics.ShapeCounters.Hit(
                $"exactly-one-by-typesize:{(rootMethods >= 40 ? rootMethods.ToString() : "small")}"
                + $":{ExactlyOneShape(significant)}");
            static int CountMethods(TypeModel t) =>
                t.Methods.Count + t.NestedTypes.Sum(CountMethods);
        }
        // Two/three-intrinsic partials are the next flip pool: a shape
        // recurring there flips methods when paired with its pool-mates,
        // so count each shape by pool size and each two-shape pair.
        if (Diagnostics.ShapeCounters.Enabled && classified.Category == CensusCategory.Partial && intrinsicTotal is 2 or 3)
        {
            var shapes = new List<string>();
            for (var i = 0; i < significant.Count; i++)
                if (CilFeatures.IsIntrinsicCall(significant[i]))
                    shapes.Add(IntrinsicShape(significant, i));
            foreach (var shape in shapes)
                Diagnostics.ShapeCounters.Hit($"near-flip-shape:pool{intrinsicTotal}:{shape}");
            if (intrinsicTotal == 2 && shapes.Count == 2)
            {
                shapes.Sort(StringComparer.Ordinal);
                Diagnostics.ShapeCounters.Hit($"near-flip-pair:{shapes[0]} + {shapes[1]}");
            }
        }
        // Generic-definition partials are their own pool: the donor body
        // lifts in definition form, so its residue shapes (deref,
        // stack-address, producer forms) rank separately from the
        // concrete pool. Generic labels only, by intrinsic shape.
        if (Diagnostics.ShapeCounters.Enabled
            && classified.Category == CensusCategory.Partial
            && (method.GenericParameters.Count > 0 || HasGenericDeclaringType(type)))
        {
            var pool = intrinsicTotal == 0 ? "0" : intrinsicTotal == 1 ? "1"
                : intrinsicTotal <= 3 ? "2-3" : intrinsicTotal <= 6 ? "4-6" : "7+";
            Diagnostics.ShapeCounters.Hit($"generic-partial:pool{pool}");
            for (var i = 0; i < significant.Count; i++)
                if (CilFeatures.IsIntrinsicCall(significant[i]))
                    Diagnostics.ShapeCounters.Hit(
                        $"generic-partial-shape:pool{pool}:{IntrinsicShape(significant, i)}");
        }
        return classified;
    }

    private static bool HasGenericDeclaringType(TypeModel type)
    {
        for (var cur = type; cur is not null; cur = cur.DeclaringType)
            if (cur.GenericParameters.Count > 0) return true;
        return false;
    }

    /// <summary>
    /// Generic template of the sole intrinsic in a near-flip partial: intrinsic
    /// kind, the neighbouring IL opcodes, and for text-carrying intrinsics the
    /// payload with every identifier replaced by a placeholder (only a fixed
    /// register/mnemonic vocabulary survives). No names leave this method.
    /// </summary>
    private static string ExactlyOneShape(IReadOnlyList<AsmResolver.PE.DotNet.Cil.CilInstruction> significant)
    {
        for (var i = 0; i < significant.Count; i++)
            if (CilFeatures.IsIntrinsicCall(significant[i])) return IntrinsicShape(significant, i);
        return "none";
    }

    private static string IntrinsicShape(
        IReadOnlyList<AsmResolver.PE.DotNet.Cil.CilInstruction> significant, int index)
    {
        var call = significant[index];
        var kind = (call.Operand switch
        {
            AsmResolver.DotNet.MethodSpecification spec => spec.Method?.Name,
            AsmResolver.DotNet.IMethodDescriptor descriptor => descriptor.Name,
            _ => null,
        })?.ToString() ?? "?";
        var prev = index > 0 ? CilFeatures.Normalize(significant[index - 1].OpCode) : "start";
        var next = index + 1 < significant.Count ? CilFeatures.Normalize(significant[index + 1].OpCode) : "end";
        var detail = "";
        if (kind is "Asm" or "Stmt" or "CallNative")
        {
            // The payload string is the nearest preceding ldstr.
            for (var i = index - 1; i >= 0 && i >= index - 6; i--)
                if (significant[i].OpCode.Code == CilCode.Ldstr && significant[i].Operand is string payload)
                {
                    detail = ":text=" + GenericTemplate(payload);
                    break;
                }
        }
        else if (kind == "Reinterpret" && call.Operand is AsmResolver.DotNet.MethodSpecification spec
                 && spec.Signature?.TypeArguments.Count == 1)
        {
            var target = spec.Signature.TypeArguments[0];
            detail = $":target={(target.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Char
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I1
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U1
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I2
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U2
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R8 ? "primitive"
                : target.IsValueType ? "struct" : target.ElementType.ToString())}";
        }
        return $"kind={kind}:prev={prev}:next={next}{detail}";
    }

    private static readonly HashSet<string> TemplateVocabulary = new(StringComparer.Ordinal)
    {
        "mov", "movzx", "movsx", "movsxd", "movss", "movsd", "movaps", "movups", "lea", "cmp", "test",
        "call", "jmp", "je", "jne", "jb", "jae", "add", "sub", "xor", "and", "or", "shl", "shr", "sar",
        "inc", "dec", "push", "pop", "ret", "nop", "byte", "word", "dword", "qword", "ptr", "value",
        "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rbp", "rsp", "r8", "r9", "r10", "r11", "r12", "r13",
        "r14", "r15", "eax", "ebx", "ecx", "edx", "esi", "edi", "ebp", "esp", "al", "bl", "cl", "dl",
        "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "klass", "vtable", "method", "indirect",
        "edi", "esi", "ebp", "esp", "dil", "sil", "bpl", "spl", "win32_this", "none", "rip",
        "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d",
        "struct_chunk", "pack", "global", "stack", "init_flag", "true", "false", "null",
        // ARM64 residue forms minted by the lifter itself: expression-form
        // names and condition tags name no sample identifier.
        "LocalExpr", "BinaryExpr", "FieldExpr", "NativeExpr", "ConstExpr", "ArgExpr",
        "MarkerExpr", "StaticFieldExpr", "ConvExpr", "AddressExpr", "arm64", "cond",
        "eq", "ne", "ge", "gt", "le", "lt", "hi", "hs", "lo", "ls", "mi", "pl",
    };

    private static string GenericTemplate(string payload)
    {
        var builder = new System.Text.StringBuilder();
        var i = 0;
        while (i < payload.Length && builder.Length < 96)
        {
            var c = payload[i];
            if (char.IsLetter(c) || c == '_')
            {
                var start = i;
                while (i < payload.Length && (char.IsLetterOrDigit(payload[i]) || payload[i] == '_')) i++;
                var word = payload[start..i];
                // Argument/register placeholders keep their generic prefix:
                // argN, stack_argN, xmmN and ymmN name no sample identifier.
                var prefix = word.StartsWith("V_", StringComparison.Ordinal) ? "V_"
                    // Address placeholders minted by the lifter itself: the
                    // suffix is a hex RVA/index, not a sample identifier, and
                    // collapsing them to Id(digit) hid which producer minted
                    // the residue (a global load read as a bare identifier).
                    : word.StartsWith("global_", StringComparison.Ordinal) ? "global_"
                    : word.StartsWith("init_flag_", StringComparison.Ordinal) ? "init_flag_"
                    : word.StartsWith("icall_", StringComparison.Ordinal) ? "icall_"
                    : word.StartsWith("sub_", StringComparison.Ordinal) ? "sub_"
                    : word.StartsWith("stack_arg", StringComparison.Ordinal) ? "stack_arg"
                    : word.StartsWith("arg", StringComparison.Ordinal) ? "arg"
                    : word.StartsWith("xmm", StringComparison.Ordinal) ? "xmm"
                    : word.StartsWith("ymm", StringComparison.Ordinal) ? "ymm"
                    : word.StartsWith("zmm", StringComparison.Ordinal) ? "zmm" : null;
                builder.Append(prefix is not null
                    && word.Length > prefix.Length
                    && word[prefix.Length..].All(c => char.IsDigit(c)
                        || prefix.EndsWith('_') && c is >= 'A' and <= 'F')
                    ? prefix + "N"
                    : word.Length is >= 2 and <= 4 && word[0] is 'x' or 'w' or 's' or 'd' or 'v' or 'q' or 'b' or 'h'
                        && word[1..].All(char.IsDigit)
                        ? "regN"
                    : word.Length is >= 3 and <= 5 && word[0] == 'r'
                        && word[1..].TrimEnd('b', 'w', 'd').All(char.IsDigit)
                        && word[1..].TrimEnd('b', 'w', 'd').Length > 0
                        ? "regN"
                    : TemplateVocabulary.Contains(word) ? word
                    : "Id(" + (word.Any(char.IsDigit) ? "digit"
                        : word.Contains('_') ? "snake"
                        : word.All(c => !char.IsLetter(c) || char.IsUpper(c)) ? "upper"
                        : char.IsUpper(word[0]) ? "Pascal"
                        : word.Any(char.IsUpper) ? "camel" : "lower") + ")");
            }
            else if (char.IsDigit(c))
            {
                while (i < payload.Length && char.IsLetterOrDigit(payload[i])) i++;
                builder.Append('N');
            }
            else
            {
                if (!char.IsWhiteSpace(c)) builder.Append(c);
                i++;
            }
        }
        return builder.ToString();
    }

    private static string Signature(Il2CppWorkspace ws, MethodModel method)
    {
        var parameters = method.ParameterTypeIndices
            .Select((typeIndex, i) => $"{ws.Names.CSharpName(typeIndex)} {method.ParameterNames.ElementAtOrDefault(i)}".Trim());
        var generics = method.GenericParameters.Count > 0 ? $"<{string.Join(", ", method.GenericParameters)}>" : "";
        return $"{ws.Names.CSharpName(method.ReturnTypeIndex)} {method.Name}{generics}({string.Join(", ", parameters)})";
    }

    /// <summary>Return/argument plumbing that does not by itself count as reconstructed work.</summary>
    private static bool IsPlumbing(CilCode code) => code is
        CilCode.Ret or CilCode.Throw or CilCode.Rethrow or CilCode.Ldnull or CilCode.Pop
        or CilCode.Br or CilCode.Br_S or CilCode.Nop or CilCode.Leave or CilCode.Leave_S
        or CilCode.Ldarg_0 or CilCode.Ldarg_1 or CilCode.Ldarg_2 or CilCode.Ldarg_3
        or CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarga or CilCode.Ldarga_S
        or CilCode.Ldloc_0 or CilCode.Ldloc_1 or CilCode.Ldloc_2 or CilCode.Ldloc_3
        or CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloca or CilCode.Ldloca_S
        or CilCode.Stloc_0 or CilCode.Stloc_1 or CilCode.Stloc_2 or CilCode.Stloc_3
        or CilCode.Stloc or CilCode.Stloc_S or CilCode.Starg or CilCode.Starg_S
        or CilCode.Ldc_I4_M1 or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2
        or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4 or CilCode.Ldc_I4_5 or CilCode.Ldc_I4_6
        or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8 or CilCode.Ldc_I4_S or CilCode.Ldc_I4
        or CilCode.Ldc_I8 or CilCode.Ldc_R4 or CilCode.Ldc_R8 or CilCode.Ldstr
        or CilCode.Conv_I or CilCode.Conv_I4 or CilCode.Conv_I8 or CilCode.Conv_U
        or CilCode.Conv_U4 or CilCode.Conv_U8 or CilCode.Conv_R4 or CilCode.Conv_R8;

    /// <summary>
    /// Attaches bounded callers/callees to the first unresolved evidence package when they are
    /// cheaply available: callees from the lifted body's call operands, callers only when the
    /// cross-reference index has already been built (building it just for a census would cost
    /// more than the census).
    /// </summary>
    private static MethodLedger EnrichEvidence(Il2CppWorkspace ws, MethodModel method,
        AsmResolver.DotNet.Code.Cil.CilMethodBody? body, MethodLedger ledger)
    {
        var index = -1;
        for (var i = 0; i < ledger.Entries.Count; i++)
            if (ledger.Entries[i].Disposition == LedgerDisposition.Unresolved) { index = i; break; }
        if (index < 0) return ledger;

        var callees = body is null ? null : body.Instructions
            .Select(ins => ins.Operand switch
            {
                AsmResolver.DotNet.MethodSpecification spec => spec.Method,
                AsmResolver.DotNet.IMethodDescriptor descriptor => descriptor,
                _ => null,
            })
            .Where(m => m is not null)
            .Select(m => $"{m!.DeclaringType?.FullName}::{m.Name}")
            .Distinct(StringComparer.Ordinal)
            .Take(LedgerBuilder.MaxEvidenceNeighbours)
            .ToList();
        var callers = ws.HasCrossReferenceIndex
            ? ws.CrossReferences.FindCallers(method.Index, LedgerBuilder.MaxEvidenceNeighbours)
                .Select(c => $"{c.CallerType}::{c.CallerSignature}")
                .Distinct(StringComparer.Ordinal)
                .Take(LedgerBuilder.MaxEvidenceNeighbours)
                .ToList()
            : null;
        if (Diagnostics.ShapeCounters.Enabled)
            Diagnostics.ShapeCounters.Hit(callers is null ? "xref:evidence:lazy"
                : ws.CrossReferenceCoverage.Status != Analysis.CrossReferenceStatus.Indexed ? "xref:evidence:unavailable"
                : callers.Count != 0 ? "xref:evidence:found" : "xref:evidence:no-match");
        if ((callees is null or { Count: 0 }) && (callers is null or { Count: 0 })) return ledger;

        var entries = ledger.Entries.ToList();
        var entry = entries[index];
        entries[index] = entry with
        {
            Evidence = (entry.Evidence ?? new LedgerEvidence()) with
            {
                Callers = callers is { Count: > 0 } ? callers : entry.Evidence?.Callers,
                Callees = callees is { Count: > 0 } ? callees : entry.Evidence?.Callees,
            },
        };
        return ledger with { Entries = entries };
    }
}
