using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Reflection;
using System.Reflection.Metadata;
using System.Reflection.Metadata.Ecma335;
using System.Reflection.PortableExecutable;
using System.Runtime.InteropServices;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Disassembler;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Decompilation;

/// <summary>Supplies lifted method bodies before a stub module is serialized (implemented by the lifter pipeline).</summary>
public interface IMethodBodyProvider
{
    /// <summary>Ensures the given methods have lifted CIL bodies in their stub module. Returns how many were lifted now.</summary>
    int EnsureLifted(IEnumerable<int> methodIndices);

    /// <summary>Cancellable overload for interactive UI navigation.</summary>
    int EnsureLifted(IEnumerable<int> methodIndices, CancellationToken ct) => EnsureLifted(methodIndices);
}

/// <summary>
/// Produces the "IL Code" and "C#" views from the AsmResolver stub modules using ICSharpCode.Decompiler.
/// Stubs are serialized to in-memory PE images (cached per image and invalidated when new bodies are lifted).
/// The assembly resolver implements BCL substitution: with <see cref="SubstituteBcl"/> on, references to
/// System.* / Microsoft.* / mscorlib bind to pristine reference assemblies; otherwise to the generated stubs.
/// </summary>
public sealed class DecompilerService : IDisposable
{
    private const int InteractivePreLiftMethodLimit = 1500;

    private readonly StubAssemblyBuilder _stubs;
    private readonly MetadataModel _model;
    private readonly BclReferenceProvider _bcl;
    internal BclReferenceProvider Bcl => _bcl;
    private readonly IDiagnosticSink _sink;
    private readonly ConcurrentDictionary<int, (int LiftedCount, PEFile File)> _images = new();
    private readonly ConcurrentDictionary<string, PEFile?> _bclFiles = new(StringComparer.OrdinalIgnoreCase);
    private readonly ConcurrentDictionary<(int ImageIndex, bool IsPristine), (MetadataFile File, DecompilerTypeSystem TypeSystem)> _typeSystems = new();
    private readonly ConcurrentDictionary<int, byte> _preLiftedImages = new();
    private readonly ConcurrentDictionary<(int ImageIndex, string TypeFullName), IReadOnlyList<Transforms.CalleeTemplate>> _inlinedTemplateCache = new();
    private readonly ConcurrentDictionary<(int ImageIndex, string TypeFullName), Lock> _inlinedTemplateGates = new();
    private readonly ConcurrentDictionary<int, Dictionary<string, TypeModel>> _imageTypesByName = new();
    [ThreadStatic] private static HashSet<string>? t_inProgressTemplateTypes;

    public bool SubstituteBcl { get; set; }

    /// <summary>When true, widens private/protected members accessed cross-type by inlined native code to internal.</summary>
    public bool RelaxInlinedAccess { get; set; } = false;

    /// <summary>Token/RVA annotations and fallback explanations (null = plain output).</summary>
    public AnnotationContext? Annotations { get; set; }

    /// <summary>Decompiler warnings and lift notes removed from the C# output.</summary>
    public DecompilationErrorLog ErrorLog { get; set; } = new();

    private EntityMapper? _mapper;

    private static readonly ICSharpCode.Decompiler.CSharp.OutputVisitor.CSharpFormattingOptions SharedFormattingOptions =
        CreateSettings().CSharpFormattingOptions;

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MetadataFile, Dictionary<string, TypeDefinitionHandle>> TypeHandleCache = new();
    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<byte[], HashSet<uint>> _crossTypeTokens = new();
    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<byte[], HashSet<string>> _crossTypeNestedTypes = new();
    private readonly ConcurrentDictionary<int, Lock> _stubImageGates = new();

    private EntityMapper? Mapper()
    {
        if (Annotations is not { } a) return null;
        return Volatile.Read(ref _mapper)
            ?? Interlocked.CompareExchange(ref _mapper, new EntityMapper(a.Model), null)
            ?? Volatile.Read(ref _mapper);
    }

    /// <summary>Cross-type private accesses of the current stub image (recomputed when lifting rebuilds the image).</summary>
    private HashSet<uint> CrossTypeTokens(byte[] image) => _crossTypeTokens.GetValue(image, CrossTypeAccessScanner.Scan);

    /// <summary>Compiler-generated nested types (state machines) that other types reference by name.</summary>
    private HashSet<string> CrossTypeNestedTypes(byte[] image) =>
        _crossTypeNestedTypes.GetValue(image, CrossTypeAccessScanner.ScanCrossTypeNestedTypes);

    /// <summary>Annotates (stub output only), prints and scrubs a syntax tree.</summary>
    private string Finish(ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree, int image, bool annotate,
        Func<ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree, ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree?>? select = null,
        HashSet<uint>? crossTypeTokens = null, bool? noAstTransforms = null,
        Transforms.IInlinedCallTemplateProvider? templateProvider = null, string? declaringTypeFullName = null,
        ICompilation? compilation = null)
    {
        var tAnn = ExportProfiler.Start();
        if (annotate && Annotations is { } a && Mapper() is { } mapper) new AstAnnotator(a, mapper).Annotate(tree);
        ExportProfiler.RecordFinishAnnotate(tAnn);
        if (annotate)
        {
            // Qualify ambiguous type names and unwrap ref arguments while the decompiler's resolution
            // annotations are still on the original nodes; later passes rebuild nodes and drop them.
            // Both passes are idempotent and run again in the hygiene stage below.
            Transforms.AmbiguousTypeQualification.Apply(tree, compilation, _model);
            Transforms.CompileFixups.UnwrapRefArgumentsToValueParameters(tree, compilation);
            Transforms.CallBindingRepair.RestorePublicBooleanForwarders(tree, HasPublicBooleanForwarder);
            // Identity reinterpretations of already-long values drop here, while the
            // resolution annotations the gate reads are still on the original nodes.
            Transforms.NativeEscapeSanitizer.DropIdentityReinterprets(tree);
        }

        // Diagnostic switch: IL2CPPSTUDIO_NO_AST_TRANSFORMS=1 prints the raw ILSpy tree (no coroutine / else-if rewrites).
        var skipAstTransforms = noAstTransforms ?? (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_AST_TRANSFORMS") == "1");
        var flags = annotate ? Transforms.AstWalk.ScanFlags(tree) : default;
        if (annotate && flags.HasBodies && !skipAstTransforms)
        {
            Transforms.CallBindingRepair.RestoreByRefValueConversions(tree);
            ApplyCoreAndLoopTransforms(tree, image, in flags, compilation: compilation);
            flags = Transforms.AstWalk.ScanFlags(tree);
        }
        var tHyg = ExportProfiler.Start();
        if (annotate)
        {
            var tSub = ExportProfiler.Start();
            Transforms.InheritedStaticSimplifier.Apply(tree);
            ExportProfiler.RecordHygInheritedStatic(tSub);

            tSub = ExportProfiler.Start();
            Transforms.ExplicitInterfaces.ExplicitImplementationFixer.Apply(tree, in flags, compilation);
            ExportProfiler.RecordHygExplicitImpl(tSub);

            tSub = ExportProfiler.Start();
            Transforms.InlinedGetterRestorer.Apply(tree, in flags);
            if (!skipAstTransforms && templateProvider is not null)
            {
                Transforms.LocalDeclarationCleaner.PruneUnreachable(tree);
                if (Transforms.InlinedCallReconstructor.Apply(tree, templateProvider, declaringTypeFullName))
                {
                    Transforms.AstWalk.Visit<ICSharpCode.Decompiler.CSharp.Syntax.MethodDeclaration>(tree, static m =>
                    {
                        if (!m.Body.IsNull)
                            Coroutines.TempInliner.Run(m.Body);
                    });
                    Transforms.LocalDeclarationCleaner.PruneDeadWriteOnlyLocals(tree);
                    flags = Transforms.AstWalk.ScanFlags(tree);
                }
            }
            ExportProfiler.RecordHygGetter(tSub);

            tSub = ExportProfiler.Start();
            Transforms.CompileHygiene.Apply(tree, in flags);
            ExportProfiler.RecordHygCore(tSub);

            tSub = ExportProfiler.Start();
            if (RelaxInlinedAccess)
            {
                var tokens = crossTypeTokens ?? (CachedStubBytes(image) is { } stubBytes ? CrossTypeTokens(stubBytes) : null);
                if (tokens is not null) Transforms.AccessRelaxer.Apply(tree, tokens, in flags);
                Transforms.SignatureAccessibility.Apply(tree);
            }
            ExportProfiler.RecordHygAccessRelax(tSub);

            // After AccessRelaxer (which can narrow accessors of a public property): an implicit interface
            // implementation must be public, and a non-public one costs CS0737 - a declaration-phase error that
            // stops Roslyn before it binds any body, hiding every body error behind it.
            tSub = ExportProfiler.Start();
            Transforms.InterfaceImplementationWidener.Apply(tree);
            ExportProfiler.RecordHygAccessRelax(tSub);

            tSub = ExportProfiler.Start();
            Transforms.IndirectInterfaceCallRecovery.Apply(tree);
            Transforms.CallBindingRepair.Apply(tree);
            Transforms.CompileFixups.Apply(tree, in flags, IsVisibleInReference, compilation);
            // A `value:` label can only come from a property setter the lifter resolved the call through (CS1739).
            Transforms.CompileFixups.DropUnmatchedArgumentLabels(tree);
            Transforms.SharedGenericRecovery.Apply(tree);
            Transforms.LocalTypeNarrowing.Apply(tree);
            Transforms.NestedTypeQualification.Apply(tree);
            Transforms.KeywordNestedTypeQualification.Apply(tree);
            Transforms.AmbiguousTypeQualification.Apply(tree, compilation, _model);
            Transforms.StructLambdaThisCopier.Apply(tree);
            Transforms.NullGuardCleaner.CleanNullComparisonCasts(tree);
            ExportProfiler.RecordHygFixups(tSub);

            tSub = ExportProfiler.Start();
            Transforms.DefiniteAssignment.Apply(tree, in flags);
            Transforms.StructPropertyStoreHoister.Apply(tree);
            Transforms.LocalDeclarationCleaner.Apply(tree);
            ExportProfiler.RecordHygDefAssign(tSub);

            tSub = ExportProfiler.Start();
            Transforms.IdentifierEscaper.Apply(tree);   // last: earlier passes match compiler-generated names
            Transforms.LocalNameCollisionRepair.Apply(tree);
            Transforms.ReturnPathRepair.Apply(tree);
            Transforms.CompileHygiene.PruneUnusedNativeUsing(tree);
            ExportProfiler.RecordHygEscape(tSub);
        }
        ExportProfiler.RecordFinishHygiene(tHyg);

        var tPrint = ExportProfiler.Start();
        if (select is not null) tree = select(tree) ?? tree;
        // Last of all, on the node that is about to be printed: the coroutine and loop passes synthesize `default(T)`
        // initializers, and `select` re-roots the tree for the single-member view.
        Transforms.DefaultValueLiterals.Apply(tree);
        Transforms.AnonymousMethodToLambda.Apply(tree);
        // Declaration-level, so it has to follow the coroutine passes that synthesize the display classes which read
        // these members through the concrete type.
        Transforms.ExplicitInterfaceFlattening.Apply(tree);
        Transforms.NonAssignableStoreDropper.Apply(tree);
        // After the drops above: both work on the statements that survived to the printed form.
        Transforms.LocalNameCollisionRepair.DropParameterShadowingDeclarations(tree);
        // Reads can precede the declaration the lift placed at the first store; hoisting is the last word on layout.
        Transforms.LocalHoistRepair.Apply(tree);
        // Inlining a write-once temp is not valid where it read: a by-ref argument handed the literal back (`ref 0f`),
        // so the temp is materialized again on the tree that is about to be printed.
        Transforms.CompileFixups.MaterializeRefArguments(tree);
        Transforms.CompileFixups.DropHiddenStateMachineCalls(tree);
        if (annotate) Transforms.CallBindingRepair.RestoreDelegateReceivers(tree);
        var writer = new StringWriter();
        tree.AcceptVisitor(new ICSharpCode.Decompiler.CSharp.OutputVisitor.InsertParenthesesVisitor { InsertParenthesesForReadability = true });
        tree.AcceptVisitor(new ICSharpCode.Decompiler.CSharp.OutputVisitor.CSharpOutputVisitor(
            new ICSharpCode.Decompiler.CSharp.OutputVisitor.TextWriterTokenWriter(writer), SharedFormattingOptions));
        var scrubbed = OutputScrubber.Scrub(writer.ToString(), _stubs.ImageName(image), ErrorLog);
        ExportProfiler.RecordFinishPrintScrub(tPrint);
        return scrubbed;
    }


    private void ApplyCoreAndLoopTransforms(
        ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree,
        int image,
        in Transforms.TreeFlags flags,
        bool recordErrorLog = true,
        ICompilation? compilation = null)
    {
        var tCore = ExportProfiler.Start();
        Transforms.ElseIfFlattener.Apply(tree);
        Transforms.SelfAliasAndTailSink.Apply(tree);
        var referencedStateMachines = CachedStubBytes(image) is { } stubForMachines ? CrossTypeNestedTypes(stubForMachines) : null;
        Coroutines.CoroutineTransform.Apply(tree, in flags, (type, reason) =>
        {
            if (recordErrorLog)
                ErrorLog.Add(_stubs.ImageName(image), "CoroutineNotReconstructed", type, null, reason, "State machine class kept as decompiled.");
        }, referencedStateMachines);
        Transforms.LiteralComparisonFolder.Apply(tree);
        Transforms.EmptyIfRemover.Apply(tree);
        Transforms.NullGuardCleaner.Apply(tree);
        Transforms.IdenticalBranchFolder.Apply(tree);
        Transforms.RedundantCastRemover.Apply(tree);
        Transforms.ArrayIndexAndBoundsCleaner.Apply(tree);
        Transforms.DistanceRecognizer.Apply(tree, in flags);
        Transforms.ComparisonNormalizer.Apply(tree);
        Transforms.BankersRoundRecognizer.Apply(tree, in flags);
        Transforms.StringEqualitySugar.Apply(tree, in flags);
        Transforms.BoolNormalizer.Apply(tree);
        Transforms.StringConcatFolder.Apply(tree);
        Transforms.UnityInlineRecognizer.Apply(tree, in flags);
        Transforms.VectorComponentCollapse.Apply(tree, in flags);
        Transforms.UnityInlineRecognizer.Apply(tree, in flags);
        Transforms.VectorOperatorRecognizer.Apply(tree, in flags);
        Transforms.CompoundFieldFold.Apply(tree);
        Transforms.PreIncrementSnapshotNormalizer.Apply(tree);
        Transforms.NamedConstants.Apply(tree, in flags);
        ExportProfiler.RecordFinishCoreTransform(tCore);

        var tLoop = ExportProfiler.Start();
        var changedAfterInline = false;
        Transforms.AstWalk.Visit<ICSharpCode.Decompiler.CSharp.Syntax.MethodDeclaration>(tree, m =>
        {
            if (!m.Body.IsNull)
                changedAfterInline |= Coroutines.TempInliner.Run(m.Body);
        });
        changedAfterInline |= Transforms.WhileConditionRestorer.Apply(tree);
        if (changedAfterInline)
        {
            Transforms.DistanceRecognizer.Apply(tree, in flags);
            Transforms.WhileConditionRestorer.Apply(tree);
            Transforms.NullGuardCleaner.Apply(tree);
            Transforms.UnityInlineRecognizer.Apply(tree, in flags);
            Transforms.VectorComponentCollapse.Apply(tree, in flags);
            Transforms.UnityInlineRecognizer.Apply(tree, in flags);
            Transforms.VectorOperatorRecognizer.Apply(tree, in flags);
            Transforms.StringConcatFolder.Apply(tree);
            Transforms.BoolNormalizer.Apply(tree);
            Transforms.ComparisonNormalizer.Apply(tree);
            Transforms.ArrayIndexAndBoundsCleaner.Apply(tree);
        }
        else
        {
            Transforms.StringConcatFolder.Apply(tree);
            Transforms.NullGuardCleaner.Apply(tree);
        }
        Transforms.LoopShapeRestorer.Apply(tree);
        Transforms.ForeachRestorer.Apply(tree, in flags);
        Transforms.LoopShapeRestorer.NameLoopCounters(tree);
        Transforms.ElseIfFlattener.Apply(tree);
        Transforms.SelfAliasAndTailSink.Apply(tree);
        Transforms.PreIncrementSnapshotNormalizer.Apply(tree);
        ExportProfiler.RecordFinishLoopTransform(tLoop);
    }

    public IMethodBodyProvider? BodyProvider { get; set; }

    public DecompilerService(StubAssemblyBuilder stubs, MetadataModel model, BclReferenceProvider bcl, bool substituteBcl, IDiagnosticSink sink)
    {
        _stubs = stubs; _model = model; _bcl = bcl; SubstituteBcl = substituteBcl; _sink = sink;
        _sharedResolver = new Resolver(this);
    }

    private readonly Resolver _sharedResolver;

    public static DecompilerSettings CreateSettings() => new(LanguageVersion.Latest)
    {
        ThrowOnAssemblyResolveErrors = false,
        ShowXmlDocumentation = false,
        // Lifted code materializes every call result / condition into a local; inline single-use ones and drop
        // dead spill copies so conditions read naturally and else-if chains can form. (C# only — the IL is unchanged.)
        AggressiveInlining = true,
        RemoveDeadCode = true,
        RemoveDeadStores = true,
        UseDebugSymbols = false,
        AlwaysUseBraces = true,
        ObjectOrCollectionInitializers = false,
    };

    public static DecompilerSettings CreateBclSettings()
    {
        var s = CreateSettings();
        s.AggressiveInlining = false;
        return s;
    }

    // ------------------------------------------------------------------ public API

    public void ClearCache()
    {
        _typeSystems.Clear();
        _stubBytes.Clear();
        _inlinedTemplateCache.Clear();
        _inlinedTemplateGates.Clear();
        _imageTypesByName.Clear();
        foreach (var kv in _images)
            kv.Value.File.Dispose();
        _images.Clear();
        foreach (var kv in _bclFiles)
            kv.Value?.Dispose();
        _bclFiles.Clear();
        Interlocked.Exchange(ref _mapper, null);
    }

    public void Dispose() => ClearCache();

    public string DecompileType(TypeModel type, CancellationToken ct = default)
    {
        ct.ThrowIfCancellationRequested();
        var image = ImageOf(type);
        if (image < 0) return $"// Type '{type.FullName}' has no image.";
        if (IsSubstitutedBcl(image) && TryPristine(image) is { } pristine)
        {
            ct.ThrowIfCancellationRequested();
            return Guard(() => Header(image, true) + Finish(NewDecompiler(image, pristine, isPristine: true, ct).DecompileType(new FullTypeName(TopLevelOf(type).FullName)), image, annotate: false), type.FullName);
        }

        LiftType(type, ct);
        ct.ThrowIfCancellationRequested();
        var file = GetStubFile(image);
        ct.ThrowIfCancellationRequested();
        var provider = new TemplateProvider(this, image, GetOrCreateTypeSystem(image, file, isPristine: false), ct);
        var dc = NewDecompiler(image, file, isPristine: false, ct);
        return Guard(() => Header(image, false) + Finish(dc.DecompileType(new FullTypeName(TopLevelOf(type).FullName)), image, annotate: true, templateProvider: provider, declaringTypeFullName: type.FullName, compilation: dc.TypeSystem), type.FullName);
    }

    public string DecompileMethod(TypeModel type, MethodModel method, CancellationToken ct = default)
    {
        ct.ThrowIfCancellationRequested();
        var image = ImageOf(type);
        if (image < 0) return "// no image";
        var substituted = IsSubstitutedBcl(image) ? TryPristine(image) : null;
        if (substituted is null && TopLevelOf(type).NestedTypes.Any(n => n.Name.Contains(">d__", StringComparison.Ordinal)))
            return DecompileMethodInTypeContext(type, method, image, ct);
        if (substituted is null) LiftMethods([method.Index], ct);
        ct.ThrowIfCancellationRequested();
        var isPristine = substituted is not null;
        var file = substituted ?? GetStubFile(image);
        ct.ThrowIfCancellationRequested();
        var provider = isPristine ? null : new TemplateProvider(this, image, GetOrCreateTypeSystem(image, file, isPristine: false), ct);
        return Guard(() =>
        {
            var handle = FindMethod(file, type, method);
            if (handle.IsNil) return $"// Method {type.FullName}::{method.Name} not found in {(isPristine ? "BCL reference" : "stub")} module.";
            var dc = NewDecompiler(image, file, isPristine, ct);
            return Header(image, isPristine) + Finish(dc.Decompile(handle), image, annotate: !isPristine, templateProvider: provider, declaringTypeFullName: type.FullName, compilation: dc.TypeSystem);
        }, $"{type.FullName}::{method.Name}");
    }

    /// <summary>
    /// Single-method view for types with compiler-generated iterators: decompiles the whole type so type-level
    /// rewrites (coroutine reconstruction, factory call-site collapse) apply, then prints only the requested method.
    /// </summary>
    private string DecompileMethodInTypeContext(TypeModel type, MethodModel method, int image, CancellationToken ct = default)
    {
        LiftType(type, ct);
        ct.ThrowIfCancellationRequested();
        var file = GetStubFile(image);
        ct.ThrowIfCancellationRequested();
        var provider = new TemplateProvider(this, image, GetOrCreateTypeSystem(image, file, isPristine: false), ct);
        var dc = NewDecompiler(image, file, isPristine: false, ct);
        return Guard(() => Header(image, false) + Finish(dc.DecompileType(new FullTypeName(TopLevelOf(type).FullName)), image,
            annotate: true, select: t => MemberExtractor.Extract(t, type.Name, method.Name, method.ParameterNames), templateProvider: provider, declaringTypeFullName: type.FullName, compilation: dc.TypeSystem), $"{type.FullName}::{method.Name}");
    }

    public string DisassembleType(TypeModel type, CancellationToken ct = default)
    {
        ct.ThrowIfCancellationRequested();
        var image = ImageOf(type);
        if (image < 0) return "// no image";
        LiftType(type, ct);
        ct.ThrowIfCancellationRequested();
        var file = GetStubFile(image);
        ct.ThrowIfCancellationRequested();
        return Guard(() =>
        {
            var handle = FindType(file, type);
            if (handle.IsNil) return $"// Type {type.FullName} not found in stub module.";
            var (dis, writer) = NewDisassembler(file, ct);
            dis.DisassembleType(file, handle);
            return writer.ToString();
        }, type.FullName);
    }

    public string DisassembleMethod(TypeModel type, MethodModel method, CancellationToken ct = default)
    {
        ct.ThrowIfCancellationRequested();
        var image = ImageOf(type);
        if (image < 0) return "// no image";
        LiftMethods([method.Index], ct);
        ct.ThrowIfCancellationRequested();
        var file = GetStubFile(image);
        ct.ThrowIfCancellationRequested();
        return Guard(() =>
        {
            var handle = FindMethod(file, type, method);
            if (handle.IsNil) return $"// Method {type.FullName}::{method.Name} not found in stub module.";
            var (dis, writer) = NewDisassembler(file, ct);
            dis.DisassembleMethod(file, handle);
            return writer.ToString();
        }, $"{type.FullName}::{method.Name}");
    }

    /// <summary>Serialized stub image of an assembly (with currently lifted bodies), e.g. for export or accuracy tests.</summary>
    public byte[]? GetStubImage(int imageIndex) => CachedStubBytes(imageIndex);

    private readonly ConcurrentDictionary<int, (int LiftedCount, byte[]? Bytes)> _stubBytes = new();

    /// <summary>
    /// Stub bytes per image, re-serialized only when more methods were lifted (serializing a large assembly costs a
    /// fraction of a second). The bytes are stable between those points, so the cross-type access scan, which is keyed
    /// by array identity, runs once rather than per type.
    /// </summary>
    private byte[]? CachedStubBytes(int imageIndex)
    {
        var stub = _stubs.GetModule(imageIndex);
        lock (_stubImageGates.GetOrAdd(imageIndex, static _ => new Lock()))
        {
            if (_stubBytes.TryGetValue(imageIndex, out var c) && c.LiftedCount == stub.LiftedMethods.Count) return c.Bytes;
            var tWrite = ExportProfiler.Start();
            var bytes = _stubs.Write(stub);
            _stubBytes[imageIndex] = (stub.LiftedMethods.Count, bytes);
            ExportProfiler.RecordStubPe(tWrite);
            return bytes;
        }
    }

    public PEFile GetStubFile(int imageIndex)
    {
        var stub = _stubs.GetModule(imageIndex);
        lock (_stubImageGates.GetOrAdd(imageIndex, static _ => new Lock()))
        {
            if (_images.TryGetValue(imageIndex, out var cached) && cached.LiftedCount == stub.LiftedMethods.Count) return cached.File;
            var tStub = ExportProfiler.Start();
            var bytes = CachedStubBytes(imageIndex) ?? throw new InvalidOperationException($"Stub for {stub.AssemblyName} could not be written.");
            var peReader = new PEReader(ImmutableCollectionsMarshal.AsImmutableArray(bytes));
            var file = new PEFile(stub.Module.Name ?? stub.AssemblyName + ".dll", peReader);
            _images[imageIndex] = (stub.LiftedMethods.Count, file);
            _typeSystems.TryRemove((imageIndex, false), out _);
            ExportProfiler.RecordStubPe(tStub);
            return file;
        }
    }

    /// <summary>
    /// Batch decompilation of top-level types of one image. Bodies must already be lifted. Types are independent, so
    /// they are decompiled in parallel: one shared (thread-safe) type system, one <see cref="CSharpDecompiler"/> per
    /// worker, AST transforms are per-tree. Results are yielded in input order; failures are reported per type.
    /// </summary>
    public IEnumerable<(TypeModel Type, string CSharp, string Il)> DecompileImage(int imageIndex, IEnumerable<TypeModel> topLevelTypes, bool includeIl)
    {
        var types = topLevelTypes as IList<TypeModel> ?? topLevelTypes.ToList();
        var results = new (string Cs, string Il)[types.Count];
        DecompileImageCore(imageIndex, types, includeIl, (idx, _, cs, il) => results[idx] = (cs, il), CancellationToken.None, null);
        for (var i = 0; i < types.Count; i++) yield return (types[i], results[i].Cs, results[i].Il);
    }

    /// <summary>
    /// Streaming parallel batch decompilation: invokes <paramref name="onTypeDecompiled"/> directly on worker threads
    /// without buffering the entire assembly's decompiled output in memory.
    /// </summary>
    public void DecompileImage(int imageIndex, IEnumerable<TypeModel> topLevelTypes, bool includeIl,
        Action<TypeModel, string, string> onTypeDecompiled, CancellationToken ct = default, int? maxDegreeOfParallelism = null)
    {
        var types = topLevelTypes as IList<TypeModel> ?? topLevelTypes.ToList();
        DecompileImageCore(imageIndex, types, includeIl, (_, type, cs, il) => onTypeDecompiled(type, cs, il), ct, maxDegreeOfParallelism);
    }

    private void DecompileImageCore(int imageIndex, IList<TypeModel> types, bool includeIl,
        Action<int, TypeModel, string, string> sink, CancellationToken ct, int? maxDegreeOfParallelism)
    {
        if (types.Count == 0) return;
        var pristine = IsSubstitutedBcl(imageIndex) ? TryPristine(imageIndex) : null;
        MetadataFile file = pristine ?? GetStubFile(imageIndex);
        var crossTypeTokens = RelaxInlinedAccess && pristine is null && CachedStubBytes(imageIndex) is { } bytes ? CrossTypeTokens(bytes) : null;   // warm shared caches before fan-out
        var noAstTransforms = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_AST_TRANSFORMS") == "1";
        _ = Mapper();
        if (includeIl && pristine is null) _ = TypeMapFor(file);
        var isPristine = pristine is not null;
        var settings = isPristine ? CreateBclSettings() : CreateSettings();
        var typeSystem = new DecompilerTypeSystem(file, _sharedResolver, settings);
        var templateProvider = isPristine ? null : new TemplateProvider(this, imageIndex, typeSystem, ct);
        var options = new ParallelOptions { MaxDegreeOfParallelism = maxDegreeOfParallelism ?? Environment.ProcessorCount, CancellationToken = ct };
        // Schedule heaviest types first without range-chunk buffering so no worker is stranded on a huge class at the tail.
        var ordered = new int[types.Count];
        var weights = new int[types.Count];
        for (var idx = 0; idx < types.Count; idx++)
        {
            ordered[idx] = idx;
            weights[idx] = CountMethods(types[idx]);
        }
        Array.Sort(weights, ordered);
        Array.Reverse(ordered);

        Parallel.ForEach(Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering), options,
            () => new CSharpDecompiler(typeSystem, isPristine ? CreateBclSettings() : CreateSettings()),
            (i, _, decompiler) =>
            {
                ct.ThrowIfCancellationRequested();
                var t = types[i];
                var (cs, il) = DecompileSingleType(decompiler, file, imageIndex, t, isPristine, includeIl, crossTypeTokens, noAstTransforms, templateProvider);
                sink(i, t, cs, il);
                return decompiler;
            },
            _ => { });
    }

    private (string Cs, string Il) DecompileSingleType(
        CSharpDecompiler decompiler,
        MetadataFile file,
        int imageIndex,
        TypeModel t,
        bool isPristine,
        bool includeIl,
        HashSet<uint>? crossTypeTokens,
        bool noAstTransforms,
        Transforms.IInlinedCallTemplateProvider? templateProvider = null)
    {
        string cs;
        if (isPristine)
        {
            cs = Guard(() =>
            {
                var tBcl = ExportProfiler.Start();
                var res = decompiler.DecompileTypeAsString(new FullTypeName(t.FullName));
                ExportProfiler.RecordIlspyBcl(tBcl);
                return res;
            }, t.FullName);
        }
        else
        {
            cs = Guard(() =>
            {
                var tNat = ExportProfiler.Start();
                var syntax = decompiler.DecompileType(new FullTypeName(t.FullName));
                ExportProfiler.RecordIlspyNative(tNat);
                return Finish(syntax, imageIndex, annotate: true, crossTypeTokens: crossTypeTokens, noAstTransforms: noAstTransforms, templateProvider: templateProvider, declaringTypeFullName: t.FullName, compilation: decompiler.TypeSystem);
            }, t.FullName);
        }

        var il = includeIl && !isPristine ? Guard(() =>
        {
            var tIl = ExportProfiler.Start();
            var h = FindType(file, t);
            if (h.IsNil) { ExportProfiler.RecordIlDisasm(tIl); return ""; }
            var (dis, w) = NewDisassembler(file);
            dis.DisassembleType(file, h);
            ExportProfiler.RecordIlDisasm(tIl);
            return w.ToString();
        }, t.FullName) : "";

        return (cs, il);
    }

    internal readonly record struct BatchImageRequest(
        int ImageIndex,
        string ImageName,
        IReadOnlyList<TypeModel> TopLevelTypes,
        bool IncludeIl,
        bool Substituted);

    /// <summary>
    /// Cross-assembly batch decompilation with per-assembly compressed disk cache lookup. Large assemblies run one at
    /// a time (preserving L3 cache locality and keeping a single <see cref="DecompilerTypeSystem"/> alive), while
    /// small assemblies (&lt; 24 top-level types) run concurrently without per-assembly thread barriers.
    /// </summary>
    internal void DecompileImagesBatch(
        IReadOnlyList<BatchImageRequest> requests,
        Action<int, TypeModel, string, string> onTypeDecompiled,
        CancellationToken ct = default,
        int? maxDegreeOfParallelism = null)
    {
        if (requests.Count == 0) return;

        var noAstTransforms = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_AST_TRANSFORMS") == "1";
        var fingerprint = Annotations?.Fingerprint;
        var bclDir = _bcl.SearchDirectories.Count > 0 ? _bcl.SearchDirectories[0] : "";
        var showTokens = Annotations is not null;
        var useCache = !DecompileCache.IsDisabled && !noAstTransforms && !string.IsNullOrEmpty(fingerprint);

        var options = new ParallelOptions
        {
            MaxDegreeOfParallelism = maxDegreeOfParallelism ?? Environment.ProcessorCount,
            CancellationToken = ct,
        };

        // Phase 1: check per-assembly .dcache in parallel and compute cache keys for misses.
        var cacheKeys = new string?[requests.Count];
        var hitFlags = new bool[requests.Count];
        Parallel.For(0, requests.Count, options, reqIdx =>
        {
            var req = requests[reqIdx];
            if (req.TopLevelTypes.Count == 0)
            {
                hitFlags[reqIdx] = true;
                return;
            }
            var effectiveIl = req.IncludeIl && !req.Substituted;
            var key = useCache
                ? DecompileCache.ComputeKey(fingerprint!, req.ImageName, effectiveIl, SubstituteBcl, showTokens, bclDir, RelaxInlinedAccess)
                : null;
            cacheKeys[reqIdx] = key;
            if (key is null || !DecompileCache.TryRead(key, out var cached) || cached.Count != req.TopLevelTypes.Count)
                return;

            var byIndex = new Dictionary<int, TypeModel>(req.TopLevelTypes.Count);
            foreach (var t in req.TopLevelTypes) byIndex[t.Index] = t;
            var matched = new TypeModel[cached.Count];
            var seen = new HashSet<int>(cached.Count);
            for (var j = 0; j < cached.Count; j++)
            {
                var entry = cached[j];
                if (!seen.Add(entry.TypeIndex) || !byIndex.TryGetValue(entry.TypeIndex, out var tm))
                    return;
                matched[j] = tm;
            }

            hitFlags[reqIdx] = true;
            for (var j = 0; j < cached.Count; j++)
            {
                ct.ThrowIfCancellationRequested();
                var entry = cached[j];
                onTypeDecompiled(reqIdx, matched[j], entry.CSharpText, entry.IlText);
            }
        });

        var largeMisses = new List<(int ReqIdx, int TotalMethods)>();
        var smallMisses = new List<int>();
        for (var i = 0; i < requests.Count; i++)
        {
            if (hitFlags[i] || requests[i].TopLevelTypes.Count == 0) continue;
            var types = requests[i].TopLevelTypes;
            if (types.Count >= 24)
            {
                var totalWeight = 0;
                for (var k = 0; k < types.Count; k++) totalWeight += CountMethods(types[k]);
                largeMisses.Add((i, totalWeight));
            }
            else
            {
                smallMisses.Add(i);
            }
        }
        if (largeMisses.Count == 0 && smallMisses.Count == 0) return;

        largeMisses.Sort(static (a, b) => b.TotalMethods.CompareTo(a.TotalMethods));
        _ = Mapper();

        var cacheWriteTasks = new ConcurrentBag<Task>();
        using var cacheWriteGate = new SemaphoreSlim(2, 2);
        try
        {
            // Large misses: one DecompilerTypeSystem at a time for L3 cache locality and bounded GC working set.
            foreach (var (reqIdx, _) in largeMisses)
            {
                ct.ThrowIfCancellationRequested();
                var req = requests[reqIdx];
                var effectiveIl = req.IncludeIl && !req.Substituted;
                var pristine = IsSubstitutedBcl(req.ImageIndex) ? TryPristine(req.ImageIndex) : null;
                var isPristine = pristine is not null;
                MetadataFile file = pristine ?? GetStubFile(req.ImageIndex);
                var crossTypeTokens = RelaxInlinedAccess && !isPristine && CachedStubBytes(req.ImageIndex) is { } bytes ? CrossTypeTokens(bytes) : null;
                if (effectiveIl && !isPristine) _ = TypeMapFor(file);
                var settings = isPristine ? CreateBclSettings() : CreateSettings();
                var typeSystem = new DecompilerTypeSystem(file, _sharedResolver, settings);
                var templateProvider = isPristine ? null : new TemplateProvider(this, req.ImageIndex, typeSystem, ct);

                var types = req.TopLevelTypes;
                var ordered = new int[types.Count];
                var weights = new int[types.Count];
                for (var idx = 0; idx < types.Count; idx++)
                {
                    ordered[idx] = idx;
                    weights[idx] = CountMethods(types[idx]);
                }
                Array.Sort(weights, ordered);
                Array.Reverse(ordered);

                var key = cacheKeys[reqIdx];
                var cacheBuf = key is not null ? new CachedDecompiledType[types.Count] : null;

                Parallel.ForEach(
                    Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering),
                    options,
                    () => new CSharpDecompiler(typeSystem, isPristine ? CreateBclSettings() : CreateSettings()),
                    (slot, _, decompiler) =>
                    {
                        ct.ThrowIfCancellationRequested();
                        var t = types[slot];
                        var (cs, il) = DecompileSingleType(decompiler, file, req.ImageIndex, t, isPristine, effectiveIl, crossTypeTokens, noAstTransforms, templateProvider);
                        onTypeDecompiled(reqIdx, t, cs, il);
                        if (cacheBuf is not null)
                            cacheBuf[slot] = new CachedDecompiledType(t.Index, Workspace.WorkspaceSerializer.Sanitize(t.Name), cs, il);
                        return decompiler;
                    },
                    _ => { });

                if (cacheBuf is not null)
                {
                    cacheWriteTasks.Add(Task.Run(() =>
                    {
                        cacheWriteGate.Wait();
                        try { DecompileCache.Write(key!, cacheBuf); }
                        finally { cacheWriteGate.Release(); }
                    }, CancellationToken.None));
                }
            }

            // Small misses: fan out across assemblies so workers stay busy without per-assembly barriers.
            if (smallMisses.Count > 0)
            {
                Parallel.ForEach(smallMisses, options, reqIdx =>
                {
                    ct.ThrowIfCancellationRequested();
                    var req = requests[reqIdx];
                    var effectiveIl = req.IncludeIl && !req.Substituted;
                    var pristine = IsSubstitutedBcl(req.ImageIndex) ? TryPristine(req.ImageIndex) : null;
                    var isPristine = pristine is not null;
                    MetadataFile file = pristine ?? GetStubFile(req.ImageIndex);
                    var crossTypeTokens = RelaxInlinedAccess && !isPristine && CachedStubBytes(req.ImageIndex) is { } bytes ? CrossTypeTokens(bytes) : null;
                    if (effectiveIl && !isPristine) _ = TypeMapFor(file);
                    var settings = isPristine ? CreateBclSettings() : CreateSettings();
                    var typeSystem = new DecompilerTypeSystem(file, _sharedResolver, settings);
                    var templateProvider = isPristine ? null : new TemplateProvider(this, req.ImageIndex, typeSystem, ct);
                    var decompiler = new CSharpDecompiler(typeSystem, settings);

                    var types = req.TopLevelTypes;
                    var key = cacheKeys[reqIdx];
                    var cacheBuf = key is not null ? new CachedDecompiledType[types.Count] : null;

                    for (var slot = 0; slot < types.Count; slot++)
                    {
                        ct.ThrowIfCancellationRequested();
                        var t = types[slot];
                        var (cs, il) = DecompileSingleType(decompiler, file, req.ImageIndex, t, isPristine, effectiveIl, crossTypeTokens, noAstTransforms, templateProvider);
                        onTypeDecompiled(reqIdx, t, cs, il);
                        if (cacheBuf is not null)
                            cacheBuf[slot] = new CachedDecompiledType(t.Index, Workspace.WorkspaceSerializer.Sanitize(t.Name), cs, il);
                    }

                    if (cacheBuf is not null)
                    {
                        cacheWriteTasks.Add(Task.Run(() =>
                        {
                            cacheWriteGate.Wait();
                            try { DecompileCache.Write(key!, cacheBuf); }
                            finally { cacheWriteGate.Release(); }
                        }, CancellationToken.None));
                    }
                });
            }
        }
        finally
        {
            if (!cacheWriteTasks.IsEmpty)
                Task.WhenAll(cacheWriteTasks).GetAwaiter().GetResult();
        }
    }

    private static int CountMethods(TypeModel t)
    {
        var count = t.Methods.Count;
        foreach (var n in t.NestedTypes) count += CountMethods(n);
        return count;
    }

    // ------------------------------------------------------------------ internals

    private TypeModel? FindImageType(int imageIndex, string typeFullName)
    {
        var map = _imageTypesByName.GetOrAdd(imageIndex, idx =>
        {
            var dict = new Dictionary<string, TypeModel>(StringComparer.Ordinal);
            var (start, count) = _stubs.ImageTypeRange(idx);
            for (var i = 0; i < count; i++)
            {
                var t = _model.Types[start + i];
                dict.TryAdd(t.FullName, t);
            }
            return dict;
        });
        return map.GetValueOrDefault(typeFullName);
    }

    private sealed class TemplateProvider(
        DecompilerService owner,
        int imageIndex,
        DecompilerTypeSystem sharedTypeSystem,
        CancellationToken ct) : Transforms.IInlinedCallTemplateProvider
    {
        public IReadOnlyList<Transforms.CalleeTemplate> GetTemplatesForType(string typeFullName)
        {
            var key = (imageIndex, typeFullName);
            if (owner._inlinedTemplateCache.TryGetValue(key, out var cached))
                return cached;

            var inProg = t_inProgressTemplateTypes ??= new HashSet<string>(StringComparer.Ordinal);
            if (!inProg.Add(typeFullName))
                return [];

            try
            {
                var tm = owner.FindImageType(imageIndex, typeFullName);
                if (tm is null || tm.Name.Contains('<') || tm.GenericParameters.Count > 0)
                {
                    owner._inlinedTemplateCache[key] = [];
                    return [];
                }

                // Lift eligible helper methods lazily before taking the per-type extraction gate.
                var liftedNow = 0;
                if (owner.BodyProvider is not null)
                {
                    var methodIndices = new List<int>();
                    foreach (var m in tm.Methods)
                    {
                        if (m.Name is ".ctor" or ".cctor" || m.Name.Contains('<') || m.IsAbstract)
                            continue;
                        methodIndices.Add(m.Index);
                    }
                    if (methodIndices.Count > 0)
                        liftedNow = owner.BodyProvider.EnsureLifted(methodIndices, ct);
                }

                lock (owner._inlinedTemplateGates.GetOrAdd(key, static _ => new Lock()))
                {
                    if (owner._inlinedTemplateCache.TryGetValue(key, out cached))
                        return cached;

                    var ts = sharedTypeSystem;
                    if (liftedNow > 0)
                    {
                        var freshFile = owner.GetStubFile(imageIndex);
                        ts = owner.GetOrCreateTypeSystem(imageIndex, freshFile, isPristine: false);
                    }

                    try
                    {
                        var decompiler = new CSharpDecompiler(ts, CreateSettings()) { CancellationToken = ct };
                        var syntax = decompiler.DecompileType(new FullTypeName(TopLevelOf(tm).FullName));
                        var flags = Transforms.AstWalk.ScanFlags(syntax);
                        IReadOnlyList<Transforms.CalleeTemplate> preTemplates = [];
                        if (flags.HasBodies)
                        {
                            owner.ApplyCoreAndLoopTransforms(syntax, imageIndex, in flags, recordErrorLog: false);
                            Transforms.LocalDeclarationCleaner.PruneUnreachable(syntax);
                            preTemplates = Transforms.TemplateExtractor.ExtractFromType(syntax, tm.FullName);
                            Transforms.InlinedCallReconstructor.Apply(syntax, provider: null, declaringTypeFullName: tm.FullName);
                        }
                        var postTemplates = Transforms.TemplateExtractor.ExtractFromType(syntax, tm.FullName);
                        var extracted = preTemplates.Count > 0
                            ? Transforms.TemplateExtractor.MergeTemplates(postTemplates, preTemplates)
                            : postTemplates;
                        owner._inlinedTemplateCache[key] = extracted;
                        return extracted;
                    }
                    catch (OperationCanceledException) { throw; }
                    catch
                    {
                        owner._inlinedTemplateCache[key] = [];
                        return [];
                    }
                }
            }
            finally
            {
                inProg.Remove(typeFullName);
            }
        }
    }

    private int ImageOf(TypeModel type) => _stubs.ImageOfType(type.Index);

    private static TypeModel TopLevelOf(TypeModel t)
    {
        while (t.DeclaringType is not null) t = t.DeclaringType;
        return t;
    }

    private bool IsSubstitutedBcl(int image) => SubstituteBcl && BclReferenceProvider.IsBclAssembly(_stubs.ImageName(image));

    private PEFile? TryPristine(int image) => LoadBcl(_stubs.ImageName(image));

    private PEFile? LoadBcl(string name) => _bclFiles.GetOrAdd(name, n =>
    {
        var path = _bcl.Find(n);
        if (path is null) return null;
        try
        {
            var bytes = File.ReadAllBytes(path);
            return new PEFile(path, new PEReader(ImmutableCollectionsMarshal.AsImmutableArray(bytes)));
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Decompilation, DiagnosticCodes.BclReferenceMissing, $"Cannot load BCL reference '{path}': {ex.Message}", new() { File = path }, ex);
            return null;
        }
    });

    private string Header(int image, bool pristine) => pristine
        ? $"// [BCL substituted] {_stubs.ImageName(image)} decompiled from pristine reference assembly: {_bcl.Find(_stubs.ImageName(image))}\n"
        : $"// {_stubs.ImageName(image)} — reconstructed from IL2CPP metadata + lifted native code\n";

    private void LiftType(TypeModel type, CancellationToken ct = default)
    {
        var image = ImageOf(type);
        if (image >= 0 && BodyProvider is not null && !_preLiftedImages.ContainsKey(image))
        {
            var (start, count) = _stubs.ImageTypeRange(image);
            var totalMethods = 0;
            for (var ti = start; ti < start + count; ti++)
            {
                totalMethods += _model.Types[ti].Methods.Count;
                if (totalMethods > InteractivePreLiftMethodLimit) break;
            }
            if (totalMethods <= InteractivePreLiftMethodLimit)
            {
                var allImageMethods = new List<int>(totalMethods);
                for (var ti = start; ti < start + count; ti++)
                    foreach (var m in _model.Types[ti].Methods)
                        allImageMethods.Add(m.Index);
                LiftMethods(allImageMethods, ct);
                _preLiftedImages.TryAdd(image, 0);
                return;
            }
        }

        var all = new List<int>();
        void Collect(TypeModel t) { all.AddRange(t.Methods.Select(m => m.Index)); foreach (var n in t.NestedTypes) Collect(n); }
        Collect(TopLevelOf(type));
        LiftMethods(all, ct);
    }

    private void LiftMethods(IEnumerable<int> methods, CancellationToken ct = default) =>
        BodyProvider?.EnsureLifted(methods, ct);

    private DecompilerTypeSystem GetOrCreateTypeSystem(int imageIndex, MetadataFile file, bool isPristine)
    {
        var key = (imageIndex, isPristine);
        if (_typeSystems.TryGetValue(key, out var cached) && ReferenceEquals(cached.File, file))
            return cached.TypeSystem;
        var ts = new DecompilerTypeSystem(file, _sharedResolver, isPristine ? CreateBclSettings() : CreateSettings());
        _typeSystems[key] = (file, ts);
        return ts;
    }

    private CSharpDecompiler NewDecompiler(int imageIndex, MetadataFile file, bool isPristine, CancellationToken ct = default) =>
        new(GetOrCreateTypeSystem(imageIndex, file, isPristine), isPristine ? CreateBclSettings() : CreateSettings()) { CancellationToken = ct };

    /// <summary>
    /// Directory of the publicized reference copies the exported project compiles against (see
    /// <see cref="Workspace.ProjectReferences"/>). A member that the stub reports as inaccessible is checked against
    /// the copy the compiler actually sees: publicizing (and the project's reference set) is what decides whether the
    /// lifted call binds or has to become a native call.
    /// </summary>
    public string? ReferenceDirectory { get; set; }

    private readonly ConcurrentDictionary<string, Dictionary<string, AsmResolver.DotNet.TypeDefinition>?> _referenceTypes = new(StringComparer.OrdinalIgnoreCase);

    private Dictionary<string, AsmResolver.DotNet.TypeDefinition>? LoadReferenceTypes(int imageIndex)
    {
        if (ReferenceDirectory is not { } dir) return null;
        var imageName = _stubs.ImageName(imageIndex);
        return _referenceTypes.GetOrAdd(imageName, name =>
        {
            var path = Path.Combine(dir, name);
            if (!File.Exists(path)) return null;
            try
            {
                var module = AsmResolver.DotNet.ModuleDefinition.FromFile(path);
                var map = new Dictionary<string, AsmResolver.DotNet.TypeDefinition>(StringComparer.Ordinal);
                foreach (var type in module.GetAllTypes())
                    if (type.FullName is { } full) map.TryAdd(full, type);
                return map;
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException or BadImageFormatException) { return null; }
        });
    }

    /// <summary>
    /// True when the compiled project can call this member directly: the publicized reference copy declares the same
    /// declaring type with a public member of that name. Such a call is exactly what the original source had, so it must
    /// stay a call instead of becoming <c>CallNative("inaccessible:…")</c>.
    /// </summary>
    public bool IsVisibleInReference(IMember member)
    {
        if (member.DeclaringTypeDefinition is not { } decl || member.ParentModule?.AssemblyName is not { } assemblyName) return false;
        var image = _stubs.FindImage(assemblyName);
        if (image < 0 || LoadReferenceTypes(image) is not { } types) return false;
        if (!types.TryGetValue(AsmResolverName(decl), out var type)) return false;
        foreach (var m in type.Methods)
            if (m.Name == member.Name && (m.Attributes & AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.MemberAccessMask)
                    == AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public) return true;
        foreach (var f in type.Fields)
            if (f.Name == member.Name && (f.Attributes & AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.FieldAccessMask)
                    == AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public) return true;
        return false;
    }

    /// <summary>Nested type name in AsmResolver's form (<c>Ns.Outer/Inner</c>), matching <c>TypeDefinition.FullName</c>.</summary>
    private static string AsmResolverName(ITypeDefinition type) => type.DeclaringTypeDefinition is { } outer
        ? AsmResolverName(outer) + "/" + type.Name
        : type.Namespace.Length == 0 ? type.Name : type.Namespace + "." + type.Name;

    private bool HasPublicBooleanForwarder(IMethod method)
    {
        if (method.DeclaringTypeDefinition is not { TypeParameterCount: 0 } type
            || method.ParentModule?.AssemblyName is not { } name || !BclReferenceProvider.IsBclAssembly(name)
            || LoadBcl(name) is not { } file
            || TypeMapFor(file).GetValueOrDefault(type.ReflectionName) is not { IsNil: false } handle)
            return false;

        var metadata = file.Metadata;
        var methods = metadata.GetTypeDefinition(handle).GetMethods();
        var target = default(MethodDefinitionHandle);
        foreach (var candidate in methods)
        {
            var definition = metadata.GetMethodDefinition(candidate);
            if ((definition.Attributes & MethodAttributes.MemberAccessMask) != MethodAttributes.Family
                || !metadata.StringComparer.Equals(definition.Name, method.Name)
                || !metadata.GetBlobBytes(definition.Signature).AsSpan().SequenceEqual((ReadOnlySpan<byte>)[0x20, 1, 0x01, 0x02]))
                continue;
            if (!target.IsNil) return false;
            target = candidate;
        }
        if (target.IsNil) return false;

        foreach (var candidate in methods)
        {
            var definition = metadata.GetMethodDefinition(candidate);
            var access = definition.Attributes;
            if ((access & MethodAttributes.MemberAccessMask) != MethodAttributes.Public
                || (access & (MethodAttributes.Virtual | MethodAttributes.Final)) == MethodAttributes.Virtual
                || definition.RelativeVirtualAddress == 0
                || !metadata.StringComparer.Equals(definition.Name, method.Name)
                || !metadata.GetBlobBytes(definition.Signature).AsSpan().SequenceEqual((ReadOnlySpan<byte>)[0x20, 0, 0x01]))
                continue;

            // Only a wrapper that performs precisely ldarg.0; ldc.i4.1; callvirt target; ret is equivalent.
            var body = file.Reader.GetMethodBody(definition.RelativeVirtualAddress).GetILContent().AsSpan();
            if (body is [0x02, 0x17, 0x6F, _, _, _, _, 0x2A]
                && BinaryPrimitives.ReadInt32LittleEndian(body[3..]) == MetadataTokens.GetToken(target))
                return true;
        }
        return false;
    }

    private (ReflectionDisassembler, StringWriter) NewDisassembler(MetadataFile file, CancellationToken ct = default)
    {
        var writer = new StringWriter();
        var output = new PlainTextOutput(writer);
        var dis = new ReflectionDisassembler(output, ct)
        {
            AssemblyResolver = _sharedResolver,
            DetectControlStructure = true,
            ShowSequencePoints = false,
        };
        return (dis, writer);
    }

    private string Guard(Func<string> action, string what)
    {
        try { return action(); }
        catch (OperationCanceledException) { throw; }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Decompilation, DiagnosticCodes.DecompilationFailed, $"Decompiling {what} failed: {ex.Message}", new() { TypeName = what }, ex);
            ErrorLog.Add("(decompiler)", "DecompilationFailure", what, null, ex.ToString(), "Member output replaced by a failure comment.");
            return $"// Decompilation of {what} failed: {ex.GetType().Name}: {ex.Message}";
        }
    }

    private static Dictionary<string, TypeDefinitionHandle> TypeMapFor(MetadataFile file) =>
        TypeHandleCache.GetValue(file, static f =>
        {
            var reader = f.Metadata;
            var map = new Dictionary<string, TypeDefinitionHandle>(reader.TypeDefinitions.Count, StringComparer.Ordinal);
            foreach (var h in reader.TypeDefinitions)
                map.TryAdd(h.GetFullTypeName(reader).ReflectionName, h);
            return map;
        });

    private static TypeDefinitionHandle FindType(MetadataFile file, TypeModel type) =>
        TypeMapFor(file).GetValueOrDefault(type.FullName);

    /// <summary>Methods are matched by name and position among same-named overloads (stub order mirrors metadata order).</summary>
    private static MethodDefinitionHandle FindMethod(MetadataFile file, TypeModel type, MethodModel method)
    {
        var th = FindType(file, type);
        if (th.IsNil) return default;
        var reader = file.Metadata;
        var overloadOrdinal = type.Methods.TakeWhile(m => m != method).Count(m => m.Name == method.Name);
        var seen = 0;
        foreach (var mh in reader.GetTypeDefinition(th).GetMethods())
        {
            if (reader.GetString(reader.GetMethodDefinition(mh).Name) != method.Name) continue;
            if (seen++ == overloadOrdinal) return mh;
        }
        return default;
    }

    /// <summary>Resolves references to other stubs, or to pristine BCL assemblies when substitution is enabled.</summary>
    private sealed class Resolver(DecompilerService owner) : IAssemblyResolver
    {
        public MetadataFile? Resolve(IAssemblyReference reference)
        {
            var name = reference.Name;
            if (owner.SubstituteBcl && BclReferenceProvider.IsBclAssembly(name) && owner.LoadBcl(name) is { } pristine) return pristine;
            var image = owner._stubs.FindImage(name);
            if (image >= 0) return owner.GetStubFile(image);
            // Facade/forwarded BCL assemblies not present in the build (e.g. netstandard) fall back to the reference set.
            return BclReferenceProvider.IsBclAssembly(name) ? owner.LoadBcl(name) : null;
        }

        public MetadataFile? ResolveModule(MetadataFile mainModule, string moduleName) => null;

        public Task<MetadataFile?> ResolveAsync(IAssemblyReference reference) => Task.FromResult(Resolve(reference));

        public Task<MetadataFile?> ResolveModuleAsync(MetadataFile mainModule, string moduleName) => Task.FromResult<MetadataFile?>(null);
    }
}
