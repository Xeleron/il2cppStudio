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
/// <para>
/// Lock order (always acquire left to right; no path takes a later lock before an earlier one):
/// workspace <c>_renderGate</c> → <c>_renderCacheGate</c>; <c>_renderGate</c> → DecompilerService locks;
/// inlined-template gate (<c>_inlinedTemplateGates[key]</c>) → stub-image gate (<c>_stubImageGates[image]</c>)
/// → <c>StubAssemblyBuilder</c> stub lock → <c>StubAssemblyBuilder._gate</c>. The stub-image gates are
/// re-entrant within one call chain (GetStubFile → CachedStubBytes). Template-cache trims take no gates.
/// </para>
/// </summary>
public sealed class DecompilerService : IDisposable
{
    private const int InteractivePreLiftMethodLimit = 1500;

    private readonly StubAssemblyBuilder _stubs;
    private readonly MetadataModel _model;
    private readonly BclReferenceProvider _bcl;
    internal BclReferenceProvider Bcl => _bcl;
    private readonly IDiagnosticSink _sink;
    private readonly bool _is64Bit;
    private readonly ConcurrentDictionary<int, (int LiftedCount, PEFile File)> _images = new();
    private readonly ConcurrentDictionary<string, PEFile?> _bclFiles = new(StringComparer.OrdinalIgnoreCase);
    private readonly Lazy<IReadOnlySet<string>> _coreReferenceTypeNames;
    private readonly Lazy<IReadOnlySet<string>> _allReferenceTypeNames;
    private readonly Lazy<IReadOnlySet<string>> _allReferenceNestedTypeNames;
    private readonly ConcurrentDictionary<(int ImageIndex, bool IsPristine, LanguageVersion NormalizedVersion), (MetadataFile File, DecompilerTypeSystem TypeSystem)> _typeSystems = new();
    private readonly ConcurrentDictionary<int, byte> _preLiftedImages = new();
    private sealed class TemplateCacheEntry(IReadOnlyList<Transforms.CalleeTemplate> templates)
    {
        public IReadOnlyList<Transforms.CalleeTemplate> Templates { get; } = templates;
        public int Uses;
    }

    private readonly ConcurrentDictionary<(int ImageIndex, string TypeFullName), TemplateCacheEntry> _inlinedTemplateCache = new();
    private readonly ConcurrentDictionary<(int ImageIndex, string TypeFullName), Lock> _inlinedTemplateGates = new();
    private readonly ConcurrentQueue<(int ImageIndex, string TypeFullName)> _inlinedTemplateOrder = new();
    private readonly ConcurrentDictionary<int, Dictionary<string, TypeModel>> _imageTypesByName = new();
    [ThreadStatic] private static HashSet<string>? t_inProgressTemplateTypes;

    public bool SubstituteBcl { get; set; }

    /// <summary>When true, widens private/protected members accessed cross-type by inlined native code to internal.</summary>
    public bool RelaxInlinedAccess { get; set; } = false;

    private LanguageVersion _languageVersion = CSharpLanguageVersions.Default;

    /// <summary>Target C# language version for decompilation. Changing it invalidates cached templates.</summary>
    public LanguageVersion LanguageVersion
    {
        get => _languageVersion;
        set
        {
            if (CSharpLanguageVersions.Normalize(value) == CSharpLanguageVersions.Normalize(_languageVersion))
            {
                _languageVersion = value;
                return;
            }
            _languageVersion = value;
            _inlinedTemplateCache.Clear();
            _inlinedTemplateOrder.Clear();
        }
    }

    /// <summary>Optional export-only AST identifier sanitization context (active when <c>--sanitize-names</c> is enabled).</summary>
    internal Transforms.ExportSanitizationContext? SanitizationContext { get; set; }

    /// <summary>Token/RVA annotations and fallback explanations (null = plain output).</summary>
    public AnnotationContext? Annotations { get; set; }

    /// <summary>Decompiler warnings and lift notes removed from the C# output.</summary>
    public DecompilationErrorLog ErrorLog { get; set; } = new();

    private EntityMapper? _mapper;

    private static readonly ICSharpCode.Decompiler.CSharp.OutputVisitor.CSharpFormattingOptions SharedFormattingOptions =
        CreateSettings().CSharpFormattingOptions;

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<MetadataFile, Dictionary<string, TypeDefinitionHandle>> TypeHandleCache = new();
    private readonly System.Runtime.CompilerServices.ConditionalWeakTable<byte[], HashSet<uint>> _crossTypeTokens = new();
    // Private members accessed cross-type in lifted reconstructions (invisible to the stub scanner),
    // accumulated per image with first-seen sequence; declaring types finished earlier are retried.
    private readonly ConcurrentDictionary<(int Image, uint Token), (string DeclaringType, long FirstSeen)> _astCrossTypeTokens = new();
    // Protected overrides whose base was not yet widened when the tree finished, keyed by the
    // base member token they need so the retry pass can re-emit them together with the base.
    private readonly ConcurrentDictionary<(int Image, uint Token, string TypeName), long> _unmetOverrideBases = new();
    private readonly ConcurrentDictionary<(int Image, string Type), long> _finishedTypeSeq = new();
    private long _finishSeq;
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

    // Declaring types finished before a cross-type access to their private members was
    // collected from another type's tree are re-decompiled once with the union token set,
    // so the widening lands regardless of per-type processing order.
    private void RetryStaleAccessDecls(
        int imageIndex,
        IEnumerable<TypeModel> typesSource,
        HashSet<uint>? scannerTokens,
        Func<TypeModel, HashSet<uint>, (string Cs, string Il)> redecompile,
        Action<int, TypeModel, string, string> sink)
    {
        if (scannerTokens is null || !RelaxInlinedAccess) return;
        var types = typesSource as IList<TypeModel> ?? typesSource.ToList();
        var union = new HashSet<uint>(scannerTokens);
        var staleDecls = new HashSet<string>(StringComparer.Ordinal);
        foreach (var ((img, token), (declName, firstSeen)) in _astCrossTypeTokens)
        {
            if (img != imageIndex) continue;
            union.Add(token);
            string? topLevel = null;
            foreach (var t in types)
            {
                if (declName == t.FullName
                    || declName.StartsWith(t.FullName + "+", StringComparison.Ordinal)
                    || declName.StartsWith(t.FullName + ".", StringComparison.Ordinal)
                    || declName.StartsWith(t.FullName + "/", StringComparison.Ordinal))
                { topLevel = t.FullName; break; }
            }
            if (topLevel is not null
                && _finishedTypeSeq.TryGetValue((imageIndex, topLevel), out var finishedSeq)
                && firstSeen > finishedSeq)
                staleDecls.Add(topLevel);
        }
        foreach (var ((img, token, typeName), recordedSeq) in _unmetOverrideBases)
        {
            if (img != imageIndex) continue;
            if (!_astCrossTypeTokens.TryGetValue((img, token), out var baseEntry)) continue;
            if (baseEntry.FirstSeen > recordedSeq)
                staleDecls.Add(typeName);
        }
        if (staleDecls.Count == 0) return;
        for (var i = 0; i < types.Count; i++)
        {
            if (!staleDecls.Contains(types[i].FullName)) continue;
            var (cs, il) = redecompile(types[i], union);
            sink(i, types[i], cs, il);
        }
    }

    /// <summary>Annotates (stub output only), prints and scrubs a syntax tree.</summary>
    private string Finish(ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree, int image, bool annotate,
        Func<ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree, ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree?>? select = null,
        HashSet<uint>? crossTypeTokens = null, bool? noAstTransforms = null,
        Transforms.IInlinedCallTemplateProvider? templateProvider = null, string? declaringTypeFullName = null,
        ICompilation? compilation = null)
    {
        var (flags, skipAstTransforms) = PrepareTree(tree, image, annotate, noAstTransforms, declaringTypeFullName, compilation);
        return FinishPrepared(tree, image, annotate, in flags, skipAstTransforms, select, crossTypeTokens,
            templateProvider, declaringTypeFullName, compilation);
    }

    /// <summary>
    /// First half of <see cref="Finish"/>: identifier normalization, annotation, annotation-dependent
    /// repair passes and the core/loop transforms. Split out so a batch export can prepare every
    /// type's tree once, extract inlined-call templates from clones of the prepared trees (instead
    /// of re-decompiling and re-transforming each callee type on first reference), and then finish
    /// the same trees. The prepared tree must not be finished twice.
    /// </summary>
    private (Transforms.TreeFlags Flags, bool SkipAstTransforms) PrepareTree(
        ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree, int image, bool annotate,
        bool? noAstTransforms, string? declaringTypeFullName, ICompilation? compilation, bool recordErrorLog = true)
    {
        // Identifier tokens the decompiler leaves unset (real null) on unresolved names are
        // normalized to empty strings here and again before the hygiene stage, so passes that
        // key dictionaries or render type names never see a null name.
        foreach (var st0 in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.SimpleType>(tree))
            if (st0.Identifier is null) st0.Identifier = "";
        foreach (var mt0 in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.MemberType>(tree))
        {
            string? memberName0 = null;
            try { memberName0 = mt0.MemberName; } catch (NullReferenceException) { /* unset token */ }
            if (memberName0 is null) mt0.MemberName = "";
        }
        Transforms.CompileFixups.MarkReturnOverloads(tree, _stubs, image);
        var tAnn = ExportProfiler.Start();
        if (annotate && Annotations is { } a && Mapper() is { } mapper) new AstAnnotator(a, mapper).Annotate(tree);
        ExportProfiler.RecordFinishAnnotate(tAnn);
        if (annotate)
        {
            // Qualify ambiguous type names and unwrap ref arguments while the decompiler's resolution
            // annotations are still on the original nodes; later passes rebuild nodes and drop them.
            // Both passes are idempotent and run again in the hygiene stage below.
            if (Transforms.PassSwitch.IsEnabled("AmbiguousTypeQualification.Apply"))
                Transforms.AmbiguousTypeQualification.Apply(tree, compilation, _model, _coreReferenceTypeNames.Value, declaringTypeFullName, _allReferenceTypeNames.Value, _allReferenceNestedTypeNames.Value);
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.UnwrapRefArgumentsToValueParameters")) Transforms.CompileFixups.UnwrapRefArgumentsToValueParameters(tree, compilation);
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.CastAmbiguousNullArguments")) Transforms.CompileFixups.CastAmbiguousNullArguments(tree);
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.RepairErasedArguments")) Transforms.CompileFixups.RepairErasedArguments(tree, compilation, _model);
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.RepairErasedAssignments")) Transforms.CompileFixups.RepairErasedAssignments(tree, _model);
            if (Transforms.PassSwitch.IsEnabled("SharedGenericRecovery.RestoreConstrainedReceiverCasts")) Transforms.SharedGenericRecovery.RestoreConstrainedReceiverCasts(tree);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.RestoreDirectBaseCalls")) Transforms.CallBindingRepair.RestoreDirectBaseCalls(tree);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.RestorePublicBooleanForwarders")) Transforms.CallBindingRepair.RestorePublicBooleanForwarders(tree, HasPublicBooleanForwarder);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.DropRedundantRefWrappers")) Transforms.CallBindingRepair.DropRedundantRefWrappers(tree);
            // Identity reinterpretations of already-long values drop here, while the
            // resolution annotations the gate reads are still on the original nodes.
            if (Transforms.PassSwitch.IsEnabled("NativeEscapeSanitizer.DropIdentityReinterprets")) Transforms.NativeEscapeSanitizer.DropIdentityReinterprets(tree);
        }

        // Diagnostic switch: IL2CPPSTUDIO_NO_AST_TRANSFORMS=1 prints the raw ILSpy tree (no coroutine / else-if rewrites).
        var skipAstTransforms = noAstTransforms ?? (EnvSwitches.IsOn(EnvSwitches.NoAstTransforms));
        var flags = annotate ? Transforms.AstWalk.ScanFlags(tree) : default;
        if (annotate && flags.HasBodies && !skipAstTransforms)
        {
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.RestoreByRefValueConversions")) Transforms.CallBindingRepair.RestoreByRefValueConversions(tree);
            ApplyCoreAndLoopTransforms(tree, image, in flags, recordErrorLog, compilation);
            flags = Transforms.AstWalk.ScanFlags(tree);
        }
        return (flags, skipAstTransforms);
    }

    /// <summary>Second half of <see cref="Finish"/>: hygiene, reconstruction, print and scrub.</summary>
    private string FinishPrepared(ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree, int image, bool annotate,
        in Transforms.TreeFlags flagsIn, bool skipAstTransforms,
        Func<ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree, ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree?>? select,
        HashSet<uint>? crossTypeTokens,
        Transforms.IInlinedCallTemplateProvider? templateProvider, string? declaringTypeFullName,
        ICompilation? compilation)
    {
        var flags = flagsIn;
        var tHyg = ExportProfiler.Start();
        if (annotate)
        {
            var tSub = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("InheritedStaticSimplifier.Apply")) Transforms.InheritedStaticSimplifier.Apply(tree);
            ExportProfiler.RecordHygInheritedStatic(tSub);

            tSub = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("ExplicitImplementationFixer.Apply")) Transforms.ExplicitInterfaces.ExplicitImplementationFixer.Apply(tree, in flags, compilation);
            ExportProfiler.RecordHygExplicitImpl(tSub);

            tSub = ExportProfiler.Start();
            var tGetter = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("InlinedGetterRestorer.Apply")) Transforms.InlinedGetterRestorer.Apply(tree, in flags);
            ExportProfiler.RecordGetterRestorer(tGetter);
            var tReconstruct = ExportProfiler.Start();
            if (!skipAstTransforms && templateProvider is not null && Transforms.PassSwitch.IsEnabled("InlinedCallReconstructor.Apply"))
            {
                if (Transforms.PassSwitch.IsEnabled("LocalDeclarationCleaner.PruneUnreachable")) Transforms.LocalDeclarationCleaner.PruneUnreachable(tree);
                if (Transforms.InlinedCallReconstructor.Apply(tree, templateProvider, declaringTypeFullName))
                {
                    InlineSingleUseTemps(tree);
                    if (Transforms.PassSwitch.IsEnabled("LocalDeclarationCleaner.PruneDeadWriteOnlyLocals")) Transforms.LocalDeclarationCleaner.PruneDeadWriteOnlyLocals(tree);
                    flags = Transforms.AstWalk.ScanFlags(tree);
                }
            }
            ExportProfiler.RecordReconstruct(tReconstruct);
            ExportProfiler.RecordHygGetter(tSub);

            tSub = ExportProfiler.Start();
            // The current decompiler AST leaves identifier tokens unset (real null) on nodes it
            // emits for unresolved names, where the older AST defaulted them to empty strings.
            // Normalize nameless type nodes back to empty up front so the many passes that key
            // dictionaries on a type name (or render it) see the same shape as before; a null
            // MemberName additionally throws on read, so those nodes are repaired too.
            foreach (var st in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.SimpleType>(tree))
                if (st.Identifier is null) st.Identifier = "";
            foreach (var mt in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.MemberType>(tree))
            {
                string? memberName = null;
                try { memberName = mt.MemberName; } catch (NullReferenceException) { /* unset token */ }
                if (memberName is null) mt.MemberName = "";
            }
            if (Transforms.PassSwitch.IsEnabled("CompileHygiene.Apply")) Transforms.CompileHygiene.Apply(tree, in flags, LanguageVersion);
            ExportProfiler.RecordHygCore(tSub);

            tSub = ExportProfiler.Start();
            if (RelaxInlinedAccess)
            {
                var tokens = crossTypeTokens ?? (CachedStubBytes(image) is { } stubBytes ? CrossTypeTokens(stubBytes) : null);
                if (tokens is not null)
                {
                    // Sequenced before the snapshot below: any token collected after this
                    // point is newer than this tree's widening pass and makes it stale.
                    var treeSeq = Interlocked.Increment(ref _finishSeq);
                    if (declaringTypeFullName is not null)
                        _finishedTypeSeq[(image, declaringTypeFullName)] = treeSeq;
                    var effectiveTokens = new HashSet<uint>(tokens);
                    foreach (var key in _astCrossTypeTokens.Keys)
                        if (key.Image == image) effectiveTokens.Add(key.Token);
                    var scannedAccesses = Transforms.PassSwitch.IsEnabled("AccessRelaxer.Apply")
                        ? Transforms.AccessRelaxer.Apply(tree, effectiveTokens, in flags)
                        : Transforms.AccessRelaxer.ScanCrossTypeAccesses(tree);
                    if (declaringTypeFullName is not null)
                        foreach (var unmet in Transforms.AccessRelaxer.UnmetOverrideBaseTokens(tree, effectiveTokens))
                            _unmetOverrideBases.TryAdd((image, unmet, declaringTypeFullName), treeSeq);
                    var collectSeq = Interlocked.Increment(ref _finishSeq);
                    foreach (var (token, declName) in scannedAccesses)
                        _astCrossTypeTokens.TryAdd((image, token), (declName, collectSeq));
                }
                if (Transforms.PassSwitch.IsEnabled("SignatureAccessibility.Apply")) Transforms.SignatureAccessibility.Apply(tree);
            }
            ExportProfiler.RecordHygAccessRelax(tSub);

            // After AccessRelaxer (which can narrow accessors of a public property): an implicit interface
            // implementation must be public, and a non-public one costs CS0737 - a declaration-phase error that
            // stops Roslyn before it binds any body, hiding every body error behind it.
            tSub = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("InterfaceImplementationWidener.Apply")) Transforms.InterfaceImplementationWidener.Apply(tree, LanguageVersion);
            ExportProfiler.RecordHygAccessRelax(tSub);

            tSub = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("IndirectInterfaceCallRecovery.Apply")) Transforms.IndirectInterfaceCallRecovery.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.Apply")) Transforms.CallBindingRepair.Apply(tree);
            // CompileFixups mints new member/type references (casts, enum sugar, restored receivers); the
            // qualification passes below and the late AmbiguousTypeQualification call in Finish qualify them.
            var tFixPass = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.Apply")) Transforms.CompileFixups.Apply(tree, in flags,
                IsVisibleInReference, compilation, _model, _is64Bit, LanguageVersion);
            ExportProfiler.RecordFixCompileFixups(tFixPass);
            // A `value:` label can only come from a property setter the lifter resolved the call through (CS1739).
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.DropUnmatchedArgumentLabels")) Transforms.CompileFixups.DropUnmatchedArgumentLabels(tree);
            if (Transforms.PassSwitch.IsEnabled("SharedGenericRecovery.Apply")) Transforms.SharedGenericRecovery.Apply(tree, compilation);
            if (Transforms.PassSwitch.IsEnabled("LocalTypeNarrowing.Apply")) Transforms.LocalTypeNarrowing.Apply(tree, compilation);
            if (Transforms.PassSwitch.IsEnabled("NestedTypeQualification.Apply")) Transforms.NestedTypeQualification.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("KeywordNestedTypeQualification.Apply")) Transforms.KeywordNestedTypeQualification.Apply(tree);
            tFixPass = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("AmbiguousTypeQualification.Apply"))
                Transforms.AmbiguousTypeQualification.Apply(tree, compilation, _model, _coreReferenceTypeNames.Value, declaringTypeFullName, _allReferenceTypeNames.Value, _allReferenceNestedTypeNames.Value);
            ExportProfiler.RecordFixQualification(tFixPass);
            if (Transforms.PassSwitch.IsEnabled("StructLambdaThisCopier.Apply")) Transforms.StructLambdaThisCopier.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.CleanNullComparisonCasts")) Transforms.NullGuardCleaner.CleanNullComparisonCasts(tree);
            Transforms.NullGuardCleaner.RespellNotPatterns(tree, LanguageVersion);
            // CompileFixups can mint these shapes after the core-stage
            // NullGuardCleaner run; respell them on the hygiene tree too.
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.RespellNullConditionalAssignments")) Transforms.NullGuardCleaner.RespellNullConditionalAssignments(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.CastNullReceivers")) Transforms.NullGuardCleaner.CastNullReceivers(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.DeclineDuplicateSwitchCases")) Transforms.NullGuardCleaner.DeclineDuplicateSwitchCases(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.CollapseObjectCastChains")) Transforms.NullGuardCleaner.CollapseObjectCastChains(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.RepairArgumentSlotShapes")) Transforms.NullGuardCleaner.RepairArgumentSlotShapes(tree, beforeHoisting: true);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.RestoreDelegateReceivers")) Transforms.CallBindingRepair.RestoreDelegateReceivers(tree);
            ExportProfiler.RecordHygFixups(tSub);

            tSub = ExportProfiler.Start();
            if (Transforms.PassSwitch.IsEnabled("DefiniteAssignment.Apply")) Transforms.DefiniteAssignment.Apply(tree, in flags, LanguageVersion);
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.SinkRefAssignTargetLocals")) Transforms.CompileFixups.SinkRefAssignTargetLocals(tree);
            if (Transforms.PassSwitch.IsEnabled("StructPropertyStoreHoister.Apply")) Transforms.StructPropertyStoreHoister.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("LocalDeclarationCleaner.Apply")) Transforms.LocalDeclarationCleaner.Apply(tree);
            ExportProfiler.RecordHygDefAssign(tSub);

            tSub = ExportProfiler.Start();
            if (SanitizationContext is { } sanitizeCtx)
                Transforms.ExportIdentifierSanitizer.Apply(tree, sanitizeCtx, declaringTypeFullName ?? "");
            if (Transforms.PassSwitch.IsEnabled("IdentifierEscaper.Apply")) Transforms.IdentifierEscaper.Apply(tree);   // last: earlier passes match compiler-generated names
            if (Transforms.PassSwitch.IsEnabled("LocalNameCollisionRepair.Apply")) Transforms.LocalNameCollisionRepair.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("ReturnPathRepair.Apply")) Transforms.ReturnPathRepair.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("CompileHygiene.PruneUnusedNativeUsing")) Transforms.CompileHygiene.PruneUnusedNativeUsing(tree);
            ExportProfiler.RecordHygEscape(tSub);
        }
        ExportProfiler.RecordFinishHygiene(tHyg);

        var tPrint = ExportProfiler.Start();
        if (select is not null) tree = select(tree) ?? tree;
        // Last of all, on the node that is about to be printed: the coroutine and loop passes synthesize `default(T)`
        // initializers, and `select` re-roots the tree for the single-member view.
        if (Transforms.PassSwitch.IsEnabled("DefaultValueLiterals.Apply")) Transforms.DefaultValueLiterals.Apply(tree);
        if (CSharpLanguageVersions.Normalize(LanguageVersion) >= LanguageVersion.CSharp3
            && Transforms.PassSwitch.IsEnabled("AnonymousMethodToLambda.Apply"))
            Transforms.AnonymousMethodToLambda.Apply(tree);
        // Declaration-level, so it has to follow the coroutine passes that synthesize the display classes which read
        // these members through the concrete type.
        if (Transforms.PassSwitch.IsEnabled("ExplicitInterfaceFlattening.Apply")) Transforms.ExplicitInterfaceFlattening.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("NonAssignableStoreDropper.Apply")) Transforms.NonAssignableStoreDropper.Apply(tree);
        // Reads can precede the declaration the lift placed at the first store; hoisting is the last word on layout.
        if (Transforms.PassSwitch.IsEnabled("LocalHoistRepair.Apply")) Transforms.LocalHoistRepair.Apply(tree);
        // After the drops and hoisting above: catch any parameter or outer-local shadowing introduced by hoisted declarations.
        if (Transforms.PassSwitch.IsEnabled("LocalNameCollisionRepair.DropParameterShadowingDeclarations")) Transforms.LocalNameCollisionRepair.DropParameterShadowingDeclarations(tree);
        // Inlining a write-once temp is not valid where it read: a by-ref argument handed the literal back (`ref 0f`),
        // so the temp is materialized again on the tree that is about to be printed.
        if (Transforms.PassSwitch.IsEnabled("CompileFixups.MaterializeRefArguments")) Transforms.CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);
        if (Transforms.PassSwitch.IsEnabled("CompileFixups.DropHiddenStateMachineCalls")) Transforms.CompileFixups.DropHiddenStateMachineCalls(tree);
        if (annotate)
        {
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.RestoreBaseConstructorInitializers")) Transforms.CompileFixups.RestoreBaseConstructorInitializers(tree);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.MarkReturnedOutParameters")) Transforms.CallBindingRepair.MarkReturnedOutParameters(tree, LanguageVersion);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.MarkValueOnlyRefParameters")) Transforms.CallBindingRepair.MarkValueOnlyRefParameters(tree, LanguageVersion);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.RestoreDelegateReceivers")) Transforms.CallBindingRepair.RestoreDelegateReceivers(tree);
            if (Transforms.PassSwitch.IsEnabled("CallBindingRepair.DropRedundantRefWrappers")) Transforms.CallBindingRepair.DropRedundantRefWrappers(tree);
        }
        // Erased-argument recovery in the later passes can still mint `(T)null` /
        // numeric-to-reference casts after CompileFixups.Apply has run; the tree
        // about to be printed gets the final word.
        if (Transforms.PassSwitch.IsEnabled("CompileFixups.FixNumericReferenceCasts")) Transforms.CompileFixups.FixNumericReferenceCasts(tree, compilation);
        // Late passes also mint new type references (enum member accesses from
        // constant casts, restored receivers) after the hygiene qualification
        // pass has run; qualify those on the printed tree too (third and last
        // application: the first ran on the annotated tree before any rewrite).
        if (annotate)
        {
            if (Transforms.PassSwitch.IsEnabled("AmbiguousTypeQualification.Apply"))
                Transforms.AmbiguousTypeQualification.Apply(tree, compilation, _model, _coreReferenceTypeNames.Value, declaringTypeFullName, _allReferenceTypeNames.Value, _allReferenceNestedTypeNames.Value);
            if (Transforms.PassSwitch.IsEnabled("CompileFixups.ApplyLateCleanups"))
                Transforms.CompileFixups.ApplyLateCleanups(tree, compilation, _model,
                    !skipAstTransforms && templateProvider is TemplateProvider provider ? provider.IsHiddenIterator : null);
        }
        if (SanitizationContext is { } sanitizeCtxLate)
            Transforms.ExportIdentifierSanitizer.Apply(tree, sanitizeCtxLate, declaringTypeFullName ?? "");
        // Final word on shapes late hoisting/materialization can re-mint.
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.RespellNullConditionalAssignments")) Transforms.NullGuardCleaner.RespellNullConditionalAssignments(tree);
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.RespellVarNullOutLocals")) Transforms.NullGuardCleaner.RespellVarNullOutLocals(tree);
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.CastNullReceivers")) Transforms.NullGuardCleaner.CastNullReceivers(tree);
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.DeclineDuplicateSwitchCases")) Transforms.NullGuardCleaner.DeclineDuplicateSwitchCases(tree);
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.CollapseObjectCastChains")) Transforms.NullGuardCleaner.CollapseObjectCastChains(tree);
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.RepairArgumentSlotShapes")) Transforms.NullGuardCleaner.RepairArgumentSlotShapes(tree);
        // Late passes can mint declarations carrying raw compiler-generated type
        // names; illegal identifiers must never reach the printer.
        if (SanitizationContext is { } sanitizeCtxFinal)
            Transforms.ExportIdentifierSanitizer.Apply(tree, sanitizeCtxFinal, declaringTypeFullName ?? "");
        var writer = new StringWriter();
        tree.AcceptVisitor(new ICSharpCode.Decompiler.CSharp.OutputVisitor.InsertParenthesesVisitor { InsertParenthesesForReadability = true });
        tree.AcceptVisitor(new ICSharpCode.Decompiler.CSharp.OutputVisitor.CSharpOutputVisitor(
            new ICSharpCode.Decompiler.CSharp.OutputVisitor.TextWriterTokenWriter(writer), SharedFormattingOptions));
        var scrubbed = OutputScrubber.Scrub(writer.ToString(), _stubs.ImageName(image), ErrorLog);
        ExportProfiler.RecordFinishPrintScrub(tPrint);
        return scrubbed;
    }


    /// <summary>Single-use temp inlining over every body kind, not only methods: constructors,
    /// accessors, operators, destructors and local functions carry the same lifted temps.</summary>
    private static bool InlineSingleUseTemps(ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree)
    {
        var changed = false;
        Transforms.AstWalk.Visit<ICSharpCode.Decompiler.CSharp.Syntax.BlockStatement>(tree, body =>
        {
            if (body.Parent is ICSharpCode.Decompiler.CSharp.Syntax.MethodDeclaration
                or ICSharpCode.Decompiler.CSharp.Syntax.ConstructorDeclaration
                or ICSharpCode.Decompiler.CSharp.Syntax.Accessor
                or ICSharpCode.Decompiler.CSharp.Syntax.OperatorDeclaration
                or ICSharpCode.Decompiler.CSharp.Syntax.DestructorDeclaration
                or ICSharpCode.Decompiler.CSharp.Syntax.LocalFunctionDeclarationStatement)
                changed |= Coroutines.TempInliner.Run(body);
        });
        return changed;
    }

    private void ApplyCoreAndLoopTransforms(
        ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree,
        int image,
        in Transforms.TreeFlags flags,
        bool recordErrorLog = true,
        ICompilation? compilation = null)
    {
        var tCore = ExportProfiler.Start();
        if (Transforms.PassSwitch.IsEnabled("ElseIfFlattener.Apply")) Transforms.ElseIfFlattener.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("SelfAliasAndTailSink.Apply")) Transforms.SelfAliasAndTailSink.Apply(tree);
        var referencedStateMachines = CachedStubBytes(image) is { } stubForMachines ? CrossTypeNestedTypes(stubForMachines) : null;
        Coroutines.CoroutineTransform.Apply(tree, in flags, (type, reason) =>
        {
            if (recordErrorLog)
                ErrorLog.Add(_stubs.ImageName(image), "CoroutineNotReconstructed", type, null, reason, "State machine class kept as decompiled.");
        }, referencedStateMachines, LanguageVersion);
        Coroutines.AsyncTransform.Apply(tree, in flags, (type, reason) =>
        {
            if (recordErrorLog)
                ErrorLog.Add(_stubs.ImageName(image), "AsyncNotReconstructed", type, null, reason, "State machine kept as decompiled.");
        }, referencedStateMachines, allowAsyncSyntax: CSharpLanguageVersions.Normalize(LanguageVersion) >= LanguageVersion.CSharp5);
        if (Transforms.PassSwitch.IsEnabled("LiteralComparisonFolder.Apply")) Transforms.LiteralComparisonFolder.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("EmptyIfRemover.Apply")) Transforms.EmptyIfRemover.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.Apply")) Transforms.NullGuardCleaner.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("IdenticalBranchFolder.Apply")) Transforms.IdenticalBranchFolder.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("RedundantCastRemover.Apply")) Transforms.RedundantCastRemover.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("ArrayIndexAndBoundsCleaner.Apply")) Transforms.ArrayIndexAndBoundsCleaner.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("DistanceRecognizer.Apply")) Transforms.DistanceRecognizer.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("ComparisonNormalizer.Apply")) Transforms.ComparisonNormalizer.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("BankersRoundRecognizer.Apply")) Transforms.BankersRoundRecognizer.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("StringEqualitySugar.Apply")) Transforms.StringEqualitySugar.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("BoolNormalizer.Apply")) Transforms.BoolNormalizer.Apply(tree);
        // First application folds single inline patterns; the second runs after VectorComponentCollapse
        // has merged vector component reads into the inline pattern the recognizer matches.
        if (Transforms.PassSwitch.IsEnabled("StringConcatFolder.Apply")) Transforms.StringConcatFolder.Apply(tree);
        // Paired applications (also in the loop-stage re-run below): fold inline patterns, let
        // VectorComponentCollapse merge component reads into new inline patterns, then fold again.
        if (Transforms.PassSwitch.IsEnabled("UnityInlineRecognizer.Apply")) Transforms.UnityInlineRecognizer.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("VectorComponentCollapse.Apply")) Transforms.VectorComponentCollapse.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("UnityInlineRecognizer.Apply")) Transforms.UnityInlineRecognizer.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("VectorOperatorRecognizer.Apply")) Transforms.VectorOperatorRecognizer.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("CompoundFieldFold.Apply")) Transforms.CompoundFieldFold.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("PreIncrementSnapshotNormalizer.Apply")) Transforms.PreIncrementSnapshotNormalizer.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("NamedConstants.Apply")) Transforms.NamedConstants.Apply(tree, in flags, compilation);
        ExportProfiler.RecordFinishCoreTransform(tCore);

        var tLoop = ExportProfiler.Start();
        var changedAfterInline = false;
        changedAfterInline |= InlineSingleUseTemps(tree);
        changedAfterInline |= Transforms.WhileConditionRestorer.Apply(tree);
        if (changedAfterInline)
        {
            // TempInliner/WhileConditionRestorer exposed new patterns: re-run the core folders on the changed tree
            // (VectorComponentCollapse again before UnityInlineRecognizer, as in the core stage above).
            if (Transforms.PassSwitch.IsEnabled("DistanceRecognizer.Apply")) Transforms.DistanceRecognizer.Apply(tree, in flags);
            if (Transforms.PassSwitch.IsEnabled("WhileConditionRestorer.Apply")) Transforms.WhileConditionRestorer.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.Apply")) Transforms.NullGuardCleaner.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("UnityInlineRecognizer.Apply")) Transforms.UnityInlineRecognizer.Apply(tree, in flags);
            if (Transforms.PassSwitch.IsEnabled("VectorComponentCollapse.Apply")) Transforms.VectorComponentCollapse.Apply(tree, in flags);
            if (Transforms.PassSwitch.IsEnabled("UnityInlineRecognizer.Apply")) Transforms.UnityInlineRecognizer.Apply(tree, in flags);
            if (Transforms.PassSwitch.IsEnabled("VectorOperatorRecognizer.Apply")) Transforms.VectorOperatorRecognizer.Apply(tree, in flags);
            if (Transforms.PassSwitch.IsEnabled("StringConcatFolder.Apply")) Transforms.StringConcatFolder.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("BoolNormalizer.Apply")) Transforms.BoolNormalizer.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("ComparisonNormalizer.Apply")) Transforms.ComparisonNormalizer.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("ArrayIndexAndBoundsCleaner.Apply")) Transforms.ArrayIndexAndBoundsCleaner.Apply(tree);
        }
        else
        {
            if (Transforms.PassSwitch.IsEnabled("StringConcatFolder.Apply")) Transforms.StringConcatFolder.Apply(tree);
            if (Transforms.PassSwitch.IsEnabled("NullGuardCleaner.Apply")) Transforms.NullGuardCleaner.Apply(tree);
        }
        // Re-run after the core stage: loop transforms expose else-if chains, self-alias and snapshot shapes.
        if (Transforms.PassSwitch.IsEnabled("LoopShapeRestorer.Apply")) Transforms.LoopShapeRestorer.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("ForeachRestorer.Apply")) Transforms.ForeachRestorer.Apply(tree, in flags);
        if (Transforms.PassSwitch.IsEnabled("LoopShapeRestorer.NameLoopCounters")) Transforms.LoopShapeRestorer.NameLoopCounters(tree);
        if (Transforms.PassSwitch.IsEnabled("ElseIfFlattener.Apply")) Transforms.ElseIfFlattener.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("SelfAliasAndTailSink.Apply")) Transforms.SelfAliasAndTailSink.Apply(tree);
        if (Transforms.PassSwitch.IsEnabled("PreIncrementSnapshotNormalizer.Apply")) Transforms.PreIncrementSnapshotNormalizer.Apply(tree);
        ExportProfiler.RecordFinishLoopTransform(tLoop);
    }

    public IMethodBodyProvider? BodyProvider { get; set; }

    public DecompilerService(StubAssemblyBuilder stubs, MetadataModel model, BclReferenceProvider bcl, bool substituteBcl, IDiagnosticSink sink, bool is64Bit = true)
    {
        _stubs = stubs; _model = model; _bcl = bcl; SubstituteBcl = substituteBcl; _sink = sink; _is64Bit = is64Bit;
        _sharedResolver = new Resolver(this);
        _coreReferenceTypeNames = new Lazy<IReadOnlySet<string>>(() => ReadCoreReferenceTypeNames());
        _allReferenceTypeNames = new Lazy<IReadOnlySet<string>>(() => ReadCoreReferenceTypeNames(publicOnly: false));
        _allReferenceNestedTypeNames = new Lazy<IReadOnlySet<string>>(ReadCoreReferenceNestedTypeNames);
    }

    private readonly Resolver _sharedResolver;

    public static DecompilerSettings CreateSettings() => CreateSettings(CSharpLanguageVersions.Default);

    public static DecompilerSettings CreateSettings(LanguageVersion languageVersion) => new(CSharpLanguageVersions.Normalize(languageVersion))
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
        // ILSpy 11.3 collapses lifted properties into auto-properties and hides <Prop>k__BackingField
        // even when constructors/callers still reference _Prop_k__BackingField, and emits bare `default`
        // literals that fail target-typing (CS8716) / overload resolution (CS0121).
        AutomaticProperties = false,
        GetterOnlyAutomaticProperties = false,
        DefaultLiterals = false,
        FieldKeyword = false,
        FileScopedNamespaces = false,
    };

    public static DecompilerSettings CreateBclSettings() => CreateBclSettings(CSharpLanguageVersions.Default);

    public static DecompilerSettings CreateBclSettings(LanguageVersion languageVersion)
    {
        var s = CreateSettings(languageVersion);
        s.AggressiveInlining = false;
        return s;
    }

    // ------------------------------------------------------------------ public API

    public void ClearCache()
    {
        _typeSystems.Clear();
        _stubBytes.Clear();
        _astCrossTypeTokens.Clear();
        _unmetOverrideBases.Clear();
        _finishedTypeSeq.Clear();
        _inlinedTemplateCache.Clear();
        _inlinedTemplateGates.Clear();
        _inlinedTemplateOrder.Clear();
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

    // Inlined-call templates are keyed by image and only ever consumed by that image's own
    // decompilation, so entries can be dropped when the image finishes without changing output:
    // a miss recomputes the same templates. Mid-image, cold entries are trimmed above a cap so
    // very large assemblies stay bounded; gate locks are never removed mid-image.
    // Without this the cache retains AST statement lists for every callee type in the export and
    // peaks at many GB on large assemblies.
    private void ClearInlinedTemplateCacheForImage(int imageIndex)
    {
        foreach (var key in _inlinedTemplateCache.Keys)
            if (key.ImageIndex == imageIndex)
                _inlinedTemplateCache.TryRemove(key, out _);
        foreach (var key in _inlinedTemplateGates.Keys)
            if (key.ImageIndex == imageIndex)
                _inlinedTemplateGates.TryRemove(key, out _);
    }

    // Mid-image trimming evicts cold entries oldest-first (by insertion, skipping entries used
    // more than twice) and never touches the gate locks: removing a lock while another thread
    // holds it would allow duplicate concurrent extraction of the same type. Evicted entries
    // recompute on next use; hot templates stay cached so extraction does not cascade.
    private void TrimInlinedTemplateCache(int imageIndex)
    {
        if (_inlinedTemplateCache.Count <= 4096) return;
        var removed = 0;
        var examined = 0;
        while (removed < 1024 && examined < 16384 && _inlinedTemplateOrder.TryDequeue(out var oldKey))
        {
            examined++;
            if (!_inlinedTemplateCache.TryGetValue(oldKey, out var entry)) continue;
            if (entry.Uses > 2)
            {
                _inlinedTemplateOrder.Enqueue(oldKey);
                continue;
            }
            if (_inlinedTemplateCache.TryRemove(oldKey, out _)) removed++;
        }
    }

    public string DecompileType(TypeModel type, CancellationToken ct = default)
    {
        ct.ThrowIfCancellationRequested();
        var image = ImageOf(type);
        if (image < 0) return $"// Type '{type.FullName}' has no image.";
        if (IsSubstitutedBcl(image) && TryPristine(image) is { } pristine)
        {
            ct.ThrowIfCancellationRequested();
            return Guard(() => Header(image, true) + Finish(DecompileTopLevelType(NewDecompiler(image, pristine, isPristine: true, ct), pristine, TopLevelOf(type)), image, annotate: false), type.FullName);
        }

        LiftType(type, ct);
        ct.ThrowIfCancellationRequested();
        var file = GetStubFile(image);
        ct.ThrowIfCancellationRequested();
        var provider = new TemplateProvider(this, image, GetOrCreateTypeSystem(image, file, isPristine: false), ct);
        var dc = NewDecompiler(image, file, isPristine: false, ct);
        return Guard(() => Header(image, false) + Finish(DecompileTopLevelType(dc, file, TopLevelOf(type)), image, annotate: true, templateProvider: provider, declaringTypeFullName: type.FullName, compilation: dc.TypeSystem), type.FullName,
            ex => DeclarationShell(image, file, TopLevelOf(type), dc.TypeSystem, ex));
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
        return Guard(() => Header(image, false) + Finish(DecompileTopLevelType(dc, file, TopLevelOf(type)), image,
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
            _typeSystems.TryRemove((imageIndex, false, CSharpLanguageVersions.Normalize(LanguageVersion)), out _);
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
        var noAstTransforms = EnvSwitches.IsOn(EnvSwitches.NoAstTransforms);
        _ = Mapper();
        if (includeIl && pristine is null) _ = TypeMapFor(file);
        var isPristine = pristine is not null;
        var activeLang = LanguageVersion;
        var settings = isPristine ? CreateBclSettings(activeLang) : CreateSettings(activeLang);
        var typeSystem = new DecompilerTypeSystem(file, _sharedResolver, settings);
        var templateProvider = isPristine ? null : new TemplateProvider(this, imageIndex, typeSystem, ct);
        var options = new ParallelOptions { MaxDegreeOfParallelism = maxDegreeOfParallelism ?? ExportDegree(), CancellationToken = ct };
        if (templateProvider is not null
            && TryDecompilePreparedBatch(imageIndex, types.ToList(), file, includeIl, crossTypeTokens, noAstTransforms,
                typeSystem, settings, templateProvider, sink, ct, options))
        {
            RetryStaleAccessDecls(imageIndex, types, crossTypeTokens, (t, union) =>
                DecompileSingleType(CreateDecompiler(typeSystem, settings, isPristine), file, imageIndex, t, isPristine, includeIl, union, noAstTransforms, templateProvider), sink);
            return;
        }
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
            () => CreateDecompiler(typeSystem, isPristine ? CreateBclSettings(activeLang) : CreateSettings(activeLang), isPristine),
            (i, _, decompiler) =>
            {
                ct.ThrowIfCancellationRequested();
                var t = types[i];
                var (cs, il) = DecompileSingleType(decompiler, file, imageIndex, t, isPristine, includeIl, crossTypeTokens, noAstTransforms, templateProvider);
                sink(i, t, cs, il);
                return decompiler;
            },
            _ => { });

        RetryStaleAccessDecls(imageIndex, types, crossTypeTokens, (t, union) =>
            DecompileSingleType(CreateDecompiler(typeSystem, settings, isPristine), file, imageIndex, t, isPristine, includeIl, union, noAstTransforms, templateProvider), sink);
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
        using var _envScope = EnvSwitches.BeginScope();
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
                var syntax = DecompileTopLevelType(decompiler, file, t);
                ExportProfiler.RecordIlspyNative(tNat);
                return Finish(syntax, imageIndex, annotate: true, crossTypeTokens: crossTypeTokens, noAstTransforms: noAstTransforms, templateProvider: templateProvider, declaringTypeFullName: t.FullName, compilation: decompiler.TypeSystem);
            }, t.FullName, ex => DeclarationShell(imageIndex, file, t, decompiler.TypeSystem, ex, decompiler));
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
        using var _envScope = EnvSwitches.BeginScope();

        var noAstTransforms = EnvSwitches.IsOn(EnvSwitches.NoAstTransforms);
        var fingerprint = Annotations?.Fingerprint;
        var bclDir = _bcl.SearchDirectories.Count > 0 ? _bcl.SearchDirectories[0] : "";
        var showTokens = Annotations is not null;
        var activeLang = LanguageVersion;
        var sanitizeActive = SanitizationContext is not null;
        var useCache = !DecompileCache.IsDisabled && !noAstTransforms && !sanitizeActive && !string.IsNullOrEmpty(fingerprint);

        var options = new ParallelOptions
        {
            MaxDegreeOfParallelism = maxDegreeOfParallelism ?? ExportDegree(),
            CancellationToken = ct,
        };

        // Phase 1: check per-assembly .dcache in parallel (supporting full hits, subset hits, and partial hits).
        var cacheKeys = new string?[requests.Count];
        var hitFlags = new bool[requests.Count];
        var partialMaps = new (Dictionary<int, CachedDecompiledType> Types, List<CachedErrorEntry> Errors)?[requests.Count];
        var missingTypesByReq = new List<TypeModel>?[requests.Count];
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
                ? DecompileCache.ComputeKey(fingerprint!, req.ImageName, effectiveIl, SubstituteBcl, showTokens, bclDir, RelaxInlinedAccess, activeLang, sanitizeActive)
                : null;
            cacheKeys[reqIdx] = key;
            if (key is null || !DecompileCache.TryReadMap(key, out var cachedMap, out var cachedErrors) || cachedMap.Count == 0)
                return;

            var hits = new List<(TypeModel Type, CachedDecompiledType Entry)>(req.TopLevelTypes.Count);
            var misses = new List<TypeModel>();
            var hitIndices = new HashSet<int>(req.TopLevelTypes.Count);
            foreach (var tm in req.TopLevelTypes)
            {
                if (cachedMap.TryGetValue(tm.Index, out var entry))
                {
                    hits.Add((tm, entry));
                    hitIndices.Add(tm.Index);
                }
                else
                {
                    misses.Add(tm);
                }
            }
            if (hits.Count == 0)
                return;

            // Emit all cached types right away (preserving error-log parity for matched types).
            var isFullHit = misses.Count == 0;
            foreach (var te in cachedErrors)
            {
                if (isFullHit || te.TypeIndex < 0 || hitIndices.Contains(te.TypeIndex))
                {
                    var e = te.Entry;
                    ErrorLog.Add(req.ImageName, e.Kind, e.Member, e.Rva, e.Message, e.Action);
                }
            }
            foreach (var (tm, entry) in hits)
            {
                ct.ThrowIfCancellationRequested();
                onTypeDecompiled(reqIdx, tm, entry.CSharpText, entry.IlText);
            }

            if (isFullHit)
            {
                hitFlags[reqIdx] = true;
            }
            else
            {
                partialMaps[reqIdx] = (cachedMap, cachedErrors);
                missingTypesByReq[reqIdx] = misses;
            }
        });

        var largeMisses = new List<(int ReqIdx, int TotalMethods)>();
        var smallMisses = new List<int>();
        for (var i = 0; i < requests.Count; i++)
        {
            if (hitFlags[i] || requests[i].TopLevelTypes.Count == 0) continue;
            var types = missingTypesByReq[i] ?? requests[i].TopLevelTypes;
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
                var settings = isPristine ? CreateBclSettings(activeLang) : CreateSettings(activeLang);
                var typeSystem = new DecompilerTypeSystem(file, _sharedResolver, settings);
                var templateProvider = isPristine ? null : new TemplateProvider(this, req.ImageIndex, typeSystem, ct);

                var types = missingTypesByReq[reqIdx] ?? req.TopLevelTypes;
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
                var partial = partialMaps[reqIdx];

                void SinkSlot(int slot, TypeModel t, string cs, string il)
                {
                    onTypeDecompiled(reqIdx, t, cs, il);
                    if (cacheBuf is not null)
                        cacheBuf[slot] = new CachedDecompiledType(t.Index, Workspace.WorkspaceSerializer.Sanitize(t.Name), cs, il);
                }
                if (templateProvider is null
                    || !TryDecompilePreparedBatch(req.ImageIndex, types.ToList(), file, effectiveIl, crossTypeTokens,
                        noAstTransforms, typeSystem, settings, templateProvider, SinkSlot, ct, options))
                {
                    Parallel.ForEach(
                        Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering),
                        options,
                        () => CreateDecompiler(typeSystem, isPristine ? CreateBclSettings(activeLang) : CreateSettings(activeLang), isPristine),
                        (slot, _, decompiler) =>
                        {
                            ct.ThrowIfCancellationRequested();
                            var t = types[slot];
                            var (cs, il) = DecompileSingleType(decompiler, file, req.ImageIndex, t, isPristine, effectiveIl, crossTypeTokens, noAstTransforms, templateProvider);
                            SinkSlot(slot, t, cs, il);
                            return decompiler;
                        },
                        _ => { });
                }

                RetryStaleAccessDecls(req.ImageIndex, types, crossTypeTokens, (t, union) =>
                    DecompileSingleType(CreateDecompiler(typeSystem, settings, isPristine), file, req.ImageIndex, t, isPristine, effectiveIl, union, noAstTransforms, templateProvider),
                    (slot, t, cs, il) =>
                    {
                        onTypeDecompiled(reqIdx, t, cs, il);
                        if (cacheBuf is not null)
                            cacheBuf[slot] = new CachedDecompiledType(t.Index, Workspace.WorkspaceSerializer.Sanitize(t.Name), cs, il);
                    });

                ClearInlinedTemplateCacheForImage(req.ImageIndex);
                if (cacheBuf is not null)
                {
                    var errorSnapshot = ErrorLog.EntriesFor(req.ImageName)
                        .Select(static e => new CachedErrorEntry(-1, e)).ToList();
                    cacheWriteTasks.Add(Task.Run(() =>
                    {
                        cacheWriteGate.Wait();
                        try
                        {
                            DecompileCache.WriteMerged(key!, partial?.Types, cacheBuf, partial?.Errors, errorSnapshot);
                        }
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
                    var settings = isPristine ? CreateBclSettings(activeLang) : CreateSettings(activeLang);
                    var typeSystem = new DecompilerTypeSystem(file, _sharedResolver, settings);
                    var templateProvider = isPristine ? null : new TemplateProvider(this, req.ImageIndex, typeSystem, ct);
                    var decompiler = CreateDecompiler(typeSystem, settings, isPristine);

                    var types = missingTypesByReq[reqIdx] ?? req.TopLevelTypes;
                    var key = cacheKeys[reqIdx];
                    var cacheBuf = key is not null ? new CachedDecompiledType[types.Count] : null;
                    var partial = partialMaps[reqIdx];

                    for (var slot = 0; slot < types.Count; slot++)
                    {
                        ct.ThrowIfCancellationRequested();
                        var t = types[slot];
                        var (cs, il) = DecompileSingleType(decompiler, file, req.ImageIndex, t, isPristine, effectiveIl, crossTypeTokens, noAstTransforms, templateProvider);
                        onTypeDecompiled(reqIdx, t, cs, il);
                        if (cacheBuf is not null)
                            cacheBuf[slot] = new CachedDecompiledType(t.Index, Workspace.WorkspaceSerializer.Sanitize(t.Name), cs, il);
                    }

                    RetryStaleAccessDecls(req.ImageIndex, types, crossTypeTokens, (t, union) =>
                        DecompileSingleType(decompiler, file, req.ImageIndex, t, isPristine, effectiveIl, union, noAstTransforms, templateProvider),
                        (slot, t, cs, il) =>
                        {
                            onTypeDecompiled(reqIdx, t, cs, il);
                            if (cacheBuf is not null)
                                cacheBuf[slot] = new CachedDecompiledType(t.Index, Workspace.WorkspaceSerializer.Sanitize(t.Name), cs, il);
                        });

                    if (cacheBuf is not null)
                    {
                        var errorSnapshot = ErrorLog.EntriesFor(req.ImageName)
                            .Select(static e => new CachedErrorEntry(-1, e)).ToList();
                        cacheWriteTasks.Add(Task.Run(() =>
                        {
                            cacheWriteGate.Wait();
                            try
                            {
                                DecompileCache.WriteMerged(key!, partial?.Types, cacheBuf, partial?.Errors, errorSnapshot);
                            }
                            finally { cacheWriteGate.Release(); }
                        }, CancellationToken.None));
                    }
                    ClearInlinedTemplateCacheForImage(req.ImageIndex);
                });
            }
        }
        finally
        {
            if (!cacheWriteTasks.IsEmpty)
                Task.WhenAll(cacheWriteTasks).GetAwaiter().GetResult();
        }
    }

    // ------------------------------------------------------------------ prepared-tree batch

    /// <summary>
    /// Whether a batch may hold every type's prepared syntax tree in memory so templates are
    /// extracted from clones of those trees instead of re-decompiling each callee type on first
    /// reference. Bounded by type/method counts (a whole main assembly stays on the lazy path);
    /// <c>IL2CPPSTUDIO_NO_PREPARED_TREES=1</c> forces the lazy path for A/B measurement.
    /// </summary>
    private static bool UsePreparedTrees(IReadOnlyList<TypeModel> types, bool noAstTransforms)
    {
        if (noAstTransforms || types.Count < 2 || types.Count > 512) return false;
        if (EnvSwitches.IsOn(EnvSwitches.NoPreparedTrees)) return false;
        if (EnvSwitches.GetValue(EnvSwitches.TemplateMode) is not null) return false;
        var methods = 0;
        foreach (var t in types)
        {
            methods += CountMethods(t);
            if (methods > 60_000) return false;
        }
        return true;
    }

    /// <summary>
    /// Extracts inlined-call templates for a top-level type and its nested types from a clone of
    /// its prepared tree (core/loop transforms already applied in <see cref="PrepareTree"/>),
    /// populating the per-image template cache. This replaces the lazy path's fresh decompile +
    /// core/loop transform of the same type; the clone is pruned, extracted (pre), locally
    /// reconstructed and extracted again (post), exactly as the lazy extraction does after its
    /// own transform stage. Cache entries are keyed by (image, type) and cleared when the image
    /// finishes, so a later batch with more lifted bodies re-extracts.
    /// </summary>
    private void PrewarmTemplatesFromPrepared(
        int imageIndex, TypeModel top, ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree prepared,
        IReadOnlySet<string>? referencedTypeNames = null)
    {
        var targets = new List<TypeModel>();
        void Collect(TypeModel t)
        {
            if (!t.Name.Contains('<') && t.GenericParameters.Count == 0
                && (referencedTypeNames is null || referencedTypeNames.Contains(t.FullName))
                && !_inlinedTemplateCache.ContainsKey((imageIndex, t.FullName)))
                targets.Add(t);
            foreach (var n in t.NestedTypes) Collect(n);
        }
        Collect(top);
        if (targets.Count == 0) return;
        try
        {
            var clone = (ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree)prepared.Clone();
            var flags = Transforms.AstWalk.ScanFlags(clone);
            var pre = new Dictionary<string, IReadOnlyList<Transforms.CalleeTemplate>>(StringComparer.Ordinal);
            if (flags.HasBodies)
            {
                if (Transforms.PassSwitch.IsEnabled("LocalDeclarationCleaner.PruneUnreachable"))
                    Transforms.LocalDeclarationCleaner.PruneUnreachable(clone);
                var tExt = ExportProfiler.Start();
                // Collect declarations once: per-target extraction from the
                // tree rescans every declaration for each target.
                var cloneDecls = Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.TypeDeclaration>(clone);
                foreach (var t in targets)
                    pre[t.FullName] = Transforms.TemplateExtractor.ExtractFromTypes(cloneDecls, t.FullName);
                ExportProfiler.RecordTemplateExtract(tExt);
                if (pre.Values.All(static list => list.Count == 0))
                    ExportProfiler.CountTemplatePrewarmEmpty();
                if (Transforms.PassSwitch.IsEnabled("InlinedCallReconstructor.Apply"))
                {
                    var tLocal = ExportProfiler.Start();
                    Transforms.InlinedCallReconstructor.Apply(clone, provider: null, declaringTypeFullName: top.FullName);
                    ExportProfiler.RecordTemplateLocalReconstruct(tLocal);
                }
            }
            var tPost = ExportProfiler.Start();
            var postDecls = Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.TypeDeclaration>(clone);
            foreach (var t in targets)
            {
                var post = Transforms.TemplateExtractor.ExtractFromTypes(postDecls, t.FullName);
                var extracted = pre.TryGetValue(t.FullName, out var preList) && preList.Count > 0
                    ? Transforms.TemplateExtractor.MergeTemplates(post, preList)
                    : post;
                var key = (imageIndex, t.FullName);
                _inlinedTemplateCache[key] = new TemplateCacheEntry(extracted);
                _inlinedTemplateOrder.Enqueue(key);
                ExportProfiler.CountTemplateExtraction(extracted.Count);
            }
            ExportProfiler.RecordTemplateExtract(tPost);
        }
        catch (OperationCanceledException) { throw; }
        catch
        {
            // A failed prewarm only loses the cache entry; the lazy provider re-extracts on demand.
        }
    }

    /// <summary>
    /// Two-phase batch decompilation over prepared trees: (1) decompile + prepare every type in
    /// parallel, (2) prewarm the template cache from clones of the prepared trees in parallel,
    /// (3) finish every tree in parallel with template fetches served from the cache. Scheduling
    /// is heaviest-first in each phase and results are sunk by input index, so file contents do
    /// not depend on worker order. Returns false when the batch is not eligible (see
    /// <see cref="UsePreparedTrees"/>), leaving the caller on the lazy path.
    /// </summary>
    private bool TryDecompilePreparedBatch(
        int imageIndex, IReadOnlyList<TypeModel> types, MetadataFile file, bool includeIl,
        HashSet<uint>? crossTypeTokens, bool noAstTransforms, DecompilerTypeSystem typeSystem,
        DecompilerSettings settings, TemplateProvider templateProvider,
        Action<int, TypeModel, string, string> sink, CancellationToken ct, ParallelOptions options)
    {
        if (!UsePreparedTrees(types, noAstTransforms)) return false;
        var ordered = new int[types.Count];
        var weights = new int[types.Count];
        for (var idx = 0; idx < types.Count; idx++)
        {
            ordered[idx] = idx;
            weights[idx] = CountMethods(types[idx]);
        }
        Array.Sort(weights, ordered);
        Array.Reverse(ordered);

        var prepared = new (ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree? Tree, Transforms.TreeFlags Flags, bool Skip, string? ErrorCs)[types.Count];
        Parallel.ForEach(Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering), options,
            () => CreateDecompiler(typeSystem, settings, isPristine: false),
            (i, _, decompiler) =>
            {
                ct.ThrowIfCancellationRequested();
                var t = types[i];
                try
                {
                    var tNat = ExportProfiler.Start();
                    var syntax = DecompileTopLevelType(decompiler, file, t);
                    ExportProfiler.RecordIlspyNative(tNat);
                    var (flags, skip) = PrepareTree(syntax, imageIndex, annotate: true, noAstTransforms, t.FullName, decompiler.TypeSystem);
                    prepared[i] = (syntax, flags, skip, null);
                }
                catch (OperationCanceledException) { throw; }
                catch (Exception ex)
                {
                    prepared[i] = (null, default, false,
                        Guard(() => throw ex, t.FullName,
                            cause => DeclarationShell(imageIndex, file, t, decompiler.TypeSystem, cause, decompiler)));
                }
                return decompiler;
            },
            _ => { });

        // Only types some caller actually references need templates; extracting every type in
        // the image wastes the local-reconstruction stage on unreferenced callees. The scan
        // mirrors InlinedCallReconstructor.Apply's referenced-type collection.
        var referenced = new ConcurrentDictionary<string, byte>(StringComparer.Ordinal);
        Parallel.ForEach(Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering), options, i =>
        {
            ct.ThrowIfCancellationRequested();
            if (prepared[i].Tree is not { } tree) return;
            referenced.TryAdd(types[i].FullName, 0);
            Transforms.AstWalk.Visit<ICSharpCode.Decompiler.CSharp.Syntax.MemberReferenceExpression>(tree, mr =>
            {
                if (mr.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type is { } rt)
                    referenced.TryAdd(rt.FullName, 0);
                var targetType = mr.Target.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type
                    ?? (mr.Target is ICSharpCode.Decompiler.CSharp.Syntax.ParenthesizedExpression pe
                        ? pe.Expression.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type : null);
                if (targetType is not null)
                    referenced.TryAdd(targetType.FullName, 0);
            });
            Transforms.AstWalk.Visit<ICSharpCode.Decompiler.CSharp.Syntax.VariableDeclarationStatement>(tree, vd =>
            {
                var t = vd.Type?.Annotation<ICSharpCode.Decompiler.Semantics.TypeResolveResult>()?.Type
                    ?? Transforms.AstWalk.FirstOrNull(vd.Variables)?.Initializer?.Annotation<ICSharpCode.Decompiler.Semantics.ResolveResult>()?.Type;
                if (t is not null)
                    referenced.TryAdd(t.FullName, 0);
            });
        });
        var referencedSet = new HashSet<string>(referenced.Keys, StringComparer.Ordinal);

        Parallel.ForEach(Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering), options, i =>
        {
            ct.ThrowIfCancellationRequested();
            if (prepared[i].Tree is { } tree)
                PrewarmTemplatesFromPrepared(imageIndex, types[i], tree, referencedSet);
        });

        Parallel.ForEach(Partitioner.Create(ordered, EnumerablePartitionerOptions.NoBuffering), options, i =>
        {
            ct.ThrowIfCancellationRequested();
            var t = types[i];
            var (tree, flags, skip, errorCs) = prepared[i];
            var cs = errorCs ?? Guard(() => FinishPrepared(tree!, imageIndex, annotate: true, in flags, skip,
                select: null, crossTypeTokens, templateProvider, t.FullName, typeSystem), t.FullName,
                cause => DeclarationShell(imageIndex, file, t, typeSystem, cause));
            var il = includeIl ? Guard(() =>
            {
                var tIl = ExportProfiler.Start();
                var h = FindType(file, t);
                if (h.IsNil) { ExportProfiler.RecordIlDisasm(tIl); return ""; }
                var (dis, w) = NewDisassembler(file);
                dis.DisassembleType(file, h);
                ExportProfiler.RecordIlDisasm(tIl);
                return w.ToString();
            }, t.FullName) : "";
            sink(i, t, cs, il);
        });
        return true;
    }

    /// <summary>Export parallelism; <c>IL2CPPSTUDIO_EXPORT_DEGREE</c> overrides for measurement on CPU-capped hosts.</summary>
    internal static int ExportDegree() =>
        EnvSwitches.GetInt(EnvSwitches.ExportDegree, Environment.ProcessorCount, requirePositive: true);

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
        private readonly ConcurrentDictionary<ITypeDefinition, bool> _hiddenIterators = new();

        // The input metadata still declares every reconstructed machine. Check
        // the owner's prepared tree, independently of parallel export order.
        // The cross-type scan already guarantees retention for most references.
        public bool IsHiddenIterator(ITypeDefinition machine) =>
            _hiddenIterators.GetOrAdd(machine, CheckIteratorDeclaration);

        private bool CheckIteratorDeclaration(ITypeDefinition machine)
        {
            if (machine.ParentModule != sharedTypeSystem.MainModule
                || machine.DeclaringTypeDefinition is not { } outer
                || owner.CachedStubBytes(imageIndex) is not { } bytes
                || owner.CrossTypeNestedTypes(bytes).Contains($"{outer.Name}/{machine.Name}"))
                return false;

            while (outer.DeclaringTypeDefinition is { } enclosing) outer = enclosing;
            try
            {
                var dc = CreateDecompiler(sharedTypeSystem, CreateSettings(owner.LanguageVersion), isPristine: false, ct);
                var tree = dc.Decompile(new[] { outer.MetadataToken });
                var declaration = Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.TypeDeclaration>(tree)
                    .FirstOrDefault(t => Equals(t.GetSymbol(), machine));
                if (declaration is null) return false;
                owner.PrepareTree(tree, imageIndex, true, false, outer.FullName, sharedTypeSystem, recordErrorLog: false);
                return !Transforms.AstWalk.IsAttachedTo(declaration, tree);
            }
            catch (OperationCanceledException) { throw; }
            catch (Exception)
            {
                // Failure to prepare a different type is not evidence of removal.
                return false;
            }
        }

        public IReadOnlyList<Transforms.CalleeTemplate> GetTemplatesForType(string typeFullName)
        {
            var key = (imageIndex, typeFullName);
            if (owner._inlinedTemplateCache.TryGetValue(key, out var cached))
            {
                Interlocked.Increment(ref cached.Uses);
                ExportProfiler.CountTemplateHit();
                return cached.Templates;
            }

            var inProg = t_inProgressTemplateTypes ??= new HashSet<string>(StringComparer.Ordinal);
            if (!inProg.Add(typeFullName))
                return [];

            try
            {
                var tm = owner.FindImageType(imageIndex, typeFullName);
                if (tm is null || tm.Name.Contains('<') || tm.GenericParameters.Count > 0)
                {
                    owner._inlinedTemplateCache[key] = new TemplateCacheEntry([]);
                    owner._inlinedTemplateOrder.Enqueue(key);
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

                var tGate = ExportProfiler.Start();
                lock (owner._inlinedTemplateGates.GetOrAdd(key, static _ => new Lock()))
                {
                    ExportProfiler.RecordTemplateGateWait(tGate);
                    if (owner._inlinedTemplateCache.TryGetValue(key, out cached))
                    {
                        Interlocked.Increment(ref cached.Uses);
                        return cached.Templates;
                    }

                    var ts = sharedTypeSystem;
                    if (liftedNow > 0)
                    {
                        var freshFile = owner.GetStubFile(imageIndex);
                        ts = owner.GetOrCreateTypeSystem(imageIndex, freshFile, isPristine: false);
                    }

                    try
                    {
                        var decompiler = CreateDecompiler(ts, CreateSettings(owner.LanguageVersion), isPristine: false, ct);
                        var tDec = ExportProfiler.Start();
                        var syntax = DecompileTopLevelType(decompiler, owner.GetStubFile(imageIndex), TopLevelOf(tm));
                        ExportProfiler.RecordTemplateDecompile(tDec);
                        var flags = Transforms.AstWalk.ScanFlags(syntax);
                        // Diagnostic: IL2CPPSTUDIO_TEMPLATE_MODE=raw|pre skips template-preparation
                        // stages so their cost/output effect can be measured; default is full.
                        var tmplMode = EnvSwitches.GetValue(EnvSwitches.TemplateMode);
                        IReadOnlyList<Transforms.CalleeTemplate> preTemplates = [];
                        if (flags.HasBodies && tmplMode != "raw")
                        {
                            var tCore = ExportProfiler.Start();
                            owner.ApplyCoreAndLoopTransforms(syntax, imageIndex, in flags, recordErrorLog: false);
                            ExportProfiler.RecordTemplateCore(tCore);
                            if (Transforms.PassSwitch.IsEnabled("LocalDeclarationCleaner.PruneUnreachable")) Transforms.LocalDeclarationCleaner.PruneUnreachable(syntax);
                            var tExt = ExportProfiler.Start();
                            preTemplates = Transforms.TemplateExtractor.ExtractFromType(syntax, tm.FullName);
                            ExportProfiler.RecordTemplateExtract(tExt);
                            if (tmplMode != "pre" && Transforms.PassSwitch.IsEnabled("InlinedCallReconstructor.Apply"))
                            {
                                var tLocal = ExportProfiler.Start();
                                Transforms.InlinedCallReconstructor.Apply(syntax, provider: null, declaringTypeFullName: tm.FullName);
                                ExportProfiler.RecordTemplateLocalReconstruct(tLocal);
                            }
                        }
                        var tPost = ExportProfiler.Start();
                        var postTemplates = Transforms.TemplateExtractor.ExtractFromType(syntax, tm.FullName);
                        ExportProfiler.RecordTemplateExtract(tPost);
                        var extracted = preTemplates.Count > 0
                            ? Transforms.TemplateExtractor.MergeTemplates(postTemplates, preTemplates)
                            : postTemplates;
                        owner._inlinedTemplateCache[key] = new TemplateCacheEntry(extracted);
                        owner._inlinedTemplateOrder.Enqueue(key);
                        owner.TrimInlinedTemplateCache(imageIndex);
                        ExportProfiler.CountTemplateExtraction(extracted.Count);
                        return extracted;
                    }
                    catch (OperationCanceledException) { throw; }
                    catch
                    {
                        owner._inlinedTemplateCache[key] = new TemplateCacheEntry([]);
                        owner._inlinedTemplateOrder.Enqueue(key);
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

    private IReadOnlySet<string> ReadCoreReferenceTypeNames(bool publicOnly = true)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var assembly in _bcl.IsCoreClr ? new[] { "System.Private.CoreLib", "System.Runtime" } : new[] { "mscorlib", "System", "System.Core" })
        {
            if (LoadBcl(assembly) is not { Metadata: var metadata }) continue;
            foreach (var handle in metadata.TypeDefinitions)
            {
                var definition = metadata.GetTypeDefinition(handle);
                if (publicOnly && (definition.Attributes & TypeAttributes.VisibilityMask) != TypeAttributes.Public) continue;
                var ns = metadata.GetString(definition.Namespace);
                var name = metadata.GetString(definition.Name);
                names.Add(ns.Length == 0 ? name : ns + "." + name);
            }
        }
        return names;
    }

    private IReadOnlySet<string> ReadCoreReferenceNestedTypeNames()
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        foreach (var assembly in _bcl.IsCoreClr ? new[] { "System.Private.CoreLib", "System.Runtime" } : new[] { "mscorlib", "System", "System.Core" })
        {
            if (LoadBcl(assembly) is not { Metadata: var metadata }) continue;
            foreach (var handle in metadata.TypeDefinitions)
            {
                var definition = metadata.GetTypeDefinition(handle);
                var nestedHandles = definition.GetNestedTypes();
                if (nestedHandles.Length == 0) continue;
                var ns = metadata.GetString(definition.Namespace);
                var name = metadata.GetString(definition.Name);
                var outerFullName = ns.Length == 0 ? name : ns + "." + name;
                foreach (var nh in nestedHandles)
                {
                    var nestedName = metadata.GetString(metadata.GetTypeDefinition(nh).Name);
                    names.Add(outerFullName + "+" + nestedName);
                }
            }
        }
        return names;
    }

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
        var normalized = CSharpLanguageVersions.Normalize(LanguageVersion);
        var key = (imageIndex, isPristine, normalized);
        if (_typeSystems.TryGetValue(key, out var cached) && ReferenceEquals(cached.File, file))
            return cached.TypeSystem;
        var ts = new DecompilerTypeSystem(file, _sharedResolver, isPristine ? CreateBclSettings(normalized) : CreateSettings(normalized));
        _typeSystems[key] = (file, ts);
        return ts;
    }

    private CSharpDecompiler NewDecompiler(int imageIndex, MetadataFile file, bool isPristine, CancellationToken ct = default)
    {
        var normalized = CSharpLanguageVersions.Normalize(LanguageVersion);
        return CreateDecompiler(GetOrCreateTypeSystem(imageIndex, file, isPristine), isPristine ? CreateBclSettings(normalized) : CreateSettings(normalized), isPristine, ct);
    }

    private static CSharpDecompiler CreateDecompiler(
        DecompilerTypeSystem typeSystem, DecompilerSettings settings, bool isPristine, CancellationToken ct = default)
    {
        var decompiler = new CSharpDecompiler(typeSystem, settings) { CancellationToken = ct };
        if (!isPristine)
            decompiler.ILTransforms.Add(new ReferenceNullComparisons());
        return decompiler;
    }

    /// <summary>
    /// Directory of the publicized reference copies the exported project compiles against (see
    /// <see cref="Workspace.ProjectReferences"/>). A member that the stub reports as inaccessible is checked against
    /// the copy the compiler actually sees: publicizing (and the project's reference set) is what decides whether the
    /// lifted call binds or has to become a native call. Null outside an export (inspect/GUI/MCP renders):
    /// visibility is then computed from the publicizer's own rules, so an interactive render shows the same
    /// bound call an export would instead of collapsing it into a native call for lack of a directory.
    /// </summary>
    public string? ReferenceDirectory { get; set; }

    private readonly ConcurrentDictionary<string, Dictionary<string, AsmResolver.DotNet.TypeDefinition>?> _referenceTypes = new(StringComparer.OrdinalIgnoreCase);
    private readonly ConcurrentDictionary<string, HashSet<string>> _publicizeSkipSets = new(StringComparer.OrdinalIgnoreCase);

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
    /// stay a call instead of becoming <c>CallNative("inaccessible:…")</c>. During an export the materialized copy
    /// on disk is the ground truth (it also covers a pristine copy that could not be publicized and was kept
    /// as-is); with no reference directory the same answer is computed from the publicizer's rules, gated on
    /// the assembly actually having a reference copy in an export (a stub image, or a pristine BCL assembly).
    /// </summary>
    public bool IsVisibleInReference(IMember member)
    {
        if (member.DeclaringTypeDefinition is not { } decl || member.ParentModule?.AssemblyName is not { } assemblyName) return false;
        if (ReferenceDirectory is null)
        {
            var pristineBcl = BclReferenceProvider.IsBclAssembly(assemblyName) && _bcl.Find(assemblyName) is not null;
            // No reference copy would exist for an unknown assembly, so a non-public member stays
            // invisible; a public one needs no publicizing and stays callable as before.
            if (!pristineBcl && _stubs.FindImage(assemblyName) < 0)
                return member.Accessibility == Accessibility.Public;
            // Mirror ProjectReferences: a pristine BCL copy skips duplicated types across both the model
            // and the pristine BCL set; a stub reference skips only model duplicates.
            var skip = _publicizeSkipSets.GetOrAdd(assemblyName, name =>
                Workspace.ProjectReferences.SkipPublicizingFor(_model, name, pristineBcl ? _bcl : null));
            return Workspace.ReferencePublicizer.IsVisibleAfterPublicizing(member, skip);
        }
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
    private static string AsmResolverName(ITypeDefinition type) => type.ReflectionName.Replace('+', '/');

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

    private string Guard(Func<string> action, string what, Func<Exception, string?>? fallback = null)
    {
        try { return action(); }
        catch (OperationCanceledException) { throw; }
        catch (Exception ex)
        {
            if (EnvSwitches.IsOn(EnvSwitches.DecompileFailureTrace))
                Console.Error.WriteLine($"Decompilation of {what} failed: {ex}");
            _sink.Warn(DiagnosticCategory.Decompilation, DiagnosticCodes.DecompilationFailed, $"Decompiling {what} failed: {ex.Message}", new() { TypeName = what }, ex);
            ErrorLog.Add("(decompiler)", "DecompilationFailure", what, null, ex.ToString(),
                fallback is null
                    ? "Member output replaced by a failure comment."
                    : "Type output replaced by a declaration shell with visible failure residue per body.");
            if (fallback is not null)
            {
                try
                {
                    if (fallback(ex) is { } shell) return shell;
                }
                catch (OperationCanceledException) { throw; }
                catch
                {
                    // The shell is best-effort; the failure comment below still names the cause.
                }
            }
            return $"// Decompilation of {what} failed: {ex.GetType().Name}: {ex.Message}";
        }
    }

    /// <summary>
    /// Declaration shell for a type whose transform pipeline threw: a fresh decompile with
    /// every body replaced by visible failure residue (a native-intrinsic marker statement
    /// plus a throw), so references to the type and its members still bind downstream
    /// instead of cascading into missing-type errors, and no body can be counted as
    /// reconstructed. Declarations, signatures and enum values are kept as decompiled;
    /// field/property initializers are dropped because they are body-shaped code that may
    /// carry the shape that failed. Returns null when even the fresh decompile fails.
    /// </summary>
    private string? DeclarationShell(int image, MetadataFile file, TypeModel type,
        IDecompilerTypeSystem typeSystem, Exception cause, CSharpDecompiler? decompiler = null)
    {
        var dc = decompiler ?? new CSharpDecompiler(typeSystem, CreateSettings(LanguageVersion));
        // A shell must belong to this exact stub image and definition. A
        // first-by-name match can accidentally export a different declaration.
        var reader = file.Metadata;
        if (ImageOf(type) != image || file != typeSystem.MainModule.MetadataFile
            || reader.TypeDefinitions.Where(h =>
            {
                var definition = reader.GetTypeDefinition(h);
                return !definition.IsNested && reader.StringComparer.Equals(definition.Name, type.Name)
                    && reader.StringComparer.Equals(definition.Namespace, type.Namespace);
            }).Take(2).ToArray() is not [var handle])
        {
            ShapeCounters.Hit("declaration-shell:decline=identity");
            return null;
        }
        var tree = dc.Decompile(new[] { (EntityHandle)handle });
        if (!Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.TypeDeclaration>(tree)
            .Any(d => d.GetSymbol() is ITypeDefinition entity && entity.MetadataToken == handle
                && entity.ParentModule?.MetadataFile == file))
            return null;

        StripBodiesToFailureResidue(tree, cause, SanitizationContext, type.FullName);

        var writer = new StringWriter();
        tree.AcceptVisitor(new ICSharpCode.Decompiler.CSharp.OutputVisitor.CSharpOutputVisitor(
            new ICSharpCode.Decompiler.CSharp.OutputVisitor.TextWriterTokenWriter(writer), SharedFormattingOptions));
        return Header(image, pristine: false)
            + $"// Decompilation of {type.FullName} failed: {cause.GetType().Name}: {cause.Message}\n"
            + "// Declaration shell only: every body below is visible failure residue, not reconstructed code.\n"
            + OutputScrubber.Scrub(writer.ToString(), _stubs.ImageName(image), ErrorLog);
    }

    /// <summary>Replaces every body in <paramref name="tree"/> with visible failure residue; see <see cref="DeclarationShell"/>.</summary>
    internal static void StripBodiesToFailureResidue(
        ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree tree, Exception cause,
        Transforms.ExportSanitizationContext? sanitizationContext = null, string declaringTypeFullName = "")
    {
        ICSharpCode.Decompiler.CSharp.Syntax.BlockStatement FailureBody() => new()
        {
            Statements =
            {
                new ICSharpCode.Decompiler.CSharp.Syntax.ExpressionStatement(
                    new ICSharpCode.Decompiler.CSharp.Syntax.InvocationExpression(
                        Transforms.NativeIntrinsicsAst.Member("Stmt"),
                        new ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveExpression(
                            $"decompilation failed: {cause.GetType().Name}: {cause.Message}"))),
                new ICSharpCode.Decompiler.CSharp.Syntax.ThrowStatement(
                    new ICSharpCode.Decompiler.CSharp.Syntax.ObjectCreateExpression(
                        new ICSharpCode.Decompiler.CSharp.Syntax.MemberType(
                            new ICSharpCode.Decompiler.CSharp.Syntax.SimpleType("System"), "NotImplementedException"),
                        new ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveExpression(
                            "Decompilation failed; see the preceding marker."))),
            },
        };

        foreach (var method in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.MethodDeclaration>(tree))
        {
            if (method.Body is null) continue;
            method.Body = FailureBody();
        }
        foreach (var ctor in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.ConstructorDeclaration>(tree))
        {
            if (ctor.Body is null) continue;
            ctor.Body = FailureBody();
        }
        foreach (var accessor in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.Accessor>(tree))
        {
            if (accessor.Body is null) continue;
            accessor.Body = FailureBody();
        }
        foreach (var op in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.OperatorDeclaration>(tree))
        {
            if (op.Body is null) continue;
            op.Body = FailureBody();
        }
        foreach (var dtor in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.DestructorDeclaration>(tree))
        {
            if (dtor.Body is null) continue;
            dtor.Body = FailureBody();
        }
        foreach (var field in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.FieldDeclaration>(tree))
        {
            // Enum member values are declarations, not bodies; keep them.
            if (field.Parent is ICSharpCode.Decompiler.CSharp.Syntax.TypeDeclaration { ClassType: ICSharpCode.Decompiler.CSharp.Syntax.ClassType.Enum })
                continue;
            foreach (var variable in field.Variables)
                variable.Initializer = null;
        }
        foreach (var property in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.PropertyDeclaration>(tree))
        {
            property.Initializer = null;
            if (property.ExpressionBody is not null)
            {
                property.ExpressionBody = null;
                property.Getter = new ICSharpCode.Decompiler.CSharp.Syntax.Accessor { Body = FailureBody() };
            }
        }
        foreach (var indexer in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.IndexerDeclaration>(tree))
        {
            if (indexer.ExpressionBody is not null)
            {
                indexer.ExpressionBody = null;
                indexer.Getter = new ICSharpCode.Decompiler.CSharp.Syntax.Accessor { Body = FailureBody() };
            }
        }
        foreach (var ev in Transforms.AstWalk.Collect<ICSharpCode.Decompiler.CSharp.Syntax.EventDeclaration>(tree))
            foreach (var variable in ev.Variables)
                variable.Initializer = null;

        // The fresh tree bypasses Finish. Match the names used by callers in other files.
        if (sanitizationContext is not null)
            Transforms.ExportIdentifierSanitizer.ApplyShell(tree, sanitizationContext, declaringTypeFullName);
        Transforms.IdentifierEscaper.Apply(tree);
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

    /// <summary>
    /// Decompiles a top-level type. A metadata name containing angle brackets
    /// (<c>&lt;PrivateImplementationDetails&gt;</c>, <c>&lt;Module&gt;</c>) cannot round-trip
    /// through <see cref="FullTypeName"/> — it parses as a generic name, finds nothing, and
    /// yields an empty tree, so callers of its members (ComputeStringHash) dangle (CS0103).
    /// Those types decompile by definition handle instead.
    /// </summary>
    private static ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree DecompileTopLevelType(
        CSharpDecompiler decompiler, MetadataFile file, TypeModel type)
    {
        if (type.FullName.Contains('<') || type.FullName.Contains('>'))
        {
            var handle = FindType(file, type);
            if (!handle.IsNil)
                return decompiler.Decompile(new[] { (EntityHandle)handle });
        }
        return decompiler.DecompileType(new FullTypeName(type.FullName));
    }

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

        public IDisposable BeginSnapshot() => NullSnapshot.Instance;

        private sealed class NullSnapshot : IDisposable
        {
            public static readonly NullSnapshot Instance = new();
            public void Dispose() { }
        }
    }
}
