using System.Buffers;
using System.Collections.Concurrent;
using System.Diagnostics;
using System.Text;
using System.Threading.Channels;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Core.Workspace;

public sealed record ExportedAssembly(string Name, bool Substituted, int Types, int MethodsLifted, string? StubPath, string CSharpFolder, string? CppHeader);

public sealed record ExportSummary(
    string OutputDirectory, string Mode, bool SubstituteBcl, IReadOnlyList<ExportedAssembly> Assemblies, SerializationSummary Artifacts,
    int Warnings, int Errors, TimeSpan Elapsed, ExportCleanlinessReport? Cleanliness = null)
{
    /// <summary>Census headline counts for the exported assemblies (full bundle in census.json).</summary>
    public int CensusEmptySilent { get; init; }
    public int CensusRestored { get; init; }
    public int CensusPartial { get; init; }
    public int CensusStub { get; init; }
    public int CensusMarkerOnly { get; init; }
    public int CensusLegitEmpty { get; init; }
    public int CensusIntrinsics { get; init; }
    /// <summary>Assemblies skipped on a resumed export because their checkpoint verified.</summary>
    public int ResumedAssemblies { get; init; }
}

/// <summary>Optional export behaviours. Defaults reproduce the classic export exactly,
/// plus the always-written name-map.json and evidence-cards.json.</summary>
public sealed record ExportOptions
{
    /// <summary>Write a per-assembly checkpoint manifest + census fragments.</summary>
    public bool Checkpoint { get; init; }

    /// <summary>Skip assemblies whose checkpoint fingerprint and tree hash verify.</summary>
    public bool Resume { get; init; }

    /// <summary>Also write the diff-friendly per-type split under diff/.</summary>
    public bool DiffSplit { get; init; }

    /// <summary>Also write script.json, static-fields.json and headers/.</summary>
    public bool Interop { get; init; }

    /// <summary>Optional C# language version override for this export (null uses workspace setting).</summary>
    public ICSharpCode.Decompiler.CSharp.LanguageVersion? CSharpLanguageVersion { get; init; }

    /// <summary>Rewrite illegal/obfuscated C# identifiers deterministically in exported source and emit name-map.tsv.</summary>
    public bool SanitizeNames { get; init; }
}

/// <summary>
/// "Export All": for each assembly writes the lifted stub DLL, C# per top-level type, IL per type and one C++
/// header, plus the workspace artifacts (resources, strings, metadata report) and a diagnostics log. With BCL
/// substitution enabled, BCL assemblies are not lifted (Clean/Fast); their C++ headers are still written.
/// The CLI and GUI both call this, so the outputs are identical.
/// </summary>
public static class ExportService
{
    private sealed class AssemblyPlan(
        AssemblyModel asm,
        string dir,
        string csDir,
        string ilDir,
        int image,
        bool substituted,
        List<TypeModel> topLevel,
        int lifted)
    {
        public readonly AssemblyModel Asm = asm;
        public readonly string Dir = dir;
        public readonly string CsDir = csDir;
        public readonly string IlDir = ilDir;
        public readonly int Image = image;
        public readonly bool Substituted = substituted;
        public readonly List<TypeModel> TopLevel = topLevel;
        public readonly int Lifted = lifted;
        public string? StubPath;
        public string? CppPath;
        public bool UsesUnscopedRef;
        public bool UsesCorlibPolyfills;
    }

    private static bool NeedsUnscopedRefDefinition(Il2CppWorkspace ws) =>
        !ws.Model.Types.Any(t => t.FullName == "System.Diagnostics.CodeAnalysis.UnscopedRefAttribute");

    /// <summary>
    /// Project-reference graph for one export: sibling assemblies reference each
    /// other's projects where acyclic (see <see cref="ExportProjectGraph"/>), so an
    /// editor opening the export root navigates reconstructed source across
    /// assemblies instead of stub metadata.
    /// </summary>
    private static (IReadOnlyDictionary<string, ExportProjectGraph.Links> Links, List<ExportProjectGraph.Node> Nodes)
        BuildProjectGraph(Il2CppWorkspace ws, IReadOnlyList<(AssemblyModel Asm, string Segment, bool HasProject)> exported)
    {
        var nodes = exported.Select(e => new ExportProjectGraph.Node(
            e.Asm.Name, e.Segment, e.Asm.ImageName, e.HasProject,
            BclReferenceProvider.IsBclAssembly(e.Asm.Name))).ToList();
        var deps = new Dictionary<string, IReadOnlyList<string>>(StringComparer.OrdinalIgnoreCase);
        foreach (var e in exported)
            deps[e.Asm.Name] = ProjectReferences.DependenciesOf(ws, e.Asm).Select(d => d.Name).ToList();
        return (ExportProjectGraph.Compute(nodes, deps), nodes);
    }

    private static void WriteSolutionFile(Il2CppWorkspace ws, string outDir, List<ExportProjectGraph.Node> nodes)
    {
        if (!nodes.Any(n => n.HasProject)) return;
        try
        {
            File.WriteAllText(Path.Combine(outDir, "Il2CppStudio.sln"),
                ExportProjectGraph.BuildSolutionText(nodes));
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            ws.Sink.Warn(DiagnosticCategory.Extraction, DiagnosticCodes.ExtractionEntryFailed,
                $"Solution file: {ex.Message}", new(), ex);
        }
    }

    private static IReadOnlyList<string> DropProjectReferencedStubs(
        IReadOnlyList<string> refs, ExportProjectGraph.Links links) =>
        links.StubFileNamesToDrop.Count == 0
            ? refs
            : refs.Where(r => !links.StubFileNamesToDrop.Contains(Path.GetFileName(r))).ToList();

    public static ExportSummary ExportAll(Il2CppWorkspace ws, string outDir, bool includeIl = true, Func<AssemblyModel, bool>? filter = null,
        IProgress<string>? progress = null, CancellationToken ct = default, bool includeScripts = false,
        ExportOptions? options = null)
    {
        using var _envScope = EnvSwitches.BeginScope();
        options ??= new ExportOptions();
        if (options.Checkpoint || options.Resume)
            return ExportCheckpointed(ws, outDir, includeIl, filter, progress, ct, includeScripts, options);
        ExportProfiler.Reset();
        var sw = Stopwatch.StartNew();
        Directory.CreateDirectory(outDir);

        _ = ws.Stubs;
        _ = ws.Decompiler;
        _ = ws.Cpp;
        var sharedBcl = ws.Decompiler.Bcl;
        var materializedRefs = new ConcurrentDictionary<string, Lazy<string?>>(StringComparer.OrdinalIgnoreCase);
        var refsDir = Path.GetFullPath(Path.Combine(outDir, "_references"));

        var assemblies = ws.Model.Assemblies
            .OrderBy(a => a.Name, StringComparer.OrdinalIgnoreCase)
            .Where(a => filter is null || filter(a))
            .ToList();

        var previousLangVersion = ws.Decompiler.LanguageVersion;
        var previousSanitization = ws.Decompiler.SanitizationContext;
        ExportSanitizationContext? sanitizeCtx = null;
        if (options.CSharpLanguageVersion is { } requestedLangVersion)
            ws.Decompiler.LanguageVersion = requestedLangVersion;
        if (options.SanitizeNames)
        {
            sanitizeCtx = ExportSanitizationContext.Build(ws, assemblies);
            ws.Decompiler.SanitizationContext = sanitizeCtx;
        }
        var activeLangVersion = ws.Decompiler.LanguageVersion;

        var usedRelativePaths = new Dictionary<string, (Dictionary<int, string> ByTypeIndex, HashSet<string> Used)>(StringComparer.OrdinalIgnoreCase);
        string RelativeTypePath(AssemblyPlan p, TypeModel type)
        {
            if (sanitizeCtx is null)
                return Path.Combine(type.Namespace.Length == 0 ? "-" : WorkspaceSerializer.Sanitize(type.Namespace), WorkspaceSerializer.Sanitize(type.Name));
            return sanitizeCtx.SanitizeRelativePath(type);
        }

        // Pre-lift all selected non-BCL assemblies in one pass so StubModules stay immutable during parallel export.
        var preLifted = false;
        if (ws.BodyProvider is { } provider)
        {
            var allMethods = new List<int>();
            void Collect(TypeModel t) { allMethods.AddRange(t.Methods.Select(m => m.Index)); foreach (var n in t.NestedTypes) Collect(n); }
            foreach (var asm in assemblies)
            {
                if (ws.SubstituteBcl && BclReferenceProvider.IsBclAssembly(asm.Name)) continue;
                foreach (var ns in asm.Namespaces)
                    foreach (var t in ns.Types)
                        Collect(t);
            }
            if (allMethods.Count > 0)
            {
                var tLift = ExportProfiler.Start();
                provider.EnsureLifted(allMethods);
                ExportProfiler.RecordPreLift(tLift);
            }
            preLifted = true;
        }

        var plans = new AssemblyPlan[assemblies.Count];
        var usedAssemblyDirs = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        for (var i = 0; i < assemblies.Count; i++)
        {
            var asm = assemblies[i];
            var dir = Path.Combine(outDir, SafePath.UniqueSegment(asm.Name, usedAssemblyDirs));
            var image = ws.Stubs.FindImage(asm.ImageName);
            var substituted = ws.SubstituteBcl && BclReferenceProvider.IsBclAssembly(asm.Name);
            var topLevel = asm.Namespaces.SelectMany(n => n.Types).ToList();
            var lifted = 0;
            if (!substituted && ws.BodyProvider is { } bp)
            {
                var all = new List<int>();
                void CollectAsm(TypeModel t) { all.AddRange(t.Methods.Select(m => m.Index)); foreach (var n in t.NestedTypes) CollectAsm(n); }
                topLevel.ForEach(CollectAsm);
                lifted = preLifted && bp is Lifting.LiftingBodyProvider lbp
                    ? all.Distinct().Count(m => lbp.Results.TryGetValue(m, out var r) && r.Success)
                    : bp.EnsureLifted(all);
            }
            plans[i] = new AssemblyPlan(asm, dir, Path.Combine(dir, "csharp"), Path.Combine(dir, "il"), image, substituted, topLevel, lifted);
        }

        // Ordinal: file systems differ in case sensitivity, and namespaces that differ only by case do occur. On a
        // case-insensitive file system a second create of the same directory is a harmless no-op.
        var createdDirs = new ConcurrentDictionary<string, byte>(StringComparer.Ordinal);
        void EnsureDir(string path)
        {
            if (createdDirs.TryAdd(path, 0))
                Directory.CreateDirectory(path);
        }

        foreach (var p in plans)
        {
            EnsureDir(p.Dir);
            if (p.Image < 0 || (filter is null && p.Substituted)) continue;
            foreach (var type in p.TopLevel)
            {
                var relPath = RelativeTypePath(p, type);
                var nsDir = Path.GetDirectoryName(relPath) ?? "-";
                EnsureDir(Path.Combine(p.CsDir, nsDir));
                if (includeIl && !p.Substituted)
                    EnsureDir(Path.Combine(p.IlDir, nsDir));
            }
        }

        var writeChannel = Channel.CreateBounded<(string Path, string Content)>(new BoundedChannelOptions(512)
        {
            FullMode = BoundedChannelFullMode.Wait,
            SingleReader = false,
            SingleWriter = false,
        });
        // Dedicated threads, not pool work items: producers are Parallel.ForEach workers that block on the bounded
        // channel when it is full, so a writer queued on the same pool can leave the export deadlocked (and a writer
        // that throws must fail the channel instead of leaving every producer waiting forever).
        var writerTasks = new Task[4];
        for (var w = 0; w < writerTasks.Length; w++)
        {
            writerTasks[w] = Task.Factory.StartNew(() =>
            {
                try
                {
                    while (writeChannel.Reader.WaitToReadAsync(ct).AsTask().GetAwaiter().GetResult())
                    {
                        while (writeChannel.Reader.TryRead(out var item))
                        {
                            var tIo = ExportProfiler.Start();
                            WriteUtf8Fast(item.Path, item.Content);
                            ExportProfiler.RecordFileWrite(tIo);
                        }
                    }
                }
                catch (Exception ex)
                {
                    writeChannel.Writer.TryComplete(ex);
                    throw;
                }
            }, CancellationToken.None, TaskCreationOptions.LongRunning, TaskScheduler.Default);
        }

        void EnqueueWrite(string path, string content)
        {
            var item = (path, content);
            while (!writeChannel.Writer.TryWrite(item))
            {
                ct.ThrowIfCancellationRequested();
                if (!writeChannel.Writer.WaitToWriteAsync(ct).AsTask().GetAwaiter().GetResult())
                    throw new OperationCanceledException(ct);
            }
        }

        var failedInTry = false;
        var cleanliness = new ExportCleanlinessAccumulator();
        Task<CensusReport>? censusTask = null;
        Task<SerializationSummary>? artifactsTask = null;
        try
        {
            var parallelOpts = new ParallelOptions { CancellationToken = ct };

            progress?.Report($"Generating headers and decompiling {plans.Length} assemblies…");

            // Census, artifacts and reference warming only read the pre-lifted
            // stub modules and the model, and write to their own files, so they
            // overlap the header/stub phases and decompilation instead of
            // running serially between them. Reference warming must complete
            // before decompilation: the decompiler resolves cross-assembly
            // symbols from exactly those files, so a publicized reference
            // member binds instead of collapsing into a native call.
            var exportedNamesEarly = new HashSet<string>(assemblies.Select(a => a.Name), StringComparer.Ordinal);
            censusTask = Task.Run(
                () => WorkspaceCensus.Build(ws, a => exportedNamesEarly.Contains(a.Name), ct: ct), ct);
            artifactsTask = Task.Run(() =>
            {
                var tArt = ExportProfiler.Start();
                var result = ws.ExportArtifacts(Path.Combine(outDir, "_artifacts"), includeRawSections: true);
                ExportProfiler.RecordArtifacts(tArt);
                return result;
            }, ct);
            ws.Decompiler.ReferenceDirectory = refsDir;
            var warmRefsTask = Task.Run(() =>
            {
                var tRefsEarly = ExportProfiler.Start();
                ProjectReferences.WarmAll(ws, plans.Where(p => p.Image >= 0 && !p.Substituted).Select(p => p.Asm), refsDir, sharedBcl, materializedRefs);
                ExportProfiler.RecordProjectRefs(tRefsEarly);
            }, ct);

            Parallel.ForEach(plans, parallelOpts, p =>
            {
                try
                {
                    var cppPath = Path.Combine(p.Dir, WorkspaceSerializer.Sanitize(p.Asm.Name) + ".h");
                    var tCpp = ExportProfiler.Start();
                    var header = ws.Cpp.GenerateImageHeader(p.Asm);
                    ExportProfiler.RecordCppHeader(tCpp);
                    EnqueueWrite(cppPath, header);
                    p.CppPath = cppPath;
                }
                catch (Exception ex) when (ex is not OperationCanceledException)
                {
                    ws.Sink.Warn(DiagnosticCategory.Extraction, DiagnosticCodes.ExtractionEntryFailed,
                        $"C++ header for {p.Asm.Name}: {ex.Message}", new() { AssemblyName = p.Asm.Name }, ex);
                }
            });

            Parallel.ForEach(plans, parallelOpts, p =>
            {
                if (p.Substituted || p.Image < 0) return;
                if (ws.Decompiler.GetStubImage(p.Image) is { } bytes)
                {
                    var stubPath = SafePath.ContainedPath(p.Dir, p.Asm.ImageName);
                    File.WriteAllBytes(stubPath, bytes);
                    p.StubPath = stubPath;
                }
            });

            warmRefsTask.GetAwaiter().GetResult();

            var batchPlans = new List<AssemblyPlan>(plans.Length);
            var requests = new List<DecompilerService.BatchImageRequest>(plans.Length);
            foreach (var p in plans)
            {
                if (p.Image < 0) continue;
                if (filter is null && p.Substituted) continue;
                batchPlans.Add(p);
                requests.Add(new DecompilerService.BatchImageRequest(
                    p.Image, p.Asm.ImageName, p.TopLevel, includeIl && !p.Substituted, p.Substituted));
            }
            var unityScripts = ExportCleanlinessAnalyzer.BuildUnityScriptLookup(ws);
            if (requests.Count > 0)
            {
                ws.Decompiler.DecompileImagesBatch(requests, (reqIdx, type, cs, il) =>
                {
                    var plan = batchPlans[reqIdx];
                    var rel = RelativeTypePath(plan, type);
                    if (sanitizeCtx is not null)
                    {
                        lock (usedRelativePaths)
                        {
                            if (!usedRelativePaths.TryGetValue(plan.Asm.Name, out var state))
                                usedRelativePaths[plan.Asm.Name] = state = (new Dictionary<int, string>(), new HashSet<string>(StringComparer.OrdinalIgnoreCase));
                            if (state.ByTypeIndex.TryGetValue(type.Index, out var existingRel))
                            {
                                rel = existingRel;
                            }
                            else
                            {
                                if (!state.Used.Add(rel))
                                {
                                    var dirPart = Path.GetDirectoryName(rel) ?? "-";
                                    var stem = Path.GetFileName(rel);
                                    var hash = ExportIdentifierSanitizer.ShortHash(type.FullName);
                                    rel = Path.Combine(dirPart, $"{stem}_{hash}");
                                    var n = 2;
                                    while (!state.Used.Add(rel)) rel = Path.Combine(dirPart, $"{stem}_{hash}_{n++}");
                                }
                                state.ByTypeIndex[type.Index] = rel;
                            }
                        }
                    }
                    if (cs.Contains(ProjectFileWriter.UnscopedRefUsage, StringComparison.Ordinal)) Volatile.Write(ref plan.UsesUnscopedRef, true);
                    if (cs.Contains(ProjectFileWriter.CorlibPolyfillsUsage, StringComparison.Ordinal)) Volatile.Write(ref plan.UsesCorlibPolyfills, true);
                    if (!plan.Substituted)
                    {
                        var isUnityScript = (uint)type.Index < (uint)unityScripts.Length && unityScripts[type.Index];
                        cleanliness.Record(Path.Combine(WorkspaceSerializer.Sanitize(plan.Asm.Name), rel + ".cs"), cs, isUnityScript);
                    }
                    EnqueueWrite(Path.Combine(plan.CsDir, rel + ".cs"), cs);
                    if (il.Length > 0) EnqueueWrite(Path.Combine(plan.IlDir, rel + ".il"), il);
                }, ct);
            }


            var (projectLinks, projectNodes) = BuildProjectGraph(ws,
                plans.Select(p => (p.Asm, Path.GetFileName(p.Dir), p.Image >= 0 && !p.Substituted)).ToList());
            Parallel.ForEach(plans, parallelOpts, p =>
            {
                if (p.Image < 0 || p.Substituted) return;
                try
                {
                    var tRefs = ExportProfiler.Start();
                    var refs = ProjectReferences.Materialize(ws, p.Asm, refsDir, sharedBcl, materializedRefs);
                    var links = projectLinks.GetValueOrDefault(p.Asm.Name, ExportProjectGraph.Links.None);
                    ProjectFileWriter.Write(p.Dir, p.Asm.Name, DropProjectReferencedStubs(refs, links),
                        p.UsesUnscopedRef && NeedsUnscopedRefDefinition(ws),
                        links.ProjectReferencePaths, links.InternalsVisibleTo, activeLangVersion, p.UsesCorlibPolyfills);
                    ExportProfiler.RecordProjectRefs(tRefs);
                }
                catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
                {
                    ws.Sink.Warn(DiagnosticCategory.Extraction, DiagnosticCodes.ExtractionEntryFailed,
                        $"Project file for {p.Asm.Name}: {ex.Message}", new() { AssemblyName = p.Asm.Name }, ex);
                }
            });
            WriteSolutionFile(ws, outDir, projectNodes);
        }
        catch
        {
            failedInTry = true;
            throw;
        }
        finally
        {
            ws.Decompiler.SanitizationContext = previousSanitization;
            ws.Decompiler.LanguageVersion = previousLangVersion;
            writeChannel.Writer.TryComplete();
            try
            {
                Task.WhenAll(writerTasks).GetAwaiter().GetResult();
            }
            catch when (failedInTry)
            {
                // The producer already threw its real exception; do not replace it with a
                // secondary writer/shutdown failure while draining the channel.
            }
        }

        if (sanitizeCtx is not null)
        {
            var tsvPath = sanitizeCtx.WriteTsv(outDir);
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"Name map written: {tsvPath}", new() { File = tsvPath });
        }

        var results = new List<ExportedAssembly>(plans.Length);
        foreach (var p in plans)
            results.Add(new ExportedAssembly(p.Asm.Name, p.Substituted, p.Asm.TypeCount, p.Lifted, p.StubPath, p.CsDir, p.CppPath));

        var artifacts = artifactsTask is not null
            ? artifactsTask.GetAwaiter().GetResult()
            : ws.ExportArtifacts(Path.Combine(outDir, "_artifacts"), includeRawSections: true);
        if (includeScripts)
        {
            progress?.Report("Exporting IDA Pro & Ghidra annotation scripts…");
            AnnotationScriptExporter.Export(ws, outDir);
        }
        foreach (var log in ws.Decompiler.ErrorLog.WriteAll(outDir))
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted, $"Error log written: {log}", new() { File = log });
        var collector = ws.Sink as DiagnosticCollector;
        if (collector is not null)
            WorkspaceSerializer.WriteJson(Path.Combine(outDir, "diagnostics.json"), DeterministicDiagnostics(collector), WorkspaceSerializer.JsonContext.IReadOnlyListDiagnostic);

        var cleanlinessReport = cleanliness.Build();
        // Census bundle: per-method category, reason codes, intrinsic counts and provenance
        // ledger for exactly the exported assemblies. Residue stays visible in the summary.
        var exportedNames = new HashSet<string>(assemblies.Select(a => a.Name), StringComparer.Ordinal);
        var census = censusTask is not null
            ? censusTask.GetAwaiter().GetResult()
            : WorkspaceCensus.Build(ws, a => exportedNames.Contains(a.Name), ct: ct);
        WorkspaceSerializer.WriteJson(Path.Combine(outDir, "census.json"), census, WorkspaceSerializer.JsonContext.CensusReport);
        File.WriteAllText(Path.Combine(outDir, "census-summary.txt"), census.SummaryText());
        WriteExportExtras(ws, outDir, assemblies, census, options, ct);

        var summary = new ExportSummary(outDir, ws.ModeLabel, ws.SubstituteBcl, results, artifacts,
            collector?.CountOf(DiagnosticSeverity.Warning) ?? 0, (collector?.CountOf(DiagnosticSeverity.Error) ?? 0) + (collector?.CountOf(DiagnosticSeverity.Fatal) ?? 0),
            sw.Elapsed, cleanlinessReport.TotalFiles > 0 ? cleanlinessReport : null)
        {
            CensusEmptySilent = census.EmptySilent,
            CensusRestored = census.CategoryCounts.GetValueOrDefault("restored"),
            CensusPartial = census.CategoryCounts.GetValueOrDefault("partial"),
            CensusStub = census.CategoryCounts.GetValueOrDefault("stub"),
            CensusMarkerOnly = census.CategoryCounts.GetValueOrDefault("marker-only"),
            CensusLegitEmpty = census.CategoryCounts.GetValueOrDefault("legit-empty"),
            CensusIntrinsics = census.IntrinsicCounts.Values.Sum(),
        };
        WorkspaceSerializer.WriteJson(Path.Combine(outDir, "export-summary.json"), summary, WorkspaceSerializer.JsonContext.ExportSummary);
        ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
            $"Exported {results.Count} assemblies to '{outDir}' in {sw.Elapsed.TotalSeconds:F1}s.", new() { File = outDir });
        ExportProfiler.Report(sw.Elapsed);
        return summary;
    }


    /// <summary>
    /// Checkpointed export: assemblies are exported one at a time (per-type parallelism
    /// inside each), and after each assembly its census fragment and manifest entry are
    /// persisted. A later run with <see cref="ExportOptions.Resume"/> skips assemblies
    /// whose fingerprint and tree hash verify, and merges the census bundle from the
    /// per-assembly fragments — so a killed whole-game export resumes where it stopped
    /// instead of starting over, and the merged census is identical either way.
    /// </summary>
    private static ExportSummary ExportCheckpointed(
        Il2CppWorkspace ws, string outDir, bool includeIl, Func<AssemblyModel, bool>? filter,
        IProgress<string>? progress, CancellationToken ct, bool includeScripts, ExportOptions options)
    {
        ExportProfiler.Reset();
        var sw = Stopwatch.StartNew();
        Directory.CreateDirectory(outDir);
        _ = ws.Stubs;
        _ = ws.Decompiler;
        _ = ws.Cpp;
        var sharedBcl = ws.Decompiler.Bcl;
        var materializedRefs = new ConcurrentDictionary<string, Lazy<string?>>(StringComparer.OrdinalIgnoreCase);
        var refsDir = Path.GetFullPath(Path.Combine(outDir, "_references"));

        var assemblies = ws.Model.Assemblies
            .OrderBy(a => a.Name, StringComparer.OrdinalIgnoreCase)
            .Where(a => filter is null || filter(a))
            .ToList();

        var previousLangVersion = ws.Decompiler.LanguageVersion;
        var previousSanitization = ws.Decompiler.SanitizationContext;
        ExportSanitizationContext? sanitizeCtx = null;
        if (options.CSharpLanguageVersion is { } requestedLangVersion)
            ws.Decompiler.LanguageVersion = requestedLangVersion;
        if (options.SanitizeNames)
        {
            sanitizeCtx = ExportSanitizationContext.Build(ws, assemblies);
            ws.Decompiler.SanitizationContext = sanitizeCtx;
        }
        try
        {

        // Reference copies first, exactly as the batch path: cross-assembly symbols must
        // bind from the same files whether an assembly is exported now or resumed later.
        ProjectReferences.WarmAll(ws, assemblies, refsDir, sharedBcl, materializedRefs);
        ws.Decompiler.ReferenceDirectory = refsDir;

        var checkpoint = ExportCheckpoint.Load(outDir);
        Directory.CreateDirectory(checkpoint.CheckpointDir);
        var usedDirs = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var segments = assemblies.Select(a => SafePath.UniqueSegment(a.Name, usedDirs)).ToList();
        var (projectLinks, projectNodes) = BuildProjectGraph(ws,
            assemblies.Select((a, i) => (a, segments[i],
                ws.Stubs.FindImage(a.ImageName) >= 0
                && !(ws.SubstituteBcl && BclReferenceProvider.IsBclAssembly(a.Name)))).ToList());
        var results = new List<ExportedAssembly>(assemblies.Count);
        var censusFragments = new List<CensusReport>(assemblies.Count);
        var resumed = 0;

        for (var asmIndex = 0; asmIndex < assemblies.Count; asmIndex++)
        {
            var asm = assemblies[asmIndex];
            ct.ThrowIfCancellationRequested();
            var segment = segments[asmIndex];
            var dir = Path.Combine(outDir, segment);
            var fingerprint = ExportCheckpoint.InputFingerprint(ws, asm.Name, includeIl, options.SanitizeNames);
            if (options.Resume && checkpoint.TryGetComplete(asm.Name, fingerprint, out var entry))
            {
                resumed++;
                progress?.Report($"Resume: {asm.Name} checkpoint verified, skipped.");
                results.Add(new ExportedAssembly(asm.Name, entry.Substituted, entry.Types,
                    entry.MethodsLifted,
                    entry.StubFile is null ? null : Path.Combine(dir, entry.StubFile),
                    Path.Combine(dir, "csharp"),
                    entry.CppFile is null ? null : Path.Combine(dir, entry.CppFile)));
                censusFragments.Add(ReadCensusFragment(
                    Path.Combine(checkpoint.CheckpointDir, entry.CensusFile)));
                continue;
            }

            progress?.Report($"Exporting {asm.Name}…");
            var exported = ExportAssemblyCore(ws, asm, dir, refsDir, sharedBcl, materializedRefs,
                includeIl, preLifted: false, maxDecompileDegree: null, ct,
                projectLinks.GetValueOrDefault(asm.Name, ExportProjectGraph.Links.None), sanitizeCtx);
            results.Add(exported);

            var fragment = WorkspaceCensus.Build(ws, a => a.Name == asm.Name, ct: ct);
            censusFragments.Add(fragment);
            var censusFile = SafePath.SanitizeSegment(asm.Name) + ".census.json";
            WorkspaceSerializer.WriteJson(Path.Combine(checkpoint.CheckpointDir, censusFile),
                fragment, WorkspaceSerializer.JsonContext.CensusReport);
            checkpoint.Record(asm.Name, segment, fingerprint, censusFile,
                exported.Types, exported.MethodsLifted, exported.Substituted,
                exported.StubPath is null ? null : Path.GetFileName(exported.StubPath),
                exported.CppHeader is null ? null : Path.GetFileName(exported.CppHeader));
        }

        var census = CensusClassifier.BuildReport(
            censusFragments.SelectMany(f => f.Assemblies.SelectMany(
                a => a.Methods.Select(m => (a.Name, m)))));
        WorkspaceSerializer.WriteJson(Path.Combine(outDir, "census.json"), census,
            WorkspaceSerializer.JsonContext.CensusReport);
        File.WriteAllText(Path.Combine(outDir, "census-summary.txt"), census.SummaryText());

        var tArt = ExportProfiler.Start();
        var artifacts = ws.ExportArtifacts(Path.Combine(outDir, "_artifacts"), includeRawSections: true);
        ExportProfiler.RecordArtifacts(tArt);
        if (includeScripts)
            AnnotationScriptExporter.Export(ws, outDir);
        foreach (var log in ws.Decompiler.ErrorLog.WriteAll(outDir))
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"Error log written: {log}", new() { File = log });
        var collector = ws.Sink as DiagnosticCollector;
        if (collector is not null)
            WorkspaceSerializer.WriteJson(Path.Combine(outDir, "diagnostics.json"),
                DeterministicDiagnostics(collector), WorkspaceSerializer.JsonContext.IReadOnlyListDiagnostic);
        WriteExportExtras(ws, outDir, assemblies, census, options, ct);
        WriteSolutionFile(ws, outDir, projectNodes);

        var summary = new ExportSummary(outDir, ws.ModeLabel, ws.SubstituteBcl, results, artifacts,
            collector?.CountOf(DiagnosticSeverity.Warning) ?? 0,
            (collector?.CountOf(DiagnosticSeverity.Error) ?? 0)
                + (collector?.CountOf(DiagnosticSeverity.Fatal) ?? 0),
            sw.Elapsed)
        {
            CensusEmptySilent = census.EmptySilent,
            CensusRestored = census.CategoryCounts.GetValueOrDefault("restored"),
            CensusPartial = census.CategoryCounts.GetValueOrDefault("partial"),
            CensusStub = census.CategoryCounts.GetValueOrDefault("stub"),
            CensusMarkerOnly = census.CategoryCounts.GetValueOrDefault("marker-only"),
            CensusLegitEmpty = census.CategoryCounts.GetValueOrDefault("legit-empty"),
            CensusIntrinsics = census.IntrinsicCounts.Values.Sum(),
            ResumedAssemblies = resumed,
        };
        WorkspaceSerializer.WriteJson(Path.Combine(outDir, "export-summary.json"), summary,
            WorkspaceSerializer.JsonContext.ExportSummary);
        if (sanitizeCtx is not null)
        {
            var tsvPath = sanitizeCtx.WriteTsv(outDir);
            ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
                $"Name map written: {tsvPath}", new() { File = tsvPath });
        }
        ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted,
            $"Exported {results.Count} assemblies ({resumed} resumed) to '{outDir}' in {sw.Elapsed.TotalSeconds:F1}s.",
            new() { File = outDir });
        ExportProfiler.Report(sw.Elapsed);
        return summary;
        }
        finally
        {
            ws.Decompiler.SanitizationContext = previousSanitization;
            ws.Decompiler.LanguageVersion = previousLangVersion;
        }
    }

    private static CensusReport ReadCensusFragment(string path) =>
        System.Text.Json.JsonSerializer.Deserialize(
            File.ReadAllText(path), WorkspaceSerializer.JsonContext.CensusReport)
        ?? throw new InvalidOperationException($"Corrupt census fragment: {path}");

    /// <summary>Always-written name map + bounded evidence cards, plus opt-in diff/interop.</summary>
    private static void WriteExportExtras(
        Il2CppWorkspace ws, string outDir, List<AssemblyModel> assemblies,
        CensusReport census, ExportOptions options, CancellationToken ct)
    {
        var exportedNames = new HashSet<string>(assemblies.Select(a => a.Name), StringComparer.Ordinal);
        InteropExport.WriteNameMapFor(ws, outDir, a => exportedNames.Contains(a.Name));
        var cards = EvidenceCards.FromCensus(census, EvidenceCards.MaxCards);
        WorkspaceSerializer.WriteJson(Path.Combine(outDir, "evidence-cards.json"),
            cards.ToList(), WorkspaceSerializer.JsonContext.ListEvidenceCard);
        if (options.DiffSplit)
            InteropExport.ExportDiffSplit(outDir, Path.Combine(outDir, "diff"), ct);
        if (options.Interop)
            InteropExport.ExportInterop(ws, outDir, a => exportedNames.Contains(a.Name), ct: ct);
    }

    /// <summary>
    /// Exported diagnostics in a content-defined order with timestamps zeroed
    /// and elapsed-time figures in messages normalized: parallel workers record
    /// events in completion order, so the raw snapshot differs between runs and
    /// thread counts even when the export is identical.
    /// </summary>
    private static IReadOnlyList<Diagnostic> DeterministicDiagnostics(DiagnosticCollector collector) =>
        collector.Snapshot()
            .Select(d => d with
            {
                Timestamp = default,
                Message = NormalizeDiagnosticMessage(d.Message),
            })
            .OrderBy(d => d.Code, StringComparer.Ordinal)
            .ThenBy(d => d.Category)
            .ThenBy(d => d.Severity)
            .ThenBy(d => d.Message, StringComparer.Ordinal)
            .ThenBy(d => d.Location?.AssemblyName, StringComparer.Ordinal)
            .ThenBy(d => d.Location?.TypeName, StringComparer.Ordinal)
            .ThenBy(d => d.Location?.MethodName, StringComparer.Ordinal)
            .ThenBy(d => d.Location?.Rva)
            .ThenBy(d => d.Location?.File, StringComparer.Ordinal)
            .ThenBy(d => d.ExceptionType, StringComparer.Ordinal)
            .ThenBy(d => d.ExceptionText, StringComparer.Ordinal)
            .ToList();

    private static string NormalizeDiagnosticMessage(string message)
    {
        message = System.Text.RegularExpressions.Regex.Replace(
            message, @"\bin \d+(\.\d+)?s\b|\(candidates \d+ms[^)]*\)", "(timing omitted)");
        // Cold and cache-hit attribution report the same counts in different
        // words; the exported bundle records the counts only.
        message = System.Text.RegularExpressions.Regex.Replace(
            message,
            @"^(Matched \d+ of \d+ non-metadata call targets to managed method bodies) (?:\(timing omitted\) \(timing omitted\)|\(cached attribution\))\.$",
            "$1.");
        return message;
    }

    private static void WriteUtf8Fast(string path, string content)
    {
        if (content.Length == 0)
        {
            using var emptyHandle = File.OpenHandle(path, FileMode.Create, FileAccess.Write, FileShare.None, FileOptions.None);
            return;
        }

        var maxBytes = Encoding.UTF8.GetMaxByteCount(content.Length);
        var buf = ArrayPool<byte>.Shared.Rent(maxBytes);
        try
        {
            var count = Encoding.UTF8.GetBytes(content.AsSpan(), buf);
            using var handle = File.OpenHandle(path, FileMode.Create, FileAccess.Write, FileShare.None, FileOptions.None);
            if (count > 0)
                RandomAccess.Write(handle, buf.AsSpan(0, count), 0);
        }
        finally
        {
            ArrayPool<byte>.Shared.Return(buf);
        }
    }

    public static ExportedAssembly ExportAssembly(Il2CppWorkspace ws, AssemblyModel asm, string dir, bool includeIl, CancellationToken ct = default) =>
        ExportAssemblyCore(ws, asm, dir, Path.Combine(Path.GetDirectoryName(Path.GetFullPath(dir))!, "_references"), null, null, includeIl, preLifted: false, maxDecompileDegree: null, ct);

    private static ExportedAssembly ExportAssemblyCore(
        Il2CppWorkspace ws,
        AssemblyModel asm,
        string dir,
        string refsDir,
        BclReferenceProvider? sharedBcl,
        ConcurrentDictionary<string, Lazy<string?>>? materializedRefs,
        bool includeIl,
        bool preLifted,
        int? maxDecompileDegree,
        CancellationToken ct,
        ExportProjectGraph.Links? projectLinks = null,
        ExportSanitizationContext? sanitizeCtx = null)
    {
        Directory.CreateDirectory(dir);
        var timer = new PhaseTimer();
        var image = timer.Measure("stubs", () => ws.Stubs.FindImage(asm.ImageName));
        var substituted = ws.SubstituteBcl && BclReferenceProvider.IsBclAssembly(asm.Name);
        var topLevel = asm.Namespaces.SelectMany(n => n.Types).ToList();

        // C++ header (always available — derived from metadata + registration).
        string? cppPath = null;
        try
        {
            cppPath = Path.Combine(dir, WorkspaceSerializer.Sanitize(asm.Name) + ".h");
            var tCpp = ExportProfiler.Start();
            timer.Measure("c++ header", () => File.WriteAllText(cppPath, ws.Cpp.GenerateImageHeader(asm)));
            ExportProfiler.RecordCppHeader(tCpp);
        }
        catch (Exception ex)
        {
            ws.Sink.Warn(DiagnosticCategory.Extraction, DiagnosticCodes.ExtractionEntryFailed, $"C++ header for {asm.Name}: {ex.Message}", new() { AssemblyName = asm.Name }, ex);
        }

        var lifted = 0;
        if (!substituted && ws.BodyProvider is { } provider)
        {
            var all = new List<int>();
            void Collect(TypeModel t) { all.AddRange(t.Methods.Select(m => m.Index)); foreach (var n in t.NestedTypes) Collect(n); }
            topLevel.ForEach(Collect);
            lifted = timer.Measure("lift", () =>
                preLifted && provider is Lifting.LiftingBodyProvider lbp
                    ? all.Distinct().Count(m => lbp.Results.TryGetValue(m, out var r) && r.Success)
                    : provider.EnsureLifted(all));
        }

        string? stubPath = null;
        if (!substituted && image >= 0 && timer.Measure("stub dll", () => ws.Decompiler.GetStubImage(image)) is { } bytes)
        {
            stubPath = SafePath.ContainedPath(dir, asm.ImageName);
            File.WriteAllBytes(stubPath, bytes);
        }

        var csDir = Path.Combine(dir, "csharp");
        var ilDir = Path.Combine(dir, "il");
        if (image >= 0)
        {
            var createdDirs = new HashSet<string>(StringComparer.Ordinal);
            string RelPath(TypeModel type) => sanitizeCtx is not null
                ? sanitizeCtx.SanitizeRelativePath(type)
                : Path.Combine(type.Namespace.Length == 0 ? "-" : WorkspaceSerializer.Sanitize(type.Namespace), WorkspaceSerializer.Sanitize(type.Name));
            foreach (var type in topLevel)
            {
                var relPath = RelPath(type);
                var nsDir = Path.GetDirectoryName(relPath) ?? "-";
                var cDir = Path.Combine(csDir, nsDir);
                if (createdDirs.Add(cDir)) Directory.CreateDirectory(cDir);
                if (includeIl && !substituted)
                {
                    var iDir = Path.Combine(ilDir, nsDir);
                    if (createdDirs.Add(iDir)) Directory.CreateDirectory(iDir);
                }
            }

            var usesUnscopedRef = false;
            var usesCorlibPolyfills = false;
            var usedRelByType = sanitizeCtx is not null ? new Dictionary<int, string>() : null;
            var usedRelPaths = sanitizeCtx is not null ? new HashSet<string>(StringComparer.OrdinalIgnoreCase) : null;
            var decompileWatch = Stopwatch.StartNew();
            ws.Decompiler.DecompileImage(image, topLevel, includeIl && !substituted, (type, cs, il) =>
            {
                var rel = RelPath(type);
                if (usedRelPaths is not null && usedRelByType is not null)
                {
                    lock (usedRelPaths)
                    {
                        if (usedRelByType.TryGetValue(type.Index, out var existingRel))
                        {
                            rel = existingRel;
                        }
                        else
                        {
                            if (!usedRelPaths.Add(rel))
                            {
                                var dirPart = Path.GetDirectoryName(rel) ?? "-";
                                var stem = Path.GetFileName(rel);
                                var hash = ExportIdentifierSanitizer.ShortHash(type.FullName);
                                rel = Path.Combine(dirPart, $"{stem}_{hash}");
                                var n = 2;
                                while (!usedRelPaths.Add(rel)) rel = Path.Combine(dirPart, $"{stem}_{hash}_{n++}");
                            }
                            usedRelByType[type.Index] = rel;
                        }
                    }
                }
                var tIo = ExportProfiler.Start();
                if (cs.Contains(ProjectFileWriter.UnscopedRefUsage, StringComparison.Ordinal)) Volatile.Write(ref usesUnscopedRef, true);
                if (cs.Contains(ProjectFileWriter.CorlibPolyfillsUsage, StringComparison.Ordinal)) Volatile.Write(ref usesCorlibPolyfills, true);
                File.WriteAllText(Path.Combine(csDir, rel + ".cs"), cs);
                if (il.Length > 0) File.WriteAllText(Path.Combine(ilDir, rel + ".il"), il);
                ExportProfiler.RecordFileWrite(tIo);
            }, ct, maxDecompileDegree);
            timer.Add("decompile+write", decompileWatch.Elapsed);
            if (!substituted)
            {
                try
                {
                    var tRefs = ExportProfiler.Start();
                    var refs = ProjectReferences.Materialize(ws, asm, refsDir, sharedBcl, materializedRefs);
                    var links = projectLinks ?? ExportProjectGraph.Links.None;
                    ProjectFileWriter.Write(dir, asm.Name, DropProjectReferencedStubs(refs, links),
                        usesUnscopedRef && NeedsUnscopedRefDefinition(ws),
                        links.ProjectReferencePaths, links.InternalsVisibleTo, ws.Decompiler.LanguageVersion, usesCorlibPolyfills);
                    ExportProfiler.RecordProjectRefs(tRefs);
                }
                catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
                {
                    ws.Sink.Warn(DiagnosticCategory.Extraction, DiagnosticCodes.ExtractionEntryFailed, $"Project file for {asm.Name}: {ex.Message}", new() { AssemblyName = asm.Name }, ex);
                }
            }
        }
        if (!substituted) ws.Sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExportCompleted, $"{asm.Name}: {timer}", new() { AssemblyName = asm.Name });
        return new ExportedAssembly(asm.Name, substituted, asm.TypeCount, lifted, stubPath, csDir, cppPath);
    }
}
