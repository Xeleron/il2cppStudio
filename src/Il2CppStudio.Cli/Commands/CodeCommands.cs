using System.CommandLine;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// <c>load &lt;folder&gt; [--export-all &lt;dir&gt;] [--substitute-bcl] [--no-il] [--assembly NAME]</c> and
/// <c>inspect &lt;folder&gt; --type T [--method M] --view cpp|il|csharp|all</c>.
/// </summary>
internal static class CodeCommands
{
    public static Command Load(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder (containing GameAssembly.dll and *_Data)." };
        var exportAll = new Option<string?>("--export-all") { Description = "Export C#, IL, C++ headers, stub DLLs and artifacts to this directory." };
        var bcl = new Option<bool>("--substitute-bcl") { Description = "Substitute BCL (Clean/Fast): use pristine reference assemblies for System.*/Microsoft.*/mscorlib." };
        var bclDir = new Option<string?>("--bcl-dir") { Description = "Folder with BCL reference assemblies (overrides auto-detection)." };
        var noIl = new Option<bool>("--no-il") { Description = "Skip per-type IL listings in the export." };
        var exportScripts = new Option<bool>("--export-scripts") { Description = "Also generate ida_il2cpp.py, ghidra_il2cpp.py, il2cpp.h, script.json, and stringliteral.json." };
        var exportHeader = new Option<string?>("--export-header") { Description = "Write a topologically sorted il2cpp.h C header to this path." };
        var only = new Option<string[]>("--assembly") { Description = "Restrict export to these assemblies (repeatable).", AllowMultipleArgumentsPerToken = true };
        var withRefs = new Option<bool>("--with-references") { Description = "With --assembly: also export every assembly they reference (transitively), like the GUI's 'Export Assembly + References'." };
        var keyset = new Option<string?>("--keyset") { Description = "Path to Switch prod.keys / dev.keys for encrypted .nsp packages." };
        var passcode = new Option<string?>("--passcode") { Description = "64-hex EKPFS key or 32-char passcode for encrypted PS4 .pkg files." };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder (force pure native lifting)." };
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };
        var binOv = BinaryOverrideOptions.Create();
        var checkpoint = new Option<bool>("--checkpoint") { Description = "With --export-all: write a per-assembly checkpoint manifest + census fragments." };
        var resume = new Option<bool>("--resume") { Description = "With --export-all: skip assemblies whose checkpoint fingerprint and tree hash verify." };
        var diffSplit = new Option<bool>("--diff-split") { Description = "With --export-all: also write the diff-friendly split under diff/." };
        var interop = new Option<bool>("--interop") { Description = "With --export-all: also write script.json, static-fields.json and headers/." };
        var signatures = new Option<string?>("--signatures") { Description = "User-generated helper signature library (generate-signatures output)." };
        var signaturesClosest = new Option<bool>("--signatures-closest") { Description = "Explicit closest-Unity-version signature fallback (stated, never silent)." };
        var csharp = new Option<string?>("--csharp") { Description = $"Target C# language version ({CSharpLanguageVersions.SupportedValuesText}). Default: derived from the game Unity version." };
        var sanitizeNames = new Option<bool>("--sanitize-names") { Description = "With --export-all: rewrite illegal/obfuscated C# identifiers deterministically in exported source and emit name-map.tsv." };

        var cmd = new Command("load", "Load a game folder, report the workspace and optionally export everything.") { path, exportAll, bcl, bclDir, noIl, exportScripts, exportHeader, only, withRefs, keyset, passcode, noBackup, xorKey, checkpoint, resume, diffSplit, interop, signatures, signaturesClosest, csharp, sanitizeNames };
        binOv.AddTo(cmd);
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            if (!binOv.TryParse(pr, out var isDump, out var imgBase, out var arch, out var codeReg, out var metaReg, out var parseErr))
            { Console.Error.WriteLine(parseErr); return 2; }
            ICSharpCode.Decompiler.CSharp.LanguageVersion? langVersion = null;
            if (pr.GetValue(csharp) is { Length: > 0 } csRaw
                && CSharpLanguageVersions.TryParse(csRaw, out var parsedLang))
                langVersion = parsedLang;
            else if (pr.GetValue(csharp) is { Length: > 0 } badRaw)
            { Console.Error.WriteLine($"Invalid --csharp value '{badRaw}'. Supported: {CSharpLanguageVersions.SupportedValuesText}."); return 2; }
            // An export is a compile-only reconstruction: IL inlines private/protected accesses that no faithful
            // C# declaration can express, so widen exactly those members when a project is generated.
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, pr.GetValue(bcl), pr.GetValue(bclDir), pr.GetValue(keyset), pr.GetValue(passcode), !pr.GetValue(noBackup), pr.GetValue(xorKey), relaxInlinedAccess: pr.GetValue(exportAll) is not null,
                isMemoryDump: isDump, imageBaseOverride: imgBase, archOverride: arch, codeRegVa: codeReg, metaRegVa: metaReg,
                signaturesPath: pr.GetValue(signatures), signaturesClosest: pr.GetValue(signaturesClosest),
                csharpLanguageVersion: langVersion);
            WorkspaceSetup.Attach(ws);
            var s = ws.Model.Statistics;
            if (!pr.GetValue(json))
            {
                var styled = CliStyle.IsEnabled(false);
                Console.WriteLine(CliStyle.Header(ws.ModeLabel, styled));
                Console.WriteLine($"Unity {CliStyle.Accent(ws.Environment.UnityVersion ?? "?", styled)}  metadata v{ws.Environment.MetadataVersion ?? s.Version}  {s.Assemblies} assemblies, {s.Types:N0} types, {s.Methods:N0} methods");
                Console.WriteLine($"Native code: {(ws.HasNativeCode ? CliStyle.BadgeOk($"{ws.AddressMap!.ResolvedMethodCount:N0} methods + {ws.AddressMap.GenericInstanceCount:N0} generic instances", styled) : CliStyle.BadgeWarn("unavailable", styled))}");
                Console.WriteLine($"Toolchain: {CliStyle.Muted(ws.Toolchain.Display, styled)}");
                Console.WriteLine($"View: {(ws.SubstituteBcl ? "Substitute BCL (Clean/Fast)" : "Pure Native View")}");
            }

            if (pr.GetValue(exportHeader) is { Length: > 0 } headerOutPath)
            {
                var headerRes = Core.CodeGen.Il2CppHeaderGenerator.Generate(ws);
                var headerDir = Path.GetDirectoryName(Path.GetFullPath(headerOutPath));
                if (!string.IsNullOrEmpty(headerDir)) Directory.CreateDirectory(headerDir);
                File.WriteAllText(headerOutPath, headerRes.Content, new System.Text.UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
                if (!pr.GetValue(json))
                    Console.WriteLine($"Exported il2cpp.h ({headerRes.TypeCount:N0} types, {headerRes.StructCount:N0} structs) to {headerOutPath}.");
            }

            if (pr.GetValue(exportAll) is { } outDir)
            {
                var filter = pr.GetValue(only) is { Length: > 0 } names
                    ? (Func<Core.Metadata.AssemblyModel, bool>)(a => names.Any(n => a.Name.Equals(n, StringComparison.OrdinalIgnoreCase) || a.ImageName.Equals(n, StringComparison.OrdinalIgnoreCase)))
                    : null;
                if (filter is not null && pr.GetValue(withRefs))
                    filter = AssemblyClosure.Filter(ws.Model.Assemblies.Where(filter).SelectMany(a => AssemblyClosure.Of(ws.Model, a)).ToList());
                var summary = ExportService.ExportAll(ws, outDir, !pr.GetValue(noIl), filter,
                    new Progress<string>(m => Console.Error.WriteLine(m)), includeScripts: pr.GetValue(exportScripts),
                    options: new ExportOptions
                    {
                        Checkpoint = pr.GetValue(checkpoint),
                        Resume = pr.GetValue(resume),
                        DiffSplit = pr.GetValue(diffSplit),
                        Interop = pr.GetValue(interop),
                        CSharpLanguageVersion = langVersion,
                        SanitizeNames = pr.GetValue(sanitizeNames),
                    });
                if (pr.GetValue(json)) CliHost.WriteJson(summary, CliHost.JsonContext.ExportSummary);
                else
                {
                    var styled = CliStyle.IsEnabled(false);
                    Console.WriteLine($"{CliStyle.BadgeOk("Exported", styled)} {summary.Assemblies.Count} assemblies to {outDir} in {CliStyle.Accent($"{summary.Elapsed.TotalSeconds:F1}s", styled)}." +
                        (summary.ResumedAssemblies > 0 ? $" ({summary.ResumedAssemblies} resumed from checkpoint)" : ""));
                    if (summary.Cleanliness is { TotalFiles: > 0 } cleanliness)
                    {
                        foreach (var line in cleanliness.FormatSummaryLines())
                            Console.WriteLine(line);
                    }
                    Console.WriteLine(CliStyle.Muted($"Census: {summary.CensusEmptySilent:N0} empty-silent, {summary.CensusRestored:N0} restored, " +
                        $"{summary.CensusPartial:N0} partial, {summary.CensusMarkerOnly:N0} marker-only, {summary.CensusStub:N0} stub, " +
                        $"{summary.CensusLegitEmpty:N0} legit-empty, {summary.CensusIntrinsics:N0} intrinsic call(s). Bundle: census.json", styled));
                }
            }
            else if (pr.GetValue(json)) CliHost.WriteJson(new CliLoadOutput(ws.ModeLabel, CliGameFiles.From(ws.Files), s, ws.Environment, ws.Toolchain), CliHost.JsonContext.CliLoadOutput);
            ShapeCounters.DumpToStderr();
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command Inspect(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path");
        var type = new Option<string>("--type") { Description = "Class name (simple or full).", Required = true };
        var method = new Option<string?>("--method") { Description = "Method name (all overloads are shown)." };
        var view = new Option<string>("--view") { Description = "cpp | il | csharp | all", DefaultValueFactory = _ => "all" };
        view.AcceptOnlyFromAmong("cpp", "il", "csharp", "all");
        var bcl = new Option<bool>("--substitute-bcl") { Description = "Substitute BCL (Clean/Fast)." };
        var keyset = new Option<string?>("--keyset") { Description = "Path to Switch prod.keys / dev.keys for encrypted .nsp packages." };
        var passcode = new Option<string?>("--passcode") { Description = "64-hex EKPFS key or 32-char passcode for encrypted PS4 .pkg files." };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder (force pure native lifting)." };
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };
        var csharp = new Option<string?>("--csharp") { Description = $"Target C# language version ({CSharpLanguageVersions.SupportedValuesText}). Default: derived from the game Unity version." };
        var binOv = BinaryOverrideOptions.Create();

        var cmd = new Command("inspect", "Show the C/C++, IL and/or C# view of a class or method.") { path, type, method, view, bcl, keyset, passcode, noBackup, xorKey, csharp };
        binOv.AddTo(cmd);
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            if (!binOv.TryParse(pr, out var isDump, out var imgBase, out var arch, out var codeReg, out var metaReg, out var parseErr))
            { Console.Error.WriteLine(parseErr); return 2; }
            ICSharpCode.Decompiler.CSharp.LanguageVersion? langVersion = null;
            if (pr.GetValue(csharp) is { Length: > 0 } csRaw
                && CSharpLanguageVersions.TryParse(csRaw, out var parsedLang))
                langVersion = parsedLang;
            else if (pr.GetValue(csharp) is { Length: > 0 } badRaw)
            { Console.Error.WriteLine($"Invalid --csharp value '{badRaw}'. Supported: {CSharpLanguageVersions.SupportedValuesText}."); return 2; }
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, pr.GetValue(bcl), switchKeysetPath: pr.GetValue(keyset), ps4Passcode: pr.GetValue(passcode), useBuildBackup: !pr.GetValue(noBackup), metadataXorKey: pr.GetValue(xorKey),
                isMemoryDump: isDump, imageBaseOverride: imgBase, archOverride: arch, codeRegVa: codeReg, metaRegVa: metaReg,
                csharpLanguageVersion: langVersion);
            WorkspaceSetup.Attach(ws);
            if (!CliHost.TryResolve(ws, pr.GetValue(type)!, pr.GetValue(method), out var t, out var methods)) return 2;

            var views = pr.GetValue(view) switch
            {
                "cpp" => new[] { CodeView.Cpp },
                "il" => [CodeView.Il],
                "csharp" => [CodeView.CSharp],
                _ => [CodeView.Cpp, CodeView.Il, CodeView.CSharp],
            };
            var targets = methods.Count == 0 ? [null] : methods.Cast<Core.Metadata.MethodModel?>().ToList();
            var results = new List<CliInspectEntry>();
            foreach (var m in targets)
                foreach (var v in views)
                {
                    var text = ws.Render(t, m, v);
                    if (pr.GetValue(json)) { results.Add(new CliInspectEntry(t.FullName, m?.DisplaySignature, m is null ? 0 : ws.GetMethodRva(m), v.ToString(), text)); continue; }
                    Console.WriteLine($"==================== {v} :: {t.FullName}{(m is null ? "" : "::" + m.DisplaySignature)}{(m is not null && ws.GetMethodRva(m) is var rva and > 0 ? $"  (RVA 0x{rva:X})" : "")}");
                    Console.WriteLine(text);
                }
            if (pr.GetValue(json)) CliHost.WriteJson(results, CliHost.JsonContext.ListCliInspectEntry);
            ShapeCounters.DumpToStderr();
            return 0;
        }));
        return cmd;
    }

    /// <summary>
    /// <c>census &lt;folder&gt; [--out &lt;dir&gt;] [--assembly NAME] [--substitute-bcl]</c>:
    /// lift the selected assemblies and report the census bundle (category counts with
    /// empty-silent as headline, intrinsic counts by kind, per-method reason codes and
    /// provenance ledgers). With <c>--out</c>, census.json + census-summary.txt are written
    /// there; with <c>--json</c> the bundle goes to stdout.
    /// </summary>
    public static Command Census(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder (containing GameAssembly.dll and *_Data)." };
        var outDir = new Option<string?>("--out") { Description = "Write census.json and census-summary.txt to this directory." };
        var only = new Option<string[]>("--assembly") { Description = "Restrict census to these assemblies (repeatable).", AllowMultipleArgumentsPerToken = true };
        var bcl = new Option<bool>("--substitute-bcl") { Description = "Substitute BCL (Clean/Fast): substituted assemblies census as legit-empty." };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder (force pure native lifting)." };
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };
        var signatures = new Option<string?>("--signatures") { Description = "User-generated helper signature library (generate-signatures output)." };
        var signaturesClosest = new Option<bool>("--signatures-closest") { Description = "Explicit closest-Unity-version signature fallback (stated, never silent)." };
        var checkpoint = new Option<bool>("--checkpoint") { Description = "With --out: census in bounded per-chunk fragments under _census-checkpoint/ (resumable whole-game census)." };
        var resume = new Option<bool>("--resume") { Description = "With --checkpoint: skip chunks whose fingerprint and fragment hash verify." };
        var chunkMethods = new Option<int>("--chunk-methods") { Description = "Checkpoint chunk method budget (default 5000).", DefaultValueFactory = _ => CensusCheckpoint.DefaultChunkMethodBudget };

        var cmd = new Command("census", "Lift and census reconstruction residue: empty-silent headline, categories, intrinsics, provenance ledger.")
            { path, outDir, only, bcl, noBackup, xorKey, signatures, signaturesClosest, checkpoint, resume, chunkMethods };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, pr.GetValue(bcl),
                useBuildBackup: !pr.GetValue(noBackup), metadataXorKey: pr.GetValue(xorKey),
                signaturesPath: pr.GetValue(signatures), signaturesClosest: pr.GetValue(signaturesClosest));
            WorkspaceSetup.Attach(ws);
            var filter = pr.GetValue(only) is { Length: > 0 } names
                ? (Func<Core.Metadata.AssemblyModel, bool>)(a => names.Any(n =>
                    a.Name.Equals(n, StringComparison.OrdinalIgnoreCase)
                    || a.ImageName.Equals(n, StringComparison.OrdinalIgnoreCase)))
                : null;
            CensusReport census;
            if (pr.GetValue(checkpoint) || pr.GetValue(resume))
            {
                if (pr.GetValue(outDir) is not { } checkpointDir)
                {
                    Console.Error.WriteLine("census --checkpoint requires --out <dir> for the chunk fragments.");
                    return 2;
                }
                var result = CensusCheckpoint.Build(ws, checkpointDir, filter,
                    resume: pr.GetValue(resume),
                    chunkMethodBudget: pr.GetValue(chunkMethods),
                    progress: new Progress<string>(m => Console.Error.WriteLine(m)));
                census = result.Report;
                Console.Error.WriteLine(
                    $"Census checkpoint: {result.Chunks} chunks, {result.ResumedChunks} resumed, {result.Methods:N0} methods.");
            }
            else
            {
                census = WorkspaceCensus.Build(ws, filter, ensureLifted: true);
            }
            if (pr.GetValue(outDir) is { } dir)
            {
                Directory.CreateDirectory(dir);
                WorkspaceSerializer.WriteJson(Path.Combine(dir, "census.json"), census,
                    WorkspaceSerializer.JsonContext.CensusReport);
                File.WriteAllText(Path.Combine(dir, "census-summary.txt"), census.SummaryText());
            }
            if (pr.GetValue(json)) CliHost.WriteJson(census, CliHost.JsonContext.CensusReport);
            else Console.Write(census.SummaryText());
            ShapeCounters.DumpToStderr();
            Core.Evidence.EvidenceShadow.DumpToStderr();
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    /// <summary>
    /// <c>census-gate [--baseline &lt;file&gt;] [--update-baseline]</c>: the synthetic-corpus
    /// exit gate — census ratchet against the checked-in baseline, compile check with
    /// syntax/binding separation, and a determinism double-run. Exit code 1 on any violation.
    /// <c>--update-baseline</c> rewrites the baseline from the current corpus (deliberate
    /// ratchet moves only; see the census bundle).
    /// </summary>
    public static Command CensusGateCommand(Option<bool> verbose, Option<bool> json)
    {
        var baseline = new Option<string?>("--baseline")
            { Description = "Baseline file (default: tests/corpus/census-baseline.json, searched upward from the working directory)." };
        var update = new Option<bool>("--update-baseline")
            { Description = "Rewrite the baseline from the current synthetic corpus instead of checking against it." };

        var cmd = new Command("census-gate",
            "Synthetic-corpus gate: census ratchet + compile check + determinism double-run.")
            { baseline, update };
        cmd.SetAction(pr =>
        {
            var baselinePath = pr.GetValue(baseline) ?? FindBaseline()
                ?? (pr.GetValue(update)
                    ? Path.Combine(Directory.GetCurrentDirectory(), "tests", "corpus", "census-baseline.json")
                    : null);
            if (baselinePath is null)
            {
                Console.Error.WriteLine("census-gate: baseline not found; pass --baseline <file>.");
                return 2;
            }
            if (pr.GetValue(update))
            {
                Directory.CreateDirectory(Path.GetDirectoryName(Path.GetFullPath(baselinePath))!);
                CensusGate.WriteBaseline(baselinePath, CensusBaseline.FromReport(SyntheticCorpus.BuildReport()));
                Console.WriteLine($"Baseline written: {baselinePath}");
            }
            var result = CensusGate.Run(CensusGate.ReadBaseline(baselinePath));
            if (pr.GetValue(json)) CliHost.WriteJson(result.Report, CliHost.JsonContext.CensusReport);
            else Console.Write(result.SummaryText());
            return result.Passed ? 0 : 1;
        });
        return cmd;
    }

    /// <summary>
    /// <c>dll-census &lt;path&gt;</c>: census rebuilt/stub assemblies (one DLL or a
    /// directory of them) — real vs empty vs throw-only placeholder bodies and
    /// remaining native-intrinsic calls. Metadata parse only; see
    /// RebuiltAssemblyCensus for the honest limits.
    /// </summary>
    public static Command DllCensus(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("path") { Description = "A .dll file or a directory containing rebuilt assemblies." };
        var censusJson = new Option<string?>("--census") { Description = "census.json bundle to reconcile against the DLL (single .dll path only): category x DLL-class matrix joined by metadata token." };
        var cmd = new Command("dll-census", "Census rebuilt/stub DLL bodies: real, empty, gap, throw-only, trivial, intrinsic calls.") { path, censusJson };
        cmd.SetAction(pr =>
        {
            var census = RebuiltAssemblyCensus.Build(pr.GetValue(path)!);
            Console.Write(census.SummaryText());
            if (pr.GetValue(censusJson) is { } censusPath)
            {
                var report = System.Text.Json.JsonSerializer.Deserialize(
                    File.ReadAllText(censusPath), WorkspaceSerializer.JsonContext.CensusReport)
                    ?? throw new InvalidOperationException($"Could not read census bundle: {censusPath}");
                var module = AsmResolver.DotNet.ModuleDefinition.FromFile(pr.GetValue(path)!);
                Console.Write(RebuiltAssemblyCensus.Reconcile(report, module).SummaryText());
            }
            return census.ParseFailed > 0 ? 1 : 0;
        });
        return cmd;
    }

    private static string? FindBaseline()
    {
        var dir = new DirectoryInfo(Directory.GetCurrentDirectory());
        while (dir is not null)
        {
            var candidate = Path.Combine(dir.FullName, "tests", "corpus", "census-baseline.json");
            if (File.Exists(candidate)) return candidate;
            dir = dir.Parent;
        }
        return null;
    }
}
