using System.CommandLine;
using System.Text.Json;
using Il2CppStudio.Core.Plugins;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// Export-adjacent verbs: <c>validate</c> (compile gate over an exported tree),
/// <c>decls</c> (fast declaration dump), <c>interop</c> (script.json/headers/static
/// fields/name map), <c>diff-split</c>, <c>evidence-cards</c>, <c>formats</c>,
/// <c>processors</c> and <c>apply</c> (controlled write).
/// </summary>
internal static class ExportCommands
{
    public static Command Validate(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("export-dir") { Description = "Exported C# tree to validate." };
        var strict = new Option<bool>("--strict")
            { Description = "Fail on binding errors and any fallback marker, not just syntax errors." };
        var references = new Option<string[]>("--reference")
            { Description = "Reference DLL or directory of DLLs (repeatable). Default: _references/ in the tree; SDK refs only when that set has no corlib.", AllowMultipleArgumentsPerToken = true };
        var cmd = new Command("validate",
            "Compile-check an exported C# tree: syntax and binding errors separated, fallback markers counted.")
            { path, strict, references };
        cmd.SetAction(pr =>
        {
            var refs = pr.GetValue(references) is { Length: > 0 } r ? r : null;
            var result = CompileGate.ValidateDirectory(pr.GetValue(path)!, refs);
            if (pr.GetValue(json))
                CliHost.WriteJson(result, WorkspaceSerializer.JsonContext.ValidateResult);
            else
            {
                Console.WriteLine($"Files: {result.Files}  references: {result.ReferencesUsed}  source lines: {result.SourceLines:N0}" +
                    (result.DroppedDuplicateReferences.Count > 0
                        ? $"  dropped duplicate references: {string.Join(", ", result.DroppedDuplicateReferences)}"
                        : ""));
                Console.WriteLine($"Syntax errors: {result.SyntaxErrors}  binding errors: {result.BindingErrors}" +
                    (result.ErrorsByCode.Count > 0
                        ? $" ({string.Join(", ", result.ErrorsByCode.Select(kv => $"{kv.Key} {kv.Value}"))})"
                        : ""));
                Console.WriteLine($"Fallback markers: {result.FallbackMarkers}  throw-null bodies: {result.ThrowNullBodies}");
                foreach (var diagnostic in result.Diagnostics.Take(20))
                    Console.WriteLine($"  {diagnostic}");
                if (result.Note is not null) Console.WriteLine($"Note: {result.Note}");
                Console.WriteLine(pr.GetValue(strict)
                    ? result.StrictPassed ? "VALIDATE STRICT: PASS" : "VALIDATE STRICT: FAIL"
                    : result.Passed ? "VALIDATE: PASS (syntax clean)" : "VALIDATE: FAIL");
            }
            return pr.GetValue(strict) ? result.StrictPassed ? 0 : 1 : result.Passed ? 0 : 1;
        });
        return cmd;
    }

    public static Command Decls(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path");
        var output = new Option<string>("--out", "-o") { Description = "Output directory.", Required = true };
        var only = new Option<string[]>("--assembly")
            { Description = "Restrict to these assemblies (repeatable).", AllowMultipleArgumentsPerToken = true };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder." };
        var cmd = new Command("decls",
            "Fast declaration-only dump (signatures, offsets, RVAs; no lifting or decompilation). Alias: dump.")
            { path, output, only, noBackup };
        cmd.Aliases.Add("dump");
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            // No WorkspaceSetup.Attach: decls need metadata + registration only, so helper
            // discovery and lifter setup are skipped entirely. That is the speed.
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                useBuildBackup: !pr.GetValue(noBackup));
            var summary = InteropExport.ExportDecls(ws, pr.GetValue(output)!, AssemblyFilter(pr.GetValue(only)));
            if (pr.GetValue(json)) CliHost.WriteJson(summary, WorkspaceSerializer.JsonContext.DeclsSummary);
            else Console.WriteLine(
                $"Decls: {summary.Assemblies} assemblies, {summary.Types:N0} types, {summary.Methods:N0} methods -> {summary.OutputDirectory}");
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command Interop(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path");
        var output = new Option<string>("--out", "-o") { Description = "Output directory.", Required = true };
        var only = new Option<string[]>("--assembly")
            { Description = "Restrict to these assemblies (repeatable).", AllowMultipleArgumentsPerToken = true };
        var noHeaders = new Option<bool>("--no-headers") { Description = "Skip per-assembly C++ headers." };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder." };
        var cmd = new Command("interop",
            "RE interop export: script.json, static-fields.json, C++ headers, name-map.json.")
            { path, output, only, noHeaders, noBackup };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                useBuildBackup: !pr.GetValue(noBackup));
            var summary = InteropExport.ExportInterop(ws, pr.GetValue(output)!,
                AssemblyFilter(pr.GetValue(only)), includeHeaders: !pr.GetValue(noHeaders));
            if (pr.GetValue(json)) CliHost.WriteJson(summary, WorkspaceSerializer.JsonContext.InteropSummary);
            else Console.WriteLine(
                $"Interop: {summary.Assemblies} assemblies, {summary.Types:N0} types, {summary.Methods:N0} methods, " +
                $"{summary.StaticFields:N0} static fields, {summary.Headers} headers -> {summary.OutputDirectory}");
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command DiffSplit(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("export-dir");
        var output = new Option<string>("--out", "-o") { Description = "Output directory.", Required = true };
        var cmd = new Command("diff-split",
            "Diff-friendly per-type C# split of an export (token/RVA comments stripped, LF).")
            { path, output };
        cmd.SetAction(pr =>
        {
            var files = InteropExport.ExportDiffSplit(pr.GetValue(path)!, pr.GetValue(output)!);
            Console.WriteLine($"Diff split: {files} files -> {pr.GetValue(output)}");
            return 0;
        });
        return cmd;
    }

    public static Command EvidenceCardsCommand(Option<bool> verbose, Option<bool> json)
    {
        var censusPath = new Argument<string>("census-json") { Description = "census.json from an export or census run." };
        var limit = new Option<int>("--limit") { Description = "Maximum cards (default 100, hard cap 500).", DefaultValueFactory = _ => 100 };
        var markdown = new Option<bool>("--markdown") { Description = "Render Markdown instead of JSON." };
        var cmd = new Command("evidence-cards",
            "Bounded per-method residue evidence cards from a census bundle.")
            { censusPath, limit, markdown };
        cmd.SetAction(pr =>
        {
            var census = JsonSerializer.Deserialize(File.ReadAllText(pr.GetValue(censusPath)!),
                WorkspaceSerializer.JsonContext.CensusReport)
                ?? throw new InvalidOperationException("Could not read census bundle.");
            var cards = EvidenceCards.FromCensus(census, pr.GetValue(limit));
            if (pr.GetValue(markdown)) Console.Write(EvidenceCards.ToMarkdown(cards));
            else CliHost.WriteJson(cards.ToList(), WorkspaceSerializer.JsonContext.ListEvidenceCard);
            return 0;
        });
        return cmd;
    }

    public static Command Formats(Option<bool> verbose, Option<bool> json)
    {
        var cmd = new Command("formats", "List registered output formats.");
        cmd.SetAction(pr =>
        {
            var formats = OutputFormatRegistry.BuiltIns().List().ToList();
            if (pr.GetValue(json)) CliHost.WriteJson(formats, WorkspaceSerializer.JsonContext.ListOutputFormat);
            else foreach (var format in formats)
                Console.WriteLine($"{format.Id,-16} {format.Extension,-6} {format.Description}");
            return 0;
        });
        return cmd;
    }

    public static Command Processors(Option<bool> verbose, Option<bool> json)
    {
        var cmd = new Command("processors", "List registered pipeline processors (built-in; no dynamic plugin loading).");
        cmd.SetAction(pr =>
        {
            var processors = ProcessorRegistry.BuiltIns().List().ToList();
            if (pr.GetValue(json)) CliHost.WriteJson(processors, WorkspaceSerializer.JsonContext.ListProcessor);
            else foreach (var processor in processors)
                Console.WriteLine($"{processor.Stage,-12} {processor.Id,-20} {processor.Description}");
            return 0;
        });
        return cmd;
    }

    public static Command Apply(Option<bool> verbose, Option<bool> json)
    {
        var root = new Argument<string>("root") { Description = "Export tree root the write is confined to." };
        var relative = new Argument<string>("relative-path") { Description = "Path inside the root to write." };
        var contentFile = new Option<string>("--content-file")
            { Description = "File whose text content is written.", Required = true };
        var dryRun = new Option<bool>("--dry-run") { Description = "Report hashes without writing." };
        var overwrite = new Option<bool>("--allow-overwrite")
            { Description = "Allow replacing an existing file (previous content is snapshotted)." };
        var cmd = new Command("apply",
            "Controlled write: confined, capped, refuse-overwrite, snapshot on overwrite, atomic.")
            { root, relative, contentFile, dryRun, overwrite };
        cmd.SetAction(pr =>
        {
            try
            {
                var result = ControlledWrite.Apply(pr.GetValue(root)!, pr.GetValue(relative)!,
                    File.ReadAllText(pr.GetValue(contentFile)!),
                    pr.GetValue(dryRun), pr.GetValue(overwrite));
                if (pr.GetValue(json)) CliHost.WriteJson(result, WorkspaceSerializer.JsonContext.ControlledWriteResult);
                else Console.WriteLine(
                    $"{(result.DryRun ? "dry-run" : result.Written ? "written" : "not written")}: {result.Path} " +
                    $"({result.Bytes} bytes, sha256 {result.AfterSha256}" +
                    $"{(result.SnapshotPath is null ? "" : $", snapshot {result.SnapshotPath}")})");
                return 0;
            }
            catch (InvalidOperationException ex)
            {
                Console.Error.WriteLine(ex.Message);
                return 1;
            }
        });
        return cmd;
    }

    private static Func<Core.Metadata.AssemblyModel, bool>? AssemblyFilter(string[]? names) =>
        names is { Length: > 0 }
            ? a => names.Any(n => a.Name.Equals(n, StringComparison.OrdinalIgnoreCase)
                || a.ImageName.Equals(n, StringComparison.OrdinalIgnoreCase))
            : null;
}
