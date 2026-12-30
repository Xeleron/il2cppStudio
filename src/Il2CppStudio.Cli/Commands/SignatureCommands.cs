using System.CommandLine;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// Inventory and signature verbs: <c>info</c> (inventory + Unity/metadata version +
/// signature-library keying + protected-metadata status), <c>decompile</c>
/// (export C#/IL/DLL for an assembly or the whole game), and the legit
/// signature workflow <c>generate-signatures</c> / <c>use-signatures</c>
/// <c>dump</c> is an alias of <c>decls</c>.
/// </summary>
internal static class SignatureCommands
{
    private static Option<string?> SignaturesOption() => new("--signatures")
    {
        Description = "User-generated helper signature library (generate-signatures output).",
    };

    private static Option<bool> ClosestOption() => new("--signatures-closest")
    {
        Description = "Explicit fallback: apply the closest library Unity version when none match exactly (stated in output, never silent).",
    };

    public static Command Info(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder (containing GameAssembly.dll and *_Data)." };
        var signatures = SignaturesOption();
        var closest = ClosestOption();
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };
        var cmd = new Command("info",
            "Inventory, exact Unity/metadata version, signature-library keying (closest fallback stated), protected-metadata status.")
            { path, signatures, closest, xorKey };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            try
            {
                using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                    metadataXorKey: pr.GetValue(xorKey),
                    signaturesPath: pr.GetValue(signatures), signaturesClosest: pr.GetValue(closest));
                WorkspaceSetup.Attach(ws);
                var s = ws.Model.Statistics;
                var styled = CliStyle.IsEnabled(pr.GetValue(json));
                Console.WriteLine(CliStyle.Header(ws.ModeLabel, styled));
                Console.WriteLine($"Unity {CliStyle.Accent(ws.Environment.UnityVersion ?? "unknown", styled)} {CliStyle.Muted($"({ws.Environment.UnityVersionSource ?? "no source"})", styled)}  " +
                    $"metadata v{ws.Environment.MetadataVersion ?? s.Version}  {s.Assemblies} assemblies, {s.Types:N0} types, {s.Methods:N0} methods");
                Console.WriteLine($"Binary: {ws.Binary?.Format} {ws.Binary?.Architecture}  native methods: " +
                    $"{(ws.HasNativeCode ? CliStyle.BadgeOk($"{ws.AddressMap!.ResolvedMethodCount:N0} resolved", styled) : CliStyle.BadgeWarn("unavailable", styled))}");
                Console.WriteLine(CliStyle.Muted(ws.SignatureLibraryStatus?.Describe()
                    ?? "signature library: none supplied; role discovery only " +
                       "(generate one from this binary with generate-signatures; no bundled third-party data)", styled));
                if (ws.RuntimeHelpers is { } map)
                {
                    var discovery = map.Discovery.Values;
                    Console.WriteLine($"Helpers: {discovery.Count(d => d.Status == HelperDiscoveryStatus.Identified)} identified, " +
                        $"{discovery.Count(d => d.Status == HelperDiscoveryStatus.Ambiguous)} ambiguous, " +
                        $"{discovery.Count(d => d.Status == HelperDiscoveryStatus.InsufficientEvidence)} insufficient-evidence" +
                        (pr.GetValue(signatures) is not null
                            ? $"; signatures identified {map.SignatureIdentified}, ambiguous {map.SignatureAmbiguous}, no match {map.SignatureNoMatch}"
                            : ""));
                }
                if (ws.Files.MetadataPath is { } metadataPath && File.Exists(metadataPath))
                {
                    using var fs = File.OpenRead(metadataPath);
                    var head = new byte[Math.Min(1024, fs.Length)];
                    _ = fs.Read(head, 0, head.Length);
                    Console.WriteLine(ProtectedMetadata.Assess(head, fs.Length).Describe());
                }
                return sink.HasErrors ? 1 : 0;
            }
            catch (MetadataLoadException ex)
            {
                // Detect/explain/stop: protected or unreadable metadata gets a
                // stated reason and next step, not a stack trace or a fake model.
                Console.Error.WriteLine($"info: cannot load metadata: {ex.Message}");
                var files = GameFolderLocator.Locate(pr.GetValue(path)!, sink);
                if (files.MetadataPath is { } metadataPath && File.Exists(metadataPath))
                {
                    using var fs = File.OpenRead(metadataPath);
                    var head = new byte[Math.Min(1024, fs.Length)];
                    _ = fs.Read(head, 0, head.Length);
                    Console.Error.WriteLine(ProtectedMetadata.Assess(head, fs.Length).Describe());
                }
                files.Archive?.Dispose();
                return 2;
            }
        }));
        return cmd;
    }

    public static Command Decompile(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder (containing GameAssembly.dll and *_Data)." };
        var output = new Option<string>("--out", "-o") { Description = "Output directory.", Required = true };
        var only = new Option<string[]>("--assembly")
            { Description = "Restrict decompile to these assemblies (repeatable).", AllowMultipleArgumentsPerToken = true };
        var checkpoint = new Option<bool>("--checkpoint") { Description = "Write a per-assembly checkpoint manifest + census fragments (resumable)." };
        var resume = new Option<bool>("--resume") { Description = "Skip assemblies whose checkpoint fingerprint and tree hash verify." };
        var signatures = SignaturesOption();
        var closest = ClosestOption();
        var csharp = new Option<string?>("--csharp") { Description = $"Target C# language version ({CSharpLanguageVersions.SupportedValuesText}). Default: derived from the game Unity version." };
        var sanitizeNames = new Option<bool>("--sanitize-names") { Description = "Rewrite illegal/obfuscated C# identifiers deterministically in exported source and emit name-map.tsv." };
        var cmd = new Command("decompile",
            "Decompile to C# + IL + stub DLLs with census bundle (alias of load --export-all; --checkpoint/--resume for whole-game).")
            { path, output, only, checkpoint, resume, signatures, closest, csharp, sanitizeNames };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            ICSharpCode.Decompiler.CSharp.LanguageVersion? langVersion = null;
            if (pr.GetValue(csharp) is { Length: > 0 } csRaw
                && CSharpLanguageVersions.TryParse(csRaw, out var parsedLang))
                langVersion = parsedLang;
            else if (pr.GetValue(csharp) is { Length: > 0 } badRaw)
            { Console.Error.WriteLine($"Invalid --csharp value '{badRaw}'. Supported: {CSharpLanguageVersions.SupportedValuesText}."); return 2; }
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: false,
                relaxInlinedAccess: true,
                signaturesPath: pr.GetValue(signatures), signaturesClosest: pr.GetValue(closest),
                csharpLanguageVersion: langVersion);
            WorkspaceSetup.Attach(ws);
            var filter = pr.GetValue(only) is { Length: > 0 } names
                ? (Func<AssemblyModel, bool>)(a => names.Any(n =>
                    a.Name.Equals(n, StringComparison.OrdinalIgnoreCase)
                    || a.ImageName.Equals(n, StringComparison.OrdinalIgnoreCase)))
                : null;
            var summary = ExportService.ExportAll(ws, pr.GetValue(output)!, includeIl: true, filter,
                new Progress<string>(m => Console.Error.WriteLine(m)),
                options: new ExportOptions
                {
                    Checkpoint = pr.GetValue(checkpoint),
                    Resume = pr.GetValue(resume),
                    CSharpLanguageVersion = langVersion,
                    SanitizeNames = pr.GetValue(sanitizeNames),
                });
            if (pr.GetValue(json)) CliHost.WriteJson(summary, CliHost.JsonContext.ExportSummary);
            else
            {
                Console.WriteLine($"Decompiled {summary.Assemblies.Count} assemblies to {pr.GetValue(output)} in {summary.Elapsed.TotalSeconds:F1}s." +
                    (summary.ResumedAssemblies > 0 ? $" ({summary.ResumedAssemblies} resumed from checkpoint)" : ""));
                Console.WriteLine($"Census: {summary.CensusEmptySilent:N0} empty-silent, {summary.CensusRestored:N0} restored, " +
                    $"{summary.CensusPartial:N0} partial, {summary.CensusMarkerOnly:N0} marker-only, {summary.CensusStub:N0} stub, " +
                    $"{summary.CensusLegitEmpty:N0} legit-empty, {summary.CensusIntrinsics:N0} intrinsic call(s). Bundle: census.json");
            }
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command GenerateSignatures(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path")
            { Description = "Game folder whose proven helpers become signatures (a binary you own/supplied)." };
        var output = new Option<string>("--out", "-o")
            { Description = "Library file to write (your local data; do not commit sample-derived libraries).", Required = true };
        var holdout = new Option<int>("--holdout-modulus")
        {
            Description = "Hold out 1 in N proven targets (deterministic split by target) for validation; 0 = use all.",
            DefaultValueFactory = _ => 5,
        };
        var cmd = new Command("generate-signatures",
            "Generate a version/architecture-keyed helper signature library from helpers proven by role discovery in this binary, with held-out validation.")
            { path, output, holdout };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true);
            WorkspaceSetup.Attach(ws);
            if (ws.RuntimeHelpers is not { } map || ws.Disassembler is null)
            {
                Console.Error.WriteLine("generate-signatures: no native code / helper discovery available.");
                return 2;
            }
            var unityVersion = ws.Environment.UnityVersion ?? "unknown";
            var generation = HelperSignatureLibrary.GenerateFromProven(
                map, ws.Disassembler, unityVersion, ws.SignatureArchitecture,
                pr.GetValue(holdout));
            File.WriteAllText(pr.GetValue(output)!, generation.Library.Serialize() + "\n");
            Console.WriteLine($"Signatures: {generation.Entries} entries from {generation.ProvenTargets} proven targets " +
                $"(Unity {unityVersion} / {ws.SignatureArchitecture}), {generation.SkippedEmptyOrTruncated} skipped (empty/truncated)");
            if (generation.HeldOutTargets > 0)
                Console.WriteLine($"Held-out validation ({generation.HeldOutTargets} targets excluded from generation): " +
                    $"{generation.HeldOutMatchedCorrect} matched correct, {generation.HeldOutAmbiguous} ambiguous (declined), " +
                    $"{generation.HeldOutNoMatch} no match, {generation.HeldOutWrongRole} wrong role" +
                    (generation.HeldOutWrongRolePairs.Count > 0
                        ? $" ({string.Join(", ", generation.HeldOutWrongRolePairs)})"
                        : ""));
            Console.WriteLine($"Wrote {pr.GetValue(output)} — generated from your binary; keep it local, " +
                "do not commit libraries derived from a proprietary sample.");
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }

    public static Command UseSignatures(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder to census with the signature library applied." };
        var signatures = new Option<string>("--signatures")
            { Description = "User-generated helper signature library (generate-signatures output).", Required = true };
        var closest = ClosestOption();
        var only = new Option<string[]>("--assembly")
            { Description = "Restrict census to these assemblies (repeatable).", AllowMultipleArgumentsPerToken = true };
        var cmd = new Command("use-signatures",
            "Apply a user-generated signature library to unknown helper targets and census the result (ambiguity declines).")
            { path, signatures, closest, only };
        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: false,
                signaturesPath: pr.GetValue(signatures), signaturesClosest: pr.GetValue(closest));
            WorkspaceSetup.Attach(ws);
            if (ws.RuntimeHelpers is { } map)
                Console.WriteLine($"Signatures applied: {map.SignatureIdentified} identified" +
                    (map.SignatureIdentifiedByRole.Count > 0
                        ? $" ({string.Join(", ", map.SignatureIdentifiedByRole.OrderBy(kv => kv.Key).Select(kv => $"{kv.Key}x{kv.Value}"))})"
                        : "") +
                    $", {map.SignatureAmbiguous} ambiguous (declined), {map.SignatureNoMatch} no match");
            var filter = pr.GetValue(only) is { Length: > 0 } names
                ? (Func<AssemblyModel, bool>)(a => names.Any(n =>
                    a.Name.Equals(n, StringComparison.OrdinalIgnoreCase)
                    || a.ImageName.Equals(n, StringComparison.OrdinalIgnoreCase)))
                : null;
            var census = WorkspaceCensus.Build(ws, filter, ensureLifted: true);
            if (pr.GetValue(json)) CliHost.WriteJson(census, CliHost.JsonContext.CensusReport);
            else Console.Write(census.SummaryText());
            return sink.HasErrors ? 1 : 0;
        }));
        return cmd;
    }
}
