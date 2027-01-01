using System.CommandLine;
using System.Globalization;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli.Commands;

/// <summary>
/// <c>xrefs &lt;folder&gt; [--callers [Type::Method]] [--field Type::Field] [--string text] [--rva 0x...]</c> and
/// <c>export-scripts &lt;folder&gt; --out &lt;dir&gt; [--ida-only | --ghidra-only]</c>.
/// </summary>
internal static class XrefCommands
{
    public static Command Xrefs(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder or archive." };
        var callers = new Option<string?>("--callers") { Description = "Find callers of a method (Method or Type::Method)." };
        var field = new Option<string?>("--field") { Description = "Find reads/writes/addresses of a field (Field or Type::Field)." };
        var str = new Option<string?>("--string") { Description = "Find methods referencing string literals matching this substring." };
        var type = new Option<string?>("--type") { Description = "Declaring type filter for callers or fields." };
        var method = new Option<string?>("--method") { Description = "Target method name (paired with --type for callers)." };
        var rva = new Option<string?>("--rva") { Description = "Target method RVA in hex (e.g. 0x1FF080) or decimal." };
        var asm = new Option<string?>("--assembly") { Description = "Optional assembly name filter." };
        var limit = new Option<int>("--limit") { Description = "Maximum matches to print.", DefaultValueFactory = _ => 100 };
        var keyset = new Option<string?>("--keyset") { Description = "Path to Switch prod.keys / dev.keys for encrypted .nsp packages." };
        var passcode = new Option<string?>("--passcode") { Description = "64-hex EKPFS key or 32-char passcode for encrypted PS4 .pkg files." };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder." };
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };
        var binOv = BinaryOverrideOptions.Create();

        var cmd = new Command("xrefs", "Query lazy cross-references (callers, field accesses, and string literal references).")
        {
            path, callers, field, str, type, method, rva, asm, limit, keyset, passcode, noBackup, xorKey,
        };
        binOv.AddTo(cmd);

        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            if (!binOv.TryParse(pr, out var isDump, out var imgBase, out var arch, out var codeReg, out var metaReg, out var parseErr))
            { Console.Error.WriteLine(parseErr); return 2; }
            var callersQuery = pr.GetValue(callers);
            var fieldQuery = pr.GetValue(field);
            var stringQuery = pr.GetValue(str);
            var typeFilter = pr.GetValue(type);
            var methodFilter = pr.GetValue(method);
            var rvaRaw = pr.GetValue(rva);
            var asmFilter = pr.GetValue(asm);
            var max = Math.Clamp(pr.GetValue(limit), 1, 2000);
            var asJson = pr.GetValue(json);

            ulong? parsedRva = null;
            if (!string.IsNullOrWhiteSpace(rvaRaw) && !TryParseRva(rvaRaw, out parsedRva))
            {
                Console.Error.WriteLine($"Invalid RVA '{rvaRaw}'.");
                return 2;
            }

            if (string.IsNullOrWhiteSpace(callersQuery)
                && string.IsNullOrWhiteSpace(fieldQuery)
                && string.IsNullOrWhiteSpace(stringQuery)
                && string.IsNullOrWhiteSpace(methodFilter)
                && parsedRva is null)
            {
                Console.Error.WriteLine("Specify one of --callers, --field, --string, --method, or --rva.");
                return 2;
            }

            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                switchKeysetPath: pr.GetValue(keyset), ps4Passcode: pr.GetValue(passcode), useBuildBackup: !pr.GetValue(noBackup), metadataXorKey: pr.GetValue(xorKey),
                isMemoryDump: isDump, imageBaseOverride: imgBase, archOverride: arch, codeRegVa: codeReg, metaRegVa: metaReg);
            WorkspaceSetup.Attach(ws);
            var xrefs = ws.CrossReferences;
            if (xrefs.Coverage.Limitation(string.IsNullOrWhiteSpace(fieldQuery) && string.IsNullOrWhiteSpace(stringQuery)) is { } note)
                Console.Error.WriteLine(note);
            Core.Diagnostics.ShapeCounters.DumpToStderr();

            if (!string.IsNullOrWhiteSpace(fieldQuery))
            {
                var refs = xrefs.FindFieldRefs(typeFilter ?? "", fieldQuery, asmFilter, max);
                if (asJson) CliHost.WriteJson(refs.Select(r => new McpFieldRefItem(
                    r.DeclaringType,
                    r.MethodName,
                    r.MethodSignature,
                    r.Assembly,
                    r.MethodRva != 0 ? $"0x{r.MethodRva:X}" : null,
                    $"0x{r.SiteRva:X}",
                    r.FieldOwnerType,
                    r.FieldName,
                    r.IsStatic,
                    r.Kind.ToString())).ToList(), CliHost.JsonContext.ListMcpFieldRefItem);
                else
                {
                    Console.WriteLine($"Field refs for '{(typeFilter is null ? "" : typeFilter + "::")}{fieldQuery}' ({refs.Count}):");
                    foreach (var r in refs)
                        Console.WriteLine($"  [{r.Kind,-12}] {r.DeclaringType}::{r.MethodSignature}  @0x{r.SiteRva:X}  ({r.FieldOwnerType}.{r.FieldName})");
                }
                return 0;
            }

            if (!string.IsNullOrWhiteSpace(stringQuery))
            {
                var refs = xrefs.FindStringRefs(stringQuery, max);
                if (asJson) CliHost.WriteJson(refs.Select(r => new McpStringRefItem(
                    r.StringIndex,
                    r.Value,
                    r.DeclaringType,
                    r.MethodName,
                    r.MethodSignature,
                    r.Assembly,
                    r.MethodRva != 0 ? $"0x{r.MethodRva:X}" : null,
                    $"0x{r.SiteRva:X}")).ToList(), CliHost.JsonContext.ListMcpStringRefItem);
                else
                {
                    Console.WriteLine($"String literal refs matching \"{stringQuery}\" ({refs.Count}):");
                    foreach (var r in refs)
                        Console.WriteLine($"  [{r.StringIndex}] {r.DeclaringType}::{r.MethodSignature}  @0x{r.SiteRva:X}  \"{NativeSymbolizer.Escape(r.Value)}\"");
                }
                return 0;
            }

            var targetMethod = !string.IsNullOrWhiteSpace(callersQuery) ? callersQuery : methodFilter;
            var callerRefs = xrefs.FindCallers(typeFilter, targetMethod, asmFilter, parsedRva, max);
            if (asJson)
            {
                CliHost.WriteJson(callerRefs.Select(c => new McpCallerItem(
                    c.CallerType,
                    c.CallerMethod,
                    c.CallerSignature,
                    c.CallerAssembly,
                    c.CallerRva != 0 ? $"0x{c.CallerRva:X}" : null,
                    $"0x{c.CallSiteRva:X}",
                    c.Kind.ToString(),
                    c.TargetName)).ToList(), CliHost.JsonContext.ListMcpCallerItem);
            }
            else
            {
                Console.WriteLine($"Callers ({callerRefs.Count}):");
                foreach (var c in callerRefs)
                    Console.WriteLine($"  [{c.Kind,-11}] {c.CallerType}::{c.CallerSignature}  @0x{c.CallSiteRva:X}  [{c.CallerAssembly}]");
            }
            return 0;
        }));

        return cmd;
    }

    public static Command ExportScripts(Option<bool> verbose, Option<bool> json)
    {
        var path = new Argument<string>("folder-path") { Description = "Game folder or archive." };
        var outDir = new Option<string>("--out", "-o") { Description = "Destination directory for Python scripts.", Required = true };
        var idaOnly = new Option<bool>("--ida-only") { Description = "Write only ida_il2cpp.py." };
        var ghidraOnly = new Option<bool>("--ghidra-only") { Description = "Write only ghidra_il2cpp.py." };
        var headerOnly = new Option<bool>("--header-only") { Description = "Write only il2cpp.h." };
        var noHeader = new Option<bool>("--no-header") { Description = "Skip il2cpp.h generation." };
        var noJson = new Option<bool>("--no-json") { Description = "Skip script.json and stringliteral.json sidecars." };
        var keyset = new Option<string?>("--keyset") { Description = "Path to Switch prod.keys / dev.keys for encrypted .nsp packages." };
        var passcode = new Option<string?>("--passcode") { Description = "64-hex EKPFS key or 32-char passcode for encrypted PS4 .pkg files." };
        var noBackup = new Option<bool>("--no-backup") { Description = "Ignore any detected build backup folder." };
        var xorKey = new Option<string?>("--metadata-xor-key") { Description = "Hex XOR key to decrypt obfuscated global-metadata.dat (e.g. 5A or DEADBEEF)." };

        var binOv = BinaryOverrideOptions.Create();
        var cmd = new Command("export-scripts", "Export IDA Pro (ida_il2cpp.py), Ghidra (ghidra_il2cpp.py), il2cpp.h, script.json, and stringliteral.json.")
        {
            path, outDir, idaOnly, ghidraOnly, headerOnly, noHeader, noJson, keyset, passcode, noBackup, xorKey,
        };
        binOv.AddTo(cmd);

        cmd.SetAction(pr => CliHost.Run(pr.GetValue(verbose), sink =>
        {
            if (!binOv.TryParse(pr, out var isDump, out var imgBase, out var arch, out var codeReg, out var metaReg, out var parseErr))
            { Console.Error.WriteLine(parseErr); return 2; }
            using var ws = CliHost.Load(pr.GetValue(path)!, sink, substituteBcl: true,
                switchKeysetPath: pr.GetValue(keyset), ps4Passcode: pr.GetValue(passcode), useBuildBackup: !pr.GetValue(noBackup), metadataXorKey: pr.GetValue(xorKey),
                isMemoryDump: isDump, imageBaseOverride: imgBase, archOverride: arch, codeRegVa: codeReg, metaRegVa: metaReg);
            WorkspaceSetup.Attach(ws);
            var onlyIda = pr.GetValue(idaOnly);
            var onlyGhidra = pr.GetValue(ghidraOnly);
            var onlyHeader = pr.GetValue(headerOnly);
            var anyOnly = onlyIda || onlyGhidra || onlyHeader;
            var exportIda = anyOnly ? onlyIda : true;
            var exportGhidra = anyOnly ? onlyGhidra : true;
            var exportHeader = anyOnly ? onlyHeader : !pr.GetValue(noHeader);
            var exportJson = !anyOnly && !pr.GetValue(noJson);

            var summary = AnnotationScriptExporter.Export(ws, pr.GetValue(outDir)!, exportIda, exportGhidra, exportHeader, exportJson);
            if (pr.GetValue(json))
            {
                CliHost.WriteJson(summary, CliHost.JsonContext.ScriptExportSummary);
            }
            else
            {
                Console.WriteLine($"Exported annotation scripts to {summary.OutputDirectory}:");
                if (summary.IdaScriptPath is not null) Console.WriteLine($"  IDA Pro : {summary.IdaScriptPath}");
                if (summary.GhidraScriptPath is not null) Console.WriteLine($"  Ghidra  : {summary.GhidraScriptPath}");
                if (summary.HeaderPath is not null) Console.WriteLine($"  Header  : {summary.HeaderPath} ({summary.StructCount:N0} structs)");
                if (summary.ScriptJsonPath is not null) Console.WriteLine($"  Script  : {summary.ScriptJsonPath}");
                if (summary.StringLiteralJsonPath is not null) Console.WriteLine($"  Strings : {summary.StringLiteralJsonPath}");
                Console.WriteLine($"  {summary.MethodCount:N0} methods, {summary.StringLiteralCount:N0} string literals, {summary.MetadataSymbolCount:N0} metadata symbols ({summary.TypeCommentCount:N0} type comments).");
            }
            return 0;
        }));

        return cmd;
    }

    internal static bool TryParseRva(string raw, out ulong? rva)
    {
        rva = null;
        var s = raw.Trim();
        if (s.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
        {
            if (ulong.TryParse(s[2..], NumberStyles.HexNumber, CultureInfo.InvariantCulture, out var hex))
            {
                rva = hex;
                return true;
            }
            return false;
        }
        if (ulong.TryParse(s, NumberStyles.Integer, CultureInfo.InvariantCulture, out var dec))
        {
            rva = dec;
            return true;
        }
        return false;
    }
}
