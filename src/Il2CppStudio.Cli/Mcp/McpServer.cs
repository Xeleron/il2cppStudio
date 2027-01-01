using System.Reflection;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Serilog.Core;
using Serilog.Events;

namespace Il2CppStudio.Cli.Mcp;

/// <summary>
/// Built-in stdio Model Context Protocol (MCP) server speaking newline-delimited JSON-RPC 2.0 over
/// stdin/stdout, with all diagnostic logging directed exclusively to stderr.
///
/// File access is confined to explicit allowed roots: every path a tool reads
/// (<c>load_workspace</c>) or writes (<c>export_assembly</c>, <c>export_scripts</c>) must resolve
/// — with symlinks in its existing prefix resolved — under one of them. Roots come from the
/// constructor, else the <c>IL2CPPSTUDIO_MCP_ALLOWED_ROOTS</c> environment variable
/// (path-separator separated), else the process working directory only. This is the safe
/// default for an MCP server: a prompt-injected tool call cannot read or overwrite
/// arbitrary paths with the user's privileges; widen it deliberately per deployment.
/// </summary>
public sealed class McpServer : IDisposable
{
    private const string DefaultProtocolVersion = "2024-11-05";
    private static readonly JsonSerializerOptions WireJson = new() { WriteIndented = false };

    /// <summary>Default per-tool response cap in characters; longer responses are truncated with a notice.</summary>
    public const int DefaultMaxResponseChars = 65_536;

    /// <summary>Default per-tool timeout. A timed-out tool keeps running in isolation; later calls wait for it.</summary>
    public static readonly TimeSpan DefaultToolTimeout = TimeSpan.FromSeconds(300);

    private readonly Logger _logger;
    private readonly DiagnosticCollector _sink;
    private readonly int _maxResponseChars;
    private readonly TimeSpan _toolTimeout;
    private readonly SemaphoreSlim _toolGate = new(1, 1);
    private readonly IReadOnlyList<string> _allowedRoots;
    private Il2CppWorkspace? _workspace;
    private string? _workspacePath;
    private string? _binarySha256;
    private string? _metadataSha256;

    public McpServer(int? maxResponseChars = null, TimeSpan? toolTimeout = null,
        IEnumerable<string>? allowedRoots = null)
    {
        _allowedRoots = ResolveAllowedRoots(allowedRoots);
        _maxResponseChars = maxResponseChars
            ?? EnvSwitches.GetInt(EnvSwitches.McpMaxResponseChars, DefaultMaxResponseChars, requirePositive: true);
        _toolTimeout = toolTimeout
            ?? TimeSpan.FromSeconds(EnvSwitches.GetInt(EnvSwitches.McpTimeoutSeconds,
                (int)DefaultToolTimeout.TotalSeconds, requirePositive: true));
        var logDir = EnvSwitches.GetValue(EnvSwitches.LogDir) ?? LoggingOptions.DefaultLogDirectory;
        _logger = LoggingSetup.CreateLogger(new LoggingOptions
        {
            ConsoleLevel = LogEventLevel.Warning,
            LogDirectory = logDir,
        });
        _sink = new DiagnosticCollector(_logger);
    }

    public static int RunStdio()
    {
        Console.InputEncoding = new UTF8Encoding(encoderShouldEmitUTF8Identifier: false);
        Console.OutputEncoding = new UTF8Encoding(encoderShouldEmitUTF8Identifier: false);
        using var server = new McpServer();
        server.Run(Console.In, Console.Out);
        return 0;
    }

    public void Run(TextReader input, TextWriter output)
    {
        while (input.ReadLine() is { } line)
        {
            if (string.IsNullOrWhiteSpace(line)) continue;
            var response = HandleMessage(line);
            if (response is not null)
            {
                output.WriteLine(response);
                output.Flush();
            }
        }
    }

    public string? HandleMessage(string jsonLine)
    {
        jsonLine = jsonLine.TrimStart('\uFEFF');
        JsonNode? doc;
        try
        {
            doc = JsonNode.Parse(jsonLine);
        }
        catch (JsonException ex)
        {
            return SerializeError(null, -32700, $"Parse error: {ex.Message}");
        }

        if (doc is not JsonObject req)
            return SerializeError(null, -32600, "Invalid Request: expected JSON object.");

        var hasId = req.TryGetPropertyValue("id", out var idNode);
        var idClone = idNode?.DeepClone();
        // A non-string method (e.g. {"method":123}) is an invalid request, not a crash.
        var method = req["method"] is JsonValue methodValue
            && methodValue.TryGetValue<string>(out var methodText) ? methodText : null;
        if (string.IsNullOrEmpty(method))
            return hasId ? SerializeError(idClone, -32600, "Invalid Request: missing 'method'.") : null;

        // Notifications omit "id" and must not receive a JSON-RPC response.
        if (!hasId)
            return null;

        var @params = req["params"] as JsonObject;
        try
        {
            return method switch
            {
                "initialize" => SerializeResult(idClone, HandleInitialize(@params)),
                "ping" => SerializeResult(idClone, new JsonObject()),
                "tools/list" => SerializeResult(idClone, HandleToolsList()),
                "tools/call" => SerializeResult(idClone, HandleToolCall(@params)),
                _ => SerializeError(idClone, -32601, $"Method not found: {method}"),
            };
        }
        catch (ArgumentException ex)
        {
            return SerializeError(idClone, -32602, ex.Message);
        }
        catch (Exception ex)
        {
            return SerializeError(idClone, -32603, ex.Message);
        }
    }

    private static JsonObject HandleInitialize(JsonObject? @params)
    {
        var requested = @params?["protocolVersion"] is JsonValue pv
            && pv.TryGetValue<string>(out var pvText) ? pvText : null;
        var protocol = string.IsNullOrWhiteSpace(requested) ? DefaultProtocolVersion : requested;
        var ver = ToolVersion();

        return new JsonObject
        {
            ["protocolVersion"] = protocol,
            ["capabilities"] = new JsonObject
            {
                ["tools"] = new JsonObject(),
            },
            ["serverInfo"] = new JsonObject
            {
                ["name"] = "il2cppstudio",
                ["version"] = ver,
            },
        };
    }

    private static JsonObject HandleToolsList() => new()
    {
        ["tools"] = new JsonArray(
            ToolSchema("load_workspace", "Load a Unity IL2CPP game folder or archive into the active session.",
                Props(
                    ("path", "string", "Path to the IL2CPP game folder or archive."),
                    ("substitute_bcl", "boolean", "Use pristine BCL reference assemblies (default: true)."),
                    ("no_backup", "boolean", "Ignore detected build backup folder and force native lifting (default: false)."),
                    ("metadata_xor_key", "string", "Optional hex XOR key (e.g. '5A' or 'DEADBEEF') to decrypt obfuscated global-metadata.dat."),
                    ("memory_dump", "boolean", "Treat native binary as a RAM/memory-mapped dump (or raw flat dump with image_base and arch)."),
                    ("image_base", "string", "Optional hex image base virtual address override (e.g. '0x180000000')."),
                    ("arch", "string", "Optional architecture for headerless raw dumps: x64, x86, arm64, or arm."),
                    ("code_registration", "string", "Optional manual Il2CppCodeRegistration VA override in hex."),
                    ("metadata_registration", "string", "Optional manual Il2CppMetadataRegistration VA override in hex.")),
                "path"),
            ToolSchema("list_assemblies", "List all loaded assemblies in the active workspace.",
                Props(
                    ("limit", "integer", "Maximum results to return (default: 500)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response."))),
            ToolSchema("search_types", "Search types by name or full name across the active workspace.",
                Props(
                    ("query", "string", "Case-insensitive substring or exact type name."),
                    ("assembly", "string", "Optional assembly name or image filename filter."),
                    ("limit", "integer", "Maximum results to return (default: 50)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response (structuredContent.pagination.nextCursor).")),
                "query"),
            ToolSchema("search_methods", "Search methods by name across types in the active workspace.",
                Props(
                    ("query", "string", "Case-insensitive method name substring (or Type::Method)."),
                    ("type", "string", "Optional declaring type name or full name."),
                    ("assembly", "string", "Optional assembly name or image filename filter."),
                    ("limit", "integer", "Maximum results to return (default: 50)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response (structuredContent.pagination.nextCursor).")),
                "query"),
            ToolSchema("search_strings", "Search IL2CPP metadata string literals.",
                Props(
                    ("query", "string", "Case-insensitive substring to search for."),
                    ("limit", "integer", "Maximum results to return (default: 50)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response (structuredContent.pagination.nextCursor).")),
                "query"),
            ToolSchema("inspect_type", "Inspect fields, offsets, properties, and methods of a type.",
                Props(("type", "string", "Type name or full name (e.g. PlayerScript or UnityEngine.Transform).")),
                "type"),
            ToolSchema("decompile_type", "Decompile an entire type to C#, IL, or C++ header view.",
                Props(
                    ("type", "string", "Type name or full name."),
                    ("view", "string", "Output view: csharp, il, or cpp (default: csharp)."),
                    ("csharp_version", "string", $"Optional C# language version ({CSharpLanguageVersions.SupportedValuesText}).")),
                "type"),
            ToolSchema("decompile_method", "Decompile a specific method to C#, IL, or C++ declaration view.",
                Props(
                    ("type", "string", "Declaring type name or full name."),
                    ("method", "string", "Method name or signature."),
                    ("view", "string", "Output view: csharp, il, or cpp (default: csharp)."),
                    ("csharp_version", "string", $"Optional C# language version ({CSharpLanguageVersions.SupportedValuesText}).")),
                "type", "method"),
            ToolSchema("disassemble_method", "Disassemble the native machine code of a method.",
                Props(
                    ("type", "string", "Declaring type name or full name."),
                    ("method", "string", "Method name or signature.")),
                "type", "method"),
            ToolSchema("export_assembly", "Export a decompiled assembly (C#, stubs, headers, diagnostics) to disk.",
                Props(
                    ("assembly", "string", "Assembly name or image filename (e.g. Assembly-CSharp)."),
                    ("output_dir", "string", "Destination output directory."),
                    ("include_il", "boolean", "Include IL listings (default: false)."),
                    ("csharp_version", "string", $"Optional C# language version ({CSharpLanguageVersions.SupportedValuesText})."),
                    ("sanitize_names", "boolean", "Rewrite illegal/obfuscated C# identifiers deterministically and emit name-map.tsv (default: false).")),
                "assembly", "output_dir"),
            ToolSchema("find_callers", "Find callers of a managed method by type/method name or RVA using the lazy cross-reference index.",
                Props(
                    ("type_name", "string", "Declaring type name or full name (optional when method_name uses Type::Method or rva is specified)."),
                    ("method_name", "string", "Method name, signature, or Type::Method (optional when rva is specified)."),
                    ("assembly", "string", "Optional assembly name filter."),
                    ("rva", "string", "Optional target method RVA in hex (e.g. 0x1FF080) or decimal."),
                    ("limit", "integer", "Maximum results to return (default: 50)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response (structuredContent.pagination.nextCursor)."))),
            ToolSchema("find_field_refs", "Find methods that read, write, or take the address of a managed field.",
                Props(
                    ("type_name", "string", "Declaring type name or full name."),
                    ("field_name", "string", "Field name."),
                    ("assembly", "string", "Optional assembly name filter."),
                    ("limit", "integer", "Maximum results to return (default: 50)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response (structuredContent.pagination.nextCursor).")),
                "type_name", "field_name"),
            ToolSchema("find_string_refs", "Find methods that reference string literals matching a query.",
                Props(
                    ("query", "string", "Case-insensitive string literal substring."),
                    ("limit", "integer", "Maximum results to return (default: 50)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response (structuredContent.pagination.nextCursor).")),
                "query"),
            ToolSchema("export_scripts", "Generate IDA Pro (ida_il2cpp.py), Ghidra (ghidra_il2cpp.py), il2cpp.h, script.json, and stringliteral.json.",
                Props(
                    ("output_dir", "string", "Destination output directory for generated scripts, header, and JSON sidecars."),
                    ("ida", "boolean", "Generate ida_il2cpp.py (default: true)."),
                    ("ghidra", "boolean", "Generate ghidra_il2cpp.py (default: true)."),
                    ("header", "boolean", "Generate il2cpp.h C header (default: true)."),
                    ("json_sidecars", "boolean", "Generate script.json and stringliteral.json sidecars (default: true).")),
                "output_dir"),
            ToolSchema("census", "Census reconstruction residue for the loaded workspace: empty-silent headline, category/intrinsic/reason counts, ledger totals and bounded unresolved evidence. Lifts the selected assemblies first unless ensure_lifted is false.",
                Props(
                    ("assembly", "string", "Optional assembly name or image filename filter (recommended for large workspaces)."),
                    ("limit", "integer", "Maximum unresolved evidence entries to return (default: 20, max: 100)."),
                    ("cursor", "string", "Opaque pagination cursor for the unresolved evidence list."),
                    ("ensure_lifted", "boolean", "Lift selected assemblies before census (default: true)."))),
            ToolSchema("evidence_cards", "Bounded per-method residue evidence cards from the census ledger (identity, category, reasons, unresolved evidence).",
                Props(
                    ("assembly", "string", "Optional assembly name or image filename filter (recommended for large workspaces)."),
                    ("limit", "integer", "Maximum cards to return (default: 20, max: 100)."),
                    ("cursor", "string", "Opaque pagination cursor for the card list."),
                    ("ensure_lifted", "boolean", "Lift selected assemblies before census (default: true)."))),
            ToolSchema("helpers", "Runtime-helper identification for the loaded workspace (CLI helpers parity): identified kinds with evidence, discovery status counts and call-site coverage; ARM64 trait candidates and named symbols where x64 discovery does not apply.",
                Props(
                    ("limit", "integer", "Maximum helper/candidate entries to return (default: 100, max: 500)."),
                    ("cursor", "string", "Opaque pagination cursor from a previous response."))),
            ToolSchema("validate", "Compile-check an exported C# tree under an allowed root (CLI validate parity): syntax vs binding errors, fallback markers, strict verdict.",
                Props(
                    ("path", "string", "Exported C# tree directory (must be under an allowed root)."),
                    ("strict", "boolean", "Report the strict verdict (binding errors and fallback markers fail) in addition to the syntax verdict (default: false)."),
                    ("langversion", "string", $"Optional C# language version passed to Roslyn ({CSharpLanguageVersions.SupportedValuesText})."),
                    ("csharp_version", "string", "Alias for langversion.")),
                "path"),
            ToolSchema("apply_write", "Controlled write into an export tree under an allowed root: confined, size-capped, refuse-overwrite unless allow_overwrite (snapshots previous content), dry-run by default.",
                Props(
                    ("root", "string", "Export tree root (must be under an allowed root)."),
                    ("relative_path", "string", "Path inside the root to write (.cs/.md/.json/.txt/.py/.h/.il)."),
                    ("content", "string", "Text content to write (max 262144 characters)."),
                    ("dry_run", "boolean", "Report hashes without writing (default: true)."),
                    ("allow_overwrite", "boolean", "Allow replacing an existing file, snapshotting it first (default: false).")),
                "root", "relative_path", "content"),
            ToolSchema("list_switches", "List every registered IL2CPPSTUDIO_* environment switch (kind, purpose, default, current state, expiry) plus unknown switch names present in the environment. Read-only: switches are process-start state and cannot be set through MCP. Values are never reported.",
                Props())
        ),
    };

    private JsonObject HandleToolCall(JsonObject? @params)
    {
        if (@params is null)
            throw new ArgumentException("Invalid params: expected JSON object.");

        var name = @params["name"]?.GetValue<string>();
        if (string.IsNullOrWhiteSpace(name))
            throw new ArgumentException("Invalid params: missing tool 'name'.");

        var args = @params["arguments"] as JsonObject ?? new JsonObject();
        try { _ = ParseCursor(args); } // reject malformed cursors before any tool runs
        catch (McpToolException ex) { return ToolResponse(null, ex.Message); }
        var (result, error) = RunBoundedResult(() => DispatchTool(name, args), _toolTimeout, _toolGate);
        return ToolResponse(result, error);
    }

    private McpToolResult DispatchTool(string name, JsonObject args)
    {
        try
        {
            return name switch
            {
                "load_workspace" => ToolLoadWorkspace(args),
                "list_assemblies" => ToolListAssemblies(args),
                "search_types" => ToolSearchTypes(args),
                "search_methods" => ToolSearchMethods(args),
                "search_strings" => ToolSearchStrings(args),
                "inspect_type" => ToolInspectType(args),
                "decompile_type" => ToolDecompileType(args),
                "decompile_method" => ToolDecompileMethod(args),
                "disassemble_method" => ToolDisassembleMethod(args),
                "export_assembly" => ToolExportAssembly(args),
                "find_callers" => ToolFindCallers(args),
                "find_field_refs" => ToolFindFieldRefs(args),
                "find_string_refs" => ToolFindStringRefs(args),
                "census" => ToolCensus(args),
                "evidence_cards" => ToolEvidenceCards(args),
                "apply_write" => ToolApplyWrite(args),
                "export_scripts" => ToolExportScripts(args),
                "helpers" => ToolHelpers(args),
                "validate" => ToolValidate(args),
                "list_switches" => ToolListSwitches(),
                _ => throw new McpToolException($"Unknown tool '{name}'."),
            };
        }
        catch (McpToolException ex)
        {
            throw new McpToolFailure(ex.Message);
        }
        catch (Exception ex)
        {
            throw new McpToolFailure($"{ex.GetType().Name}: {ex.Message}");
        }
    }

    /// <summary>
    /// Runs one tool call in isolation: calls are serialized through <paramref name="gate"/>
    /// (the workspace is not thread-safe), and a call that exceeds
    /// <paramref name="timeout"/> reports a timeout error while the work itself keeps
    /// running to completion in the background — the gate is only released when it actually
    /// finishes, so a later call can never race a timed-out one. A call that cannot even
    /// start within the timeout (a previous timed-out call is still running) errors too.
    /// </summary>
    internal static (string Text, bool IsError) RunBounded(Func<string> work, TimeSpan timeout, SemaphoreSlim gate)
    {
        var (result, error) = RunBoundedResult(
            () => new McpToolResult(work(), null, null), timeout, gate);
        return error is not null ? (error, true) : (result!.Text, false);
    }

    internal static (McpToolResult? Result, string? Error) RunBoundedResult(
        Func<McpToolResult> work, TimeSpan timeout, SemaphoreSlim gate)
    {
        if (!gate.Wait(timeout))
            return (null, $"Tool call did not start within {timeout.TotalSeconds:0}s: a previous tool call is still running.");
        var task = Task.Run(work);
        _ = task.ContinueWith(_ => gate.Release(), TaskScheduler.Default);
        try
        {
            return task.Wait(timeout)
                ? (task.Result, null)
                : (null, $"Tool call timed out after {timeout.TotalSeconds:0}s. The work continues in isolation; " +
                   "the next call waits for it to finish. Narrow the request (assembly filter, smaller limit) and retry.");
        }
        catch (AggregateException ex) when (ex.InnerException is McpToolFailure failure)
        {
            return (null, failure.Message);
        }
        catch (AggregateException ex)
        {
            return (null, $"{ex.InnerException?.GetType().Name}: {ex.InnerException?.Message}");
        }
    }

    /// <summary>One tool outcome: human/agent text plus the same payload as structured data.</summary>
    internal sealed record McpToolResult(string Text, JsonNode? Data, McpPagination? Pagination);

    /// <summary>Exact list pagination: total is the full match count, never a lower bound.</summary>
    internal sealed record McpPagination(int Total, int Offset, int Returned)
    {
        public string? NextCursor => Offset + Returned < Total
            ? (Offset + Returned).ToString(System.Globalization.CultureInfo.InvariantCulture)
            : null;
    }

    private static McpToolResult JsonResult(string json, McpPagination? pagination = null) =>
        new(json, JsonNode.Parse(json), pagination);

    private static McpToolResult TextResult(string text) => new(text, null, null);

    private static int ParseCursor(JsonObject args)
    {
        var raw = OptionalString(args, "cursor");
        if (string.IsNullOrWhiteSpace(raw)) return 0;
        if (!int.TryParse(raw, System.Globalization.NumberStyles.None,
                System.Globalization.CultureInfo.InvariantCulture, out var offset) || offset < 0)
            throw new McpToolException($"Invalid cursor '{raw}'. Pass structuredContent.pagination.nextCursor from a previous response.");
        return offset;
    }

    private static (List<T> Page, McpPagination Pagination) Page<T>(List<T> all, int offset, int limit)
    {
        var page = all.Skip(offset).Take(limit).ToList();
        return (page, new McpPagination(all.Count, offset, page.Count));
    }

    private sealed class McpToolFailure(string message) : Exception(message);

    /// <summary>Caps a tool response, appending an explicit truncation notice with both sizes.</summary>
    internal static string CapResponse(string text, int maxChars)
    {
        if (maxChars <= 0 || text.Length <= maxChars) return text;
        var notice = $"\n[truncated: response was {text.Length} characters, cap is {maxChars}; " +
                     "narrow the request (assembly/type filter, smaller limit) to see the rest]";
        if (notice.Length >= maxChars)
            notice = $"\n[truncated from {text.Length} chars]";
        return text[..Math.Max(0, maxChars - notice.Length)] + notice;
    }

    private McpToolResult ToolLoadWorkspace(JsonObject args)
    {
        var path = RequireAllowedPath(RequireString(args, "path"));
        var substituteBcl = OptionalBool(args, "substitute_bcl", defaultValue: true);
        var noBackup = OptionalBool(args, "no_backup", defaultValue: false);
        var metadataXorKey = OptionalString(args, "metadata_xor_key");
        var isMemoryDump = OptionalBool(args, "memory_dump", defaultValue: false);
        ulong? imageBase = null;
        if (OptionalString(args, "image_base") is { Length: > 0 } ibRaw)
        {
            if (!Il2CppWorkspace.TryParseHexAddress(ibRaw, out var v))
                throw new McpToolException($"Invalid hex image_base '{ibRaw}'.");
            imageBase = v;
        }
        var arch = Core.Binary.CpuArchitecture.Unknown;
        if (OptionalString(args, "arch") is { Length: > 0 } archRaw
            && !Il2CppWorkspace.TryParseArchitecture(archRaw, out arch))
        {
            throw new McpToolException($"Invalid arch '{archRaw}'. Expected x64, x86, arm64, or arm.");
        }
        ulong? codeRegVa = null;
        if (OptionalString(args, "code_registration") is { Length: > 0 } crRaw)
        {
            if (!Il2CppWorkspace.TryParseHexAddress(crRaw, out var v))
                throw new McpToolException($"Invalid hex code_registration '{crRaw}'.");
            codeRegVa = v;
        }
        ulong? metaRegVa = null;
        if (OptionalString(args, "metadata_registration") is { Length: > 0 } mrRaw)
        {
            if (!Il2CppWorkspace.TryParseHexAddress(mrRaw, out var v))
                throw new McpToolException($"Invalid hex metadata_registration '{mrRaw}'.");
            metaRegVa = v;
        }

        var next = Il2CppWorkspace.Load(path, _sink, new WorkspaceOptions
        {
            SubstituteBcl = substituteBcl,
            UseBuildBackup = !noBackup,
            MetadataXorKey = metadataXorKey,
            IsMemoryDump = isMemoryDump,
            ImageBaseOverride = imageBase,
            ArchitectureOverride = arch,
            CodeRegistrationVa = codeRegVa,
            MetadataRegistrationVa = metaRegVa,
        });
        try
        {
            WorkspaceSetup.Attach(next);
        }
        catch
        {
            next.Dispose();
            throw;
        }

        _workspace?.Dispose();
        _workspace = next;
        _workspacePath = path;
        _binarySha256 = HashFileOrNull(next.Files.BinaryPath);
        _metadataSha256 = HashFileOrNull(next.Files.MetadataPath);

        var s = next.Model.Statistics;
        var result = new McpWorkspaceOutput(
            path,
            next.ModeLabel,
            next.Environment.UnityVersion,
            s.Version,
            next.Binary?.Architecture.ToString(),
            next.Binary?.Format.ToString(),
            next.Toolchain.Display,
            next.SubstituteBcl,
            s.Assemblies,
            s.Types,
            s.Methods,
            s.StringLiterals,
            next.AddressMap?.ResolvedMethodCount ?? 0,
            next.AddressMap?.GenericInstanceCount ?? 0);
        return JsonResult(JsonSerializer.Serialize(result, McpJsonContext.Default.McpWorkspaceOutput));
    }

    private McpToolResult ToolListAssemblies(JsonObject args)
    {
        var ws = RequireWorkspace();
        var limit = ClampLimit(OptionalInt(args, "limit", 500));
        var all = ws.Model.Assemblies.Select(a => new McpAssemblyItem(
            a.Name,
            a.ImageName,
            a.Version,
            a.TypeCount,
            a.References)).ToList();
        var (items, pagination) = Page(all, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(items, McpJsonContext.Default.ListMcpAssemblyItem), pagination);
    }

    private McpToolResult ToolSearchTypes(JsonObject args)
    {
        var ws = RequireWorkspace();
        var query = RequireString(args, "query");
        var assembly = OptionalString(args, "assembly");
        var limit = ClampLimit(OptionalInt(args, "limit", 50));

        var all = ws.Model.Types
            .Where(t => MatchesAssembly(t.ImageName, assembly)
                && (t.FullName.Contains(query, StringComparison.OrdinalIgnoreCase)
                    || t.DisplayName.Contains(query, StringComparison.OrdinalIgnoreCase)))
            .Select(t => new McpTypeItem(
                t.FullName,
                t.DisplayName,
                t.Kind,
                t.ImageName,
                $"0x{t.Token:X8}",
                t.Methods.Count,
                t.Fields.Count))
            .ToList();
        var (matches, pagination) = Page(all, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(matches, McpJsonContext.Default.ListMcpTypeItem), pagination);
    }

    private McpToolResult ToolSearchMethods(JsonObject args)
    {
        var ws = RequireWorkspace();
        var query = RequireString(args, "query");
        var typeFilter = OptionalString(args, "type");
        var assembly = OptionalString(args, "assembly");
        var limit = ClampLimit(OptionalInt(args, "limit", 50));

        var sep = query.IndexOf("::", StringComparison.Ordinal);
        if (sep > 0 && string.IsNullOrWhiteSpace(typeFilter))
        {
            typeFilter = query[..sep];
            query = query[(sep + 2)..];
        }

        IEnumerable<TypeModel> scope = string.IsNullOrWhiteSpace(typeFilter)
            ? ws.Model.Types
            : ws.Model.Types.Where(t => t.FullName.Contains(typeFilter, StringComparison.OrdinalIgnoreCase)
                || t.DisplayName.Contains(typeFilter, StringComparison.OrdinalIgnoreCase));

        var results = new List<McpMethodItem>();
        foreach (var t in scope)
        {
            if (!MatchesAssembly(t.ImageName, assembly)) continue;
            foreach (var m in t.Methods)
            {
                if (!m.Name.Contains(query, StringComparison.OrdinalIgnoreCase)
                    && !m.DisplaySignature.Contains(query, StringComparison.OrdinalIgnoreCase))
                    continue;

                var rva = ws.GetMethodRva(m);
                results.Add(new McpMethodItem(
                    t.FullName,
                    t.ImageName,
                    m.Name,
                    m.DisplaySignature,
                    m.Access,
                    m.IsStatic,
                    m.IsVirtual,
                    $"0x{m.Token:X8}",
                    rva != 0 ? $"0x{rva:X8}" : null));
            }
        }
        var (page, pagination) = Page(results, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(page, McpJsonContext.Default.ListMcpMethodItem), pagination);
    }

    private McpToolResult ToolSearchStrings(JsonObject args)
    {
        var ws = RequireWorkspace();
        var query = RequireString(args, "query");
        var limit = ClampLimit(OptionalInt(args, "limit", 50));

        var results = new List<McpStringItem>();
        var count = ws.Metadata.StringLiterals.Length;
        for (var i = 0; i < count; i++)
        {
            var value = ws.Metadata.GetStringLiteral(i);
            if (value.Contains(query, StringComparison.OrdinalIgnoreCase))
                results.Add(new McpStringItem(i, value));
        }
        var (page, pagination) = Page(results, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(page, McpJsonContext.Default.ListMcpStringItem), pagination);
    }

    private McpToolResult ToolInspectType(JsonObject args)
    {
        var ws = RequireWorkspace();
        var type = ResolveType(ws, RequireString(args, "type"));

        var fields = type.Fields.Select((f, ordinal) =>
        {
            var offset = ws.Registration?.GetFieldOffset(type.Index, ordinal) ?? -1;
            return new McpFieldInspectItem(
                ordinal,
                f.Name,
                ws.Names.CSharpName(f.TypeIndex),
                $"0x{f.Token:X8}",
                offset >= 0 ? $"0x{offset:X}" : null);
        }).ToList();

        var properties = type.Properties.Select(p => new McpPropertyInspectItem(
            p.Name,
            p.GetterName,
            p.SetterName,
            $"0x{p.Token:X8}")).ToList();

        var methods = type.Methods.Select(m =>
        {
            var rva = ws.GetMethodRva(m);
            return new McpMethodInspectItem(
                m.Name,
                m.DisplaySignature,
                m.Access,
                m.IsStatic,
                m.IsVirtual,
                ws.Names.CSharpName(m.ReturnTypeIndex),
                $"0x{m.Token:X8}",
                rva != 0 ? $"0x{rva:X8}" : null);
        }).ToList();

        var result = new McpTypeInspectOutput(
            type.FullName,
            type.DisplayName,
            type.Namespace,
            type.Kind,
            type.ImageName,
            $"0x{type.Token:X8}",
            type.GenericParameters,
            fields,
            properties,
            methods);
        return JsonResult(JsonSerializer.Serialize(result, McpJsonContext.Default.McpTypeInspectOutput));
    }

    private McpToolResult ToolDecompileType(JsonObject args)
    {
        var ws = RequireWorkspace();
        var type = ResolveType(ws, RequireString(args, "type"));
        var view = ParseView(OptionalString(args, "view"));
        var requestedLang = ParseOptionalCSharpVersion(args);
        var prev = ws.CSharpLanguageVersion;
        if (requestedLang is { } lv) ws.CSharpLanguageVersion = lv;
        try { return TextResult(ws.Render(type, null, view)); }
        finally { if (requestedLang is not null) ws.CSharpLanguageVersion = prev; }
    }

    private McpToolResult ToolDecompileMethod(JsonObject args)
    {
        var ws = RequireWorkspace();
        var type = ResolveType(ws, RequireString(args, "type"));
        var methods = ResolveMethods(type, RequireString(args, "method"));
        var view = ParseView(OptionalString(args, "view"));
        var requestedLang = ParseOptionalCSharpVersion(args);
        var prev = ws.CSharpLanguageVersion;
        if (requestedLang is { } lv) ws.CSharpLanguageVersion = lv;
        try { return TextResult(string.Join(Environment.NewLine + Environment.NewLine, methods.Select(m => ws.Render(type, m, view)))); }
        finally { if (requestedLang is not null) ws.CSharpLanguageVersion = prev; }
    }

    private McpToolResult ToolDisassembleMethod(JsonObject args)
    {
        var ws = RequireWorkspace();
        var type = ResolveType(ws, RequireString(args, "type"));
        var methods = ResolveMethods(type, RequireString(args, "method"));
        return TextResult(string.Join(Environment.NewLine + Environment.NewLine, methods.Select(ws.DisassembleMethod)));
    }

    private McpToolResult ToolExportAssembly(JsonObject args)
    {
        var outDir = RequireAllowedPath(RequireString(args, "output_dir"));
        var ws = RequireWorkspace();
        var asmQuery = RequireString(args, "assembly");
        var includeIl = OptionalBool(args, "include_il", defaultValue: false);
        var requestedLang = ParseOptionalCSharpVersion(args);
        var sanitizeNames = OptionalBool(args, "sanitize_names", defaultValue: false);

        var target = ws.Model.Assemblies.FirstOrDefault(a =>
            a.Name.Equals(asmQuery, StringComparison.OrdinalIgnoreCase)
            || a.ImageName.Equals(asmQuery, StringComparison.OrdinalIgnoreCase));
        if (target is null)
            throw new McpToolException($"Assembly '{asmQuery}' not found. Available: {string.Join(", ", ws.Model.Assemblies.Take(20).Select(a => a.Name))}");

        var summary = ExportService.ExportAll(
            ws,
            outDir,
            includeIl: includeIl,
            filter: a => a.Index == target.Index,
            options: new ExportOptions
            {
                CSharpLanguageVersion = requestedLang,
                SanitizeNames = sanitizeNames,
            });
        return JsonResult(JsonSerializer.Serialize(summary, McpJsonContext.Default.ExportSummary));
    }

    private McpToolResult ToolFindCallers(JsonObject args)
    {
        var ws = RequireWorkspace();
        var typeName = OptionalString(args, "type_name");
        var methodName = OptionalString(args, "method_name");
        var assembly = OptionalString(args, "assembly");
        var rvaRaw = OptionalString(args, "rva");
        var limit = ClampLimit(OptionalInt(args, "limit", 50));

        ulong? parsedRva = null;
        if (!string.IsNullOrWhiteSpace(rvaRaw)
            && !Commands.XrefCommands.TryParseRva(rvaRaw, out parsedRva))
        {
            throw new McpToolException($"Invalid RVA '{rvaRaw}'. Expected hex (e.g. 0x1FF080) or decimal.");
        }

        if (parsedRva is null && string.IsNullOrWhiteSpace(methodName))
            throw new McpToolException("Provide either 'method_name' (optionally with 'type_name') or 'rva'.");

        var allCallers = ws.CrossReferences.FindCallers(typeName, methodName, assembly, parsedRva, int.MaxValue)
            .Select(c => new McpCallerItem(
                c.CallerType,
                c.CallerMethod,
                c.CallerSignature,
                c.CallerAssembly,
                c.CallerRva != 0 ? $"0x{c.CallerRva:X8}" : null,
                $"0x{c.CallSiteRva:X8}",
                c.Kind.ToString(),
                c.TargetName))
            .ToList();
        var (callers, pagination) = Page(allCallers, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(callers, McpJsonContext.Default.ListMcpCallerItem), pagination);
    }

    private McpToolResult ToolFindFieldRefs(JsonObject args)
    {
        var ws = RequireWorkspace();
        var typeName = RequireString(args, "type_name");
        var fieldName = RequireString(args, "field_name");
        var assembly = OptionalString(args, "assembly");
        var limit = ClampLimit(OptionalInt(args, "limit", 50));

        var allRefs = ws.CrossReferences.FindFieldRefs(typeName, fieldName, assembly, int.MaxValue)
            .Select(r => new McpFieldRefItem(
                r.DeclaringType,
                r.MethodName,
                r.MethodSignature,
                r.Assembly,
                r.MethodRva != 0 ? $"0x{r.MethodRva:X8}" : null,
                $"0x{r.SiteRva:X8}",
                r.FieldOwnerType,
                r.FieldName,
                r.IsStatic,
                r.Kind.ToString()))
            .ToList();
        var (refs, pagination) = Page(allRefs, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(refs, McpJsonContext.Default.ListMcpFieldRefItem), pagination);
    }

    private McpToolResult ToolFindStringRefs(JsonObject args)
    {
        var ws = RequireWorkspace();
        var query = RequireString(args, "query");
        var limit = ClampLimit(OptionalInt(args, "limit", 50));

        var allRefs = ws.CrossReferences.FindStringRefs(query, int.MaxValue)
            .Select(r => new McpStringRefItem(
                r.StringIndex,
                r.Value,
                r.DeclaringType,
                r.MethodName,
                r.MethodSignature,
                r.Assembly,
                r.MethodRva != 0 ? $"0x{r.MethodRva:X8}" : null,
                $"0x{r.SiteRva:X8}"))
            .ToList();
        var (refs, pagination) = Page(allRefs, ParseCursor(args), limit);
        return JsonResult(JsonSerializer.Serialize(refs, McpJsonContext.Default.ListMcpStringRefItem), pagination);
    }

    private static McpToolResult ToolListSwitches()
    {
        var states = EnvSwitches.Describe();
        var unknown = EnvSwitches.UnknownNames();
        var data = new JsonObject
        {
            ["switches"] = new JsonArray(states.Select(s => (JsonNode)new JsonObject
            {
                ["name"] = s.Switch.Name,
                ["kind"] = s.Switch.Kind.ToString(),
                ["purpose"] = s.Switch.Purpose,
                ["default"] = s.Switch.Default,
                ["owner"] = s.Switch.Owner,
                ["addedIn"] = s.Switch.AddedIn,
                ["expiry"] = s.Switch.Expiry,
                ["documented"] = s.Switch.Documented,
                ["state"] = s.State,
                ["nonDefault"] = s.NonDefault,
            }).ToArray()),
            ["unknownNames"] = new JsonArray(
                unknown.Select(k => (JsonNode)JsonValue.Create(k)!).ToArray()),
        };
        var text = new StringBuilder();
        foreach (var s in states)
            text.AppendLine(
                $"{(s.NonDefault ? "*" : " ")} {s.Switch.Name} [{s.Switch.Kind}, {s.State}] default: {s.Switch.Default} — {s.Switch.Purpose}");
        if (unknown.Count > 0)
            text.AppendLine($"Unknown switch name(s) in the environment (ignored, likely a typo): {string.Join(", ", unknown)}");
        return new McpToolResult(text.ToString(), data, null);
    }

    private McpToolResult ToolCensus(JsonObject args)
    {
        var ws = RequireWorkspace();
        var assembly = OptionalString(args, "assembly");
        var limit = Math.Clamp(OptionalInt(args, "limit", 20), 1, 100);
        var ensureLifted = OptionalBool(args, "ensure_lifted", defaultValue: true);

        var census = WorkspaceCensus.Build(ws,
            assembly is null ? null : a => MatchesAssembly(a.ImageName, assembly)
                || a.Name.Equals(assembly, StringComparison.OrdinalIgnoreCase),
            ensureLifted: ensureLifted);
        var allUnresolved = census.Assemblies
            .SelectMany(a => a.Methods.Select(m => (Assembly: a.Name, Method: m)))
            .Where(x => x.Method.Category is CensusCategory.Partial or CensusCategory.MarkerOnly
                or CensusCategory.Stub or CensusCategory.EmptySilent)
            .Select(x =>
            {
                var evidence = x.Method.Ledger.Entries
                    .FirstOrDefault(e => e.Disposition == LedgerDisposition.Unresolved)?.Evidence;
                return new McpCensusEvidenceItem(
                    x.Assembly,
                    x.Method.Identity.Type,
                    x.Method.Identity.Signature,
                    x.Method.Identity.Rva,
                    CensusReport.CategoryName(x.Method.Category),
                    x.Method.ReasonCodes,
                    evidence?.Target,
                    evidence?.SiteRva,
                    evidence?.MissingProof);
            })
            .ToList();
        var (unresolved, pagination) = Page(allUnresolved, ParseCursor(args), limit);
        var result = new McpCensusOutput(
            census.EmptySilent,
            census.Methods,
            census.CategoryCounts,
            census.IntrinsicCounts,
            census.ReasonCounts,
            census.Ledger,
            unresolved);
        return JsonResult(JsonSerializer.Serialize(result, McpJsonContext.Default.McpCensusOutput), pagination);
    }


    private McpToolResult ToolEvidenceCards(JsonObject args)
    {
        var ws = RequireWorkspace();
        var assembly = OptionalString(args, "assembly");
        var limit = Math.Clamp(OptionalInt(args, "limit", 20), 1, 100);
        var ensureLifted = OptionalBool(args, "ensure_lifted", defaultValue: true);
        var census = WorkspaceCensus.Build(ws,
            assembly is null ? null : a => MatchesAssembly(a.ImageName, assembly)
                || a.Name.Equals(assembly, StringComparison.OrdinalIgnoreCase),
            ensureLifted: ensureLifted);
        var offset = ParseCursor(args);
        var total = census.Assemblies.Sum(a => a.Methods.Count(m =>
            m.Category is CensusCategory.Partial or CensusCategory.MarkerOnly
                or CensusCategory.Stub or CensusCategory.EmptySilent));
        var cards = EvidenceCards.FromCensus(census, Math.Min(offset + limit, EvidenceCards.MaxCards))
            .Skip(offset).Take(limit).ToList();
        return JsonResult(
            JsonSerializer.Serialize(cards, WorkspaceSerializer.JsonContext.ListEvidenceCard),
            new McpPagination(total, offset, cards.Count));
    }

    private McpToolResult ToolHelpers(JsonObject args)
    {
        var ws = RequireWorkspace();
        var limit = ClampLimit(OptionalInt(args, "limit", 100));
        var offset = ParseCursor(args);
        var map = ws.RuntimeHelpers;
        if (map is null)
        {
            if (ws.Binary is null)
                throw new McpToolException("No native code available in the loaded workspace.");
            var symbols = ws.Binary.GetSymbols()
                .OrderBy(sym => sym.Name, StringComparer.Ordinal)
                .Select(sym => new JsonObject
                {
                    ["rva"] = $"0x{sym.Rva:X}",
                    ["name"] = sym.Name,
                }).ToList();
            var (symbolPage, symbolPagination) = Page(symbols, offset, limit);
            var trait = ws.Arm64TraitCensus();
            var data = new JsonObject
            {
                ["architecture"] = ws.Binary.Architecture.ToString(),
                ["discovery"] = "not-applicable",
                ["note"] = "x64 helper discovery does not apply; helpers are classified by body shape and symbol name in the lifter.",
                ["namedSymbols"] = new JsonArray(symbolPage.Select(n => (JsonNode)n).ToArray()),
                ["traitCensus"] = trait is null ? null : new JsonObject
                {
                    ["ruleSet"] = Core.Lifting.Arm64.Arm64TraitCensus.RuleSetVersion,
                    ["candidates"] = trait.Candidates.Count(c => !c.Ambiguous),
                    ["candidateKinds"] = trait.CandidateKinds,
                    ["ambiguousDeclined"] = trait.Candidates.Count(c => c.Ambiguous),
                    ["candidateSites"] = trait.CandidateSites,
                    ["totalSites"] = trait.TotalSites,
                    ["anchorChecked"] = trait.AnchorChecked,
                    ["wrongRole"] = trait.WrongRole,
                    ["entries"] = new JsonArray(trait.Candidates.Select(c => (JsonNode)new JsonObject
                    {
                        ["rva"] = $"0x{c.Va - ws.Binary.ImageBase:X}",
                        ["kind"] = c.Kind.ToString(),
                        ["sites"] = c.Sites,
                        ["singleton"] = c.Singleton,
                        ["ambiguous"] = c.Ambiguous,
                        ["anchorConflict"] = c.AnchorConflict,
                        ["evidence"] = c.Evidence,
                    }).ToArray()),
                },
            };
            return new McpToolResult(data.ToJsonString(WireJson), data, symbolPagination);
        }

        var rows = map.Helpers.OrderBy(h => h.Kind).ThenByDescending(h => h.CallSites)
            .Select(h => new JsonObject
            {
                ["rva"] = $"0x{h.Va - ws.Binary!.ImageBase:X}",
                ["kind"] = h.Kind.ToString(),
                ["callSites"] = h.CallSites,
                ["evidence"] = h.Evidence,
            }).ToList();
        var (page, pagination) = Page(rows, offset, limit);
        var discovery = map.Discovery.Values;
        var identifiedSites = discovery
            .Where(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.Identified)
            .Sum(d => (long)d.CallSites);
        var totalSites = discovery.Sum(d => (long)d.CallSites);
        var result = new JsonObject
        {
            ["architecture"] = ws.Binary?.Architecture.ToString(),
            ["discovery"] = "x64",
            ["identified"] = discovery.Count(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.Identified),
            ["ambiguous"] = discovery.Count(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.Ambiguous),
            ["insufficientEvidence"] = discovery.Count(d => d.Status == Core.Lifting.Runtime.HelperDiscoveryStatus.InsufficientEvidence),
            ["identifiedCallSites"] = identifiedSites,
            ["totalCallSites"] = totalSites,
            ["signatureIdentified"] = map.SignatureIdentified,
            ["signatureAmbiguous"] = map.SignatureAmbiguous,
            ["signatureNoMatch"] = map.SignatureNoMatch,
            ["helpers"] = new JsonArray(page.Select(n => (JsonNode)n).ToArray()),
        };
        return new McpToolResult(result.ToJsonString(WireJson), result, pagination);
    }

    private McpToolResult ToolValidate(JsonObject args)
    {
        var path = RequireAllowedPath(RequireString(args, "path"));
        var strict = OptionalBool(args, "strict", defaultValue: false);
        string? resolvedLang = null;
        var rawLang = OptionalString(args, "langversion") ?? OptionalString(args, "csharp_version");
        if (!string.IsNullOrWhiteSpace(rawLang))
        {
            if (!CSharpLanguageVersions.TryResolveRoslynLangVersion(rawLang, out var rl))
                throw new McpToolException($"Invalid langversion '{rawLang}'. Supported: {CSharpLanguageVersions.SupportedValuesText}.");
            resolvedLang = rl;
        }
        var result = CompileGate.ValidateDirectory(path, langVersion: resolvedLang);
        var data = JsonNode.Parse(JsonSerializer.Serialize(
            result, WorkspaceSerializer.JsonContext.ValidateResult))!.AsObject();
        data["passed"] = result.Passed;
        data["strictPassed"] = result.StrictPassed;
        data["strictRequested"] = strict;
        data["verdict"] = strict
            ? result.StrictPassed ? "VALIDATE STRICT: PASS" : "VALIDATE STRICT: FAIL"
            : result.Passed ? "VALIDATE: PASS (syntax clean)" : "VALIDATE: FAIL";
        return new McpToolResult(data.ToJsonString(WireJson), data, null);
    }

    private McpToolResult ToolApplyWrite(JsonObject args)
    {
        var root = RequireAllowedPath(RequireString(args, "root"));
        var relativePath = RequireString(args, "relative_path");
        var content = RequireString(args, "content");
        if (content.Length > 262_144)
            throw new McpToolException(
                $"Content is {content.Length} characters; the apply_write cap is 262144. Split the write.");
        var dryRun = OptionalBool(args, "dry_run", defaultValue: true);
        var allowOverwrite = OptionalBool(args, "allow_overwrite", defaultValue: false);
        try
        {
            var result = ControlledWrite.Apply(root, relativePath, content, dryRun, allowOverwrite);
            return JsonResult(JsonSerializer.Serialize(result, WorkspaceSerializer.JsonContext.ControlledWriteResult));
        }
        catch (InvalidOperationException ex)
        {
            throw new McpToolException(ex.Message);
        }
    }

    private McpToolResult ToolExportScripts(JsonObject args)
    {
        var outDir = RequireAllowedPath(RequireString(args, "output_dir"));
        var ws = RequireWorkspace();
        var exportIda = OptionalBool(args, "ida", defaultValue: true);
        var exportGhidra = OptionalBool(args, "ghidra", defaultValue: true);
        var exportHeader = OptionalBool(args, "header", defaultValue: true);
        var exportJson = OptionalBool(args, "json_sidecars", defaultValue: true);

        var summary = AnnotationScriptExporter.Export(ws, outDir, exportIda, exportGhidra, exportHeader, exportJson);
        return JsonResult(JsonSerializer.Serialize(summary, McpJsonContext.Default.ScriptExportSummary));
    }

    private static IReadOnlyList<string> ResolveAllowedRoots(IEnumerable<string>? configured)
    {
        var roots = configured?.Where(r => !string.IsNullOrWhiteSpace(r)).ToList();
        if (roots is null or { Count: 0 })
        {
            var env = EnvSwitches.GetValue(EnvSwitches.McpAllowedRoots);
            roots = string.IsNullOrWhiteSpace(env)
                ? [Directory.GetCurrentDirectory()]
                : [.. env.Split(Path.PathSeparator, StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries)];
        }
        return [.. roots.Select(r => SafePath.ResolveExistingPrefix(r)).Distinct(StringComparer.Ordinal)];
    }

    /// <summary>
    /// Returns the symlink-resolved form of a tool-supplied path when it lies under an allowed
    /// root; otherwise throws. Writes therefore never land outside the roots, including through
    /// a symlinked directory inside a root or <c>..</c> traversal.
    /// </summary>
    private string RequireAllowedPath(string path)
    {
        var resolved = SafePath.ResolveExistingPrefix(path);
        if (!SafePath.IsUnderAnyRoot(_allowedRoots, resolved))
            throw new McpToolException(
                $"Path '{path}' is outside the allowed roots ({string.Join(", ", _allowedRoots)}). " +
                "Set IL2CPPSTUDIO_MCP_ALLOWED_ROOTS to widen MCP file access deliberately.");
        return resolved;
    }

    private Il2CppWorkspace RequireWorkspace() =>
        _workspace ?? throw new McpToolException("No workspace loaded. Call 'load_workspace' first.");

    private static TypeModel ResolveType(Il2CppWorkspace ws, string typeName)
    {
        var types = ws.FindTypes(typeName);
        if (types.Count == 0)
        {
            var suggestions = ws.Model.Types
                .Where(t => t.FullName.Contains(typeName, StringComparison.OrdinalIgnoreCase))
                .Take(8)
                .Select(t => t.FullName);
            var hint = suggestions.Any() ? $" Suggestions: {string.Join(", ", suggestions)}" : "";
            throw new McpToolException($"Type '{typeName}' not found.{hint}");
        }
        if (types.Count > 1)
            throw new McpToolException($"Type '{typeName}' is ambiguous: {string.Join(", ", types.Select(t => $"{t.FullName} [{t.ImageName}]"))}");
        return types[0];
    }

    private static List<MethodModel> ResolveMethods(TypeModel type, string methodName)
    {
        var matches = type.Methods.Where(m => m.Name == methodName || m.DisplaySignature == methodName).ToList();
        if (matches.Count == 0)
            throw new McpToolException($"Method '{methodName}' not found on {type.FullName}. Methods: {string.Join(", ", type.Methods.Select(m => m.Name).Distinct().Take(30))}");
        return matches;
    }

    private static ICSharpCode.Decompiler.CSharp.LanguageVersion? ParseOptionalCSharpVersion(JsonObject args)
    {
        var raw = OptionalString(args, "csharp_version");
        if (string.IsNullOrWhiteSpace(raw)) return null;
        if (!CSharpLanguageVersions.TryParse(raw, out var version))
            throw new McpToolException($"Invalid csharp_version '{raw}'. Supported: {CSharpLanguageVersions.SupportedValuesText}.");
        return version;
    }

    private static CodeView ParseView(string? raw) => (raw ?? "csharp").ToLowerInvariant() switch
    {
        "csharp" or "cs" => CodeView.CSharp,
        "il" => CodeView.Il,
        "cpp" or "c++" => CodeView.Cpp,
        _ => throw new McpToolException($"Invalid view '{raw}'. Expected 'csharp', 'il', or 'cpp'."),
    };

    private static bool MatchesAssembly(string imageName, string? filter)
    {
        if (string.IsNullOrWhiteSpace(filter)) return true;
        var stem = imageName.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? imageName[..^4] : imageName;
        var want = filter.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? filter[..^4] : filter;
        return stem.Equals(want, StringComparison.OrdinalIgnoreCase)
            || imageName.Equals(filter, StringComparison.OrdinalIgnoreCase);
    }

    private static int ClampLimit(int value) => Math.Clamp(value, 1, 500);

    private static string RequireString(JsonObject args, string key)
    {
        if (args[key] is JsonValue v && v.TryGetValue<string>(out var s) && !string.IsNullOrWhiteSpace(s))
            return s;
        throw new McpToolException($"Missing or invalid string parameter '{key}'.");
    }

    private static string? OptionalString(JsonObject args, string key) =>
        args[key] is JsonValue v && v.TryGetValue<string>(out var s) ? s : null;

    private static bool OptionalBool(JsonObject args, string key, bool defaultValue) =>
        args[key] is JsonValue v && v.TryGetValue<bool>(out var b) ? b : defaultValue;

    private static int OptionalInt(JsonObject args, string key, int defaultValue) =>
        args[key] is JsonValue v && v.TryGetValue<int>(out var n) ? n : defaultValue;

    private static readonly HashSet<string> ReadOnlyTools = new(StringComparer.Ordinal)
    {
        "list_assemblies", "search_types", "search_methods", "search_strings", "inspect_type",
        "decompile_type", "decompile_method", "disassemble_method", "find_callers",
        "find_field_refs", "find_string_refs", "census", "evidence_cards", "helpers", "validate",
        "list_switches",
    };

    private static readonly HashSet<string> DestructiveTools = new(StringComparer.Ordinal)
    {
        "export_assembly", "export_scripts", "apply_write",
    };

    private static JsonObject ToolSchema(string name, string description, JsonObject properties, params string[] required)
    {
        var schema = new JsonObject
        {
            ["type"] = "object",
            ["properties"] = properties,
        };
        if (required.Length > 0)
            schema["required"] = new JsonArray(required.Select(r => (JsonNode)JsonValue.Create(r)!).ToArray());

        var readOnly = ReadOnlyTools.Contains(name);
        return new JsonObject
        {
            ["name"] = name,
            ["description"] = description,
            ["inputSchema"] = schema,
            ["outputSchema"] = OutputEnvelopeSchema(),
            ["annotations"] = new JsonObject
            {
                ["readOnlyHint"] = readOnly,
                ["destructiveHint"] = DestructiveTools.Contains(name),
                ["idempotentHint"] = readOnly,
                ["openWorldHint"] = false,
            },
        };
    }

    /// <summary>
    /// Every tool returns this envelope as structuredContent alongside the text content:
    /// the payload under <c>data</c> (null for plain-text tools and errors), exact list
    /// pagination when applicable, truncation metadata for the text cap, and workspace
    /// provenance so agent reports are checkable across sessions.
    /// </summary>
    private static JsonObject OutputEnvelopeSchema() => new()
    {
        ["type"] = "object",
        ["properties"] = new JsonObject
        {
            ["data"] = new JsonObject
            {
                ["description"] = "Tool payload as structured JSON; null for plain-text tools, errors, or when omitted by the response cap (see truncation).",
            },
            ["pagination"] = new JsonObject
            {
                ["type"] = new JsonArray("object", "null"),
                ["description"] = "Exact list pagination: total matches, offset, returned, nextCursor (null when exhausted).",
                ["properties"] = new JsonObject
                {
                    ["total"] = new JsonObject { ["type"] = "integer" },
                    ["offset"] = new JsonObject { ["type"] = "integer" },
                    ["returned"] = new JsonObject { ["type"] = "integer" },
                    ["nextCursor"] = new JsonObject { ["type"] = new JsonArray("string", "null") },
                },
            },
            ["truncation"] = new JsonObject
            {
                ["type"] = "object",
                ["properties"] = new JsonObject
                {
                    ["truncated"] = new JsonObject { ["type"] = "boolean" },
                    ["totalChars"] = new JsonObject { ["type"] = "integer" },
                    ["returnedChars"] = new JsonObject { ["type"] = "integer" },
                    ["capChars"] = new JsonObject { ["type"] = "integer" },
                    ["dataOmitted"] = new JsonObject { ["type"] = "boolean" },
                },
            },
            ["provenance"] = new JsonObject
            {
                ["type"] = "object",
                ["description"] = "Workspace and tool provenance: versions, architecture, input hashes, output hash, non-default switch names (values never reported).",
            },
            ["error"] = new JsonObject
            {
                ["type"] = new JsonArray("object", "null"),
                ["properties"] = new JsonObject
                {
                    ["message"] = new JsonObject { ["type"] = "string" },
                },
            },
        },
        ["required"] = new JsonArray("data", "pagination", "truncation", "provenance", "error"),
    };

    private static JsonObject Props(params (string Name, string Type, string Description)[] items)
    {
        var obj = new JsonObject();
        foreach (var (name, type, desc) in items)
        {
            obj[name] = new JsonObject
            {
                ["type"] = type,
                ["description"] = desc,
            };
        }
        return obj;
    }

    private JsonObject ToolResponse(McpToolResult? result, string? error)
    {
        var text = error ?? result!.Text;
        var capped = CapResponse(text, _maxResponseChars);
        var truncated = capped.Length < text.Length;
        // Structured data duplicates the text payload; when the cap bites, omit it
        // rather than blowing the response budget twice. Pagination is the way back.
        var dataOmitted = truncated && result?.Data is not null;
        var envelope = new JsonObject
        {
            ["data"] = dataOmitted ? null : result?.Data?.DeepClone(),
            ["pagination"] = result?.Pagination is { } page
                ? new JsonObject
                {
                    ["total"] = page.Total,
                    ["offset"] = page.Offset,
                    ["returned"] = page.Returned,
                    ["nextCursor"] = page.NextCursor,
                }
                : null,
            ["truncation"] = new JsonObject
            {
                ["truncated"] = truncated,
                ["totalChars"] = text.Length,
                ["returnedChars"] = capped.Length,
                ["capChars"] = _maxResponseChars,
                ["dataOmitted"] = dataOmitted,
            },
            ["provenance"] = Provenance(text),
            ["error"] = error is null ? null : new JsonObject { ["message"] = error },
        };
        return new JsonObject
        {
            ["content"] = new JsonArray(new JsonObject
            {
                ["type"] = "text",
                ["text"] = capped,
            }),
            ["structuredContent"] = envelope,
            ["isError"] = error is not null,
        };
    }

    private JsonObject Provenance(string outputText)
    {
        var ws = _workspace;
        // Names only, never values: registered switches at a non-default
        // value, plus unknown names (a typo'd switch changes nothing, and
        // provenance is where that becomes visible).
        var switches = EnvSwitches.NonDefaultNames()
            .Concat(EnvSwitches.UnknownNames())
            .OrderBy(k => k, StringComparer.Ordinal)
            .ToList();
        return new JsonObject
        {
            ["toolVersion"] = ToolVersion(),
            ["workspaceLoaded"] = ws is not null,
            ["crossReferences"] = ws?.CrossReferenceCoverage is { } coverage ? new JsonObject
            {
                ["status"] = coverage.Status.ToString(),
                ["decodedBodies"] = coverage.DecodedBodies,
                ["emptyBodies"] = coverage.EmptyBodies,
                ["indirectCalls"] = coverage.IndirectCalls,
                ["unresolvedIndirectCalls"] = coverage.UnresolvedIndirectCalls,
                ["indirectBranches"] = coverage.IndirectBranches,
                ["unresolvedIndirectBranches"] = coverage.UnresolvedIndirectBranches,
            } : null,
            ["workspacePath"] = _workspacePath,
            ["mode"] = ws?.ModeLabel,
            ["unityVersion"] = ws?.Environment.UnityVersion,
            ["metadataVersion"] = ws?.Model.Statistics.Version,
            ["architecture"] = ws?.Binary?.Architecture.ToString(),
            ["format"] = ws?.Binary?.Format.ToString(),
            ["binarySha256"] = _binarySha256,
            ["metadataSha256"] = _metadataSha256,
            ["outputSha256"] = Convert.ToHexString(
                SHA256.HashData(Encoding.UTF8.GetBytes(outputText))).ToLowerInvariant(),
            ["nonDefaultSwitches"] = new JsonArray(
                switches.Select(k => (JsonNode)JsonValue.Create(k)!).ToArray()),
        };
    }

    private static string ToolVersion()
    {
        var ver = typeof(McpServer).Assembly
            .GetCustomAttribute<AssemblyInformationalVersionAttribute>()?.InformationalVersion
            ?? typeof(McpServer).Assembly.GetName().Version?.ToString()
            ?? "2.5.0";
        var plus = ver.IndexOf('+');
        return plus > 0 ? ver[..plus] : ver;
    }

    private static string? HashFileOrNull(string? path)
    {
        if (path is null || !File.Exists(path)) return null;
        try
        {
            using var stream = File.OpenRead(path);
            return Convert.ToHexString(SHA256.HashData(stream)).ToLowerInvariant();
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
        {
            return null;
        }
    }

    private static string SerializeResult(JsonNode? id, JsonObject result) => new JsonObject
    {
        ["jsonrpc"] = "2.0",
        ["id"] = id,
        ["result"] = result,
    }.ToJsonString(WireJson);

    private static string SerializeError(JsonNode? id, int code, string message) => new JsonObject
    {
        ["jsonrpc"] = "2.0",
        ["id"] = id,
        ["error"] = new JsonObject
        {
            ["code"] = code,
            ["message"] = message,
        },
    }.ToJsonString(WireJson);

    public void Dispose()
    {
        _workspace?.Dispose();
        _workspace = null;
        _toolGate.Dispose();
        _logger.Dispose();
    }

    private sealed class McpToolException(string message) : Exception(message);
}
