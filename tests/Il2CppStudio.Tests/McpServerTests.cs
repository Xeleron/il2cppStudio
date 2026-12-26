using System.Text.Json.Nodes;
using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

/// <summary>Protocol and tool tests for the built-in stdio JSON-RPC 2.0 MCP server.</summary>
public sealed class McpServerTests
{
    private static JsonNode ParseLine(string line) =>
        JsonNode.Parse(line) ?? throw new InvalidOperationException("Expected non-null JSON node.");

    [Fact]
    public void Protocol_Lifecycle_And_ToolsList_WorkOverStdioStreams()
    {
        using var server = new McpServer();
        var input = new StringReader(string.Join('\n',
            """{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","clientInfo":{"name":"test","version":"1.0"}}}""",
            """{"jsonrpc":"2.0","method":"notifications/initialized"}""",
            """{"jsonrpc":"2.0","id":2,"method":"ping"}""",
            """{"jsonrpc":"2.0","id":3,"method":"tools/list"}""",
            """{"jsonrpc":"2.0","id":4,"method":"unknown/method"}""",
            "{not-valid-json") + "\n");
        var output = new StringWriter();

        server.Run(input, output);

        var lines = output.ToString()
            .Split(['\r', '\n'], StringSplitOptions.RemoveEmptyEntries);
        Assert.Equal(5, lines.Length);

        var init = ParseLine(lines[0]);
        Assert.Equal(1, init["id"]!.GetValue<int>());
        Assert.Equal("2024-11-05", init["result"]!["protocolVersion"]!.GetValue<string>());
        Assert.Equal("il2cppstudio", init["result"]!["serverInfo"]!["name"]!.GetValue<string>());
        Assert.NotNull(init["result"]!["capabilities"]!["tools"]);

        var ping = ParseLine(lines[1]);
        Assert.Equal(2, ping["id"]!.GetValue<int>());
        Assert.NotNull(ping["result"]);

        var toolsList = ParseLine(lines[2]);
        Assert.Equal(3, toolsList["id"]!.GetValue<int>());
        var toolNames = toolsList["result"]!["tools"]!.AsArray()
            .Select(t => t!["name"]!.GetValue<string>())
            .ToHashSet(StringComparer.Ordinal);
        string[] expected =
        [
            "load_workspace", "list_assemblies", "search_types", "search_methods",
            "search_strings", "inspect_type", "decompile_type", "decompile_method",
            "disassemble_method", "export_assembly",
            "find_callers", "find_field_refs", "find_string_refs", "census", "export_scripts",
        ];
        foreach (var name in expected)
            Assert.Contains(name, toolNames);

        var unknown = ParseLine(lines[3]);
        Assert.Equal(-32601, unknown["error"]!["code"]!.GetValue<int>());

        var parseErr = ParseLine(lines[4]);
        Assert.Equal(-32700, parseErr["error"]!["code"]!.GetValue<int>());
    }

    [Fact]
    public void ToolCall_BeforeWorkspaceLoaded_ReturnsIsErrorTrue()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage("""{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"list_assemblies","arguments":{}}}""");
        Assert.NotNull(raw);
        var resp = ParseLine(raw);
        Assert.True(resp["result"]!["isError"]!.GetValue<bool>());
        Assert.Contains("No workspace loaded", resp["result"]!["content"]![0]!["text"]!.GetValue<string>());
    }

    [Fact]
    public void BomPrefixedJsonLine_IsHandledCleanly()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage("\uFEFF{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"ping\"}");
        Assert.NotNull(raw);
        var resp = ParseLine(raw);
        Assert.Equal(7, resp["id"]!.GetValue<int>());
        Assert.NotNull(resp["result"]);
    }

    [Fact]
    public void EndToEnd_AllTenTools_WorkAgainstWorkspace()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31));
        var gamePath = build.Root;

        var exportDir = Path.Combine(Path.GetTempPath(), $"il2cpp_mcp_test_{Guid.NewGuid():N}");
        // MCP file access is confined to allowed roots; configure them explicitly for the fixture.
        using var server = new McpServer(allowedRoots: [gamePath!, Path.GetTempPath()]);
        try
        {
            string CallTool(int id, string name, JsonObject args)
            {
                var req = new JsonObject
                {
                    ["jsonrpc"] = "2.0",
                    ["id"] = id,
                    ["method"] = "tools/call",
                    ["params"] = new JsonObject
                    {
                        ["name"] = name,
                        ["arguments"] = args,
                    },
                };
                var raw = server.HandleMessage(req.ToJsonString());
                Assert.NotNull(raw);
                var resp = ParseLine(raw);
                var result = resp["result"]!;
                Assert.False(result["isError"]!.GetValue<bool>(), $"Tool '{name}' failed: {result["content"]![0]!["text"]!.GetValue<string>()}");
                return result["content"]![0]!["text"]!.GetValue<string>();
            }

            var loaded = CallTool(1, "load_workspace", new JsonObject
            {
                ["path"] = gamePath,
                ["substitute_bcl"] = true,
                ["no_backup"] = true,
            });
            Assert.Contains("assemblies", loaded);

            var assemblies = CallTool(2, "list_assemblies", new JsonObject());
            Assert.Contains("Assembly-CSharp", assemblies);

            var types = CallTool(3, "search_types", new JsonObject { ["query"] = "Player", ["assembly"] = "Assembly-CSharp" });
            Assert.Contains("Game.Player", types);

            var methods = CallTool(4, "search_methods", new JsonObject { ["query"] = "CallRun", ["type"] = "Game.Player" });
            Assert.Contains("Game.Player", methods);
            Assert.Contains("\"method\": \"CallRun\"", methods);

            var strings = CallTool(5, "search_strings", new JsonObject { ["query"] = SyntheticWorkspaceFixture.Literal });
            Assert.Contains(SyntheticWorkspaceFixture.Literal, strings);

            var inspected = CallTool(6, "inspect_type", new JsonObject { ["type"] = "Game.Player" });
            Assert.Contains("\"name\": \"hp\"", inspected);

            var decompiledType = CallTool(7, "decompile_type", new JsonObject { ["type"] = "Game.Player", ["view"] = "csharp" });
            Assert.Contains("class Player", decompiledType);

            var decompiledMethod = CallTool(8, "decompile_method", new JsonObject { ["type"] = "Game.Player", ["method"] = "CallRun", ["view"] = "csharp" });
            Assert.Contains("Run(7)", decompiledMethod);

            var disasm = CallTool(9, "disassemble_method", new JsonObject { ["type"] = "Game.Player", ["method"] = "Run" });
            Assert.Contains("push", disasm);
            Assert.Contains(SyntheticWorkspaceFixture.Literal, disasm);

            var exported = CallTool(10, "export_assembly", new JsonObject
            {
                ["assembly"] = "Assembly-CSharp",
                ["output_dir"] = exportDir,
                ["include_il"] = false,
            });
            Assert.Contains("Assembly-CSharp", exported);
            Assert.True(File.Exists(Path.Combine(exportDir, "export-summary.json")));

            var callers = CallTool(11, "find_callers", new JsonObject
            {
                ["type_name"] = "Game.Player",
                ["method_name"] = "Run",
            });
            Assert.Contains("CallRun", callers);

            var fieldRefs = CallTool(12, "find_field_refs", new JsonObject
            {
                ["type_name"] = "Game.Player",
                ["field_name"] = "hp",
            });
            Assert.Contains("Run", fieldRefs);

            var stringRefs = CallTool(13, "find_string_refs", new JsonObject
            {
                ["query"] = SyntheticWorkspaceFixture.Literal,
            });
            Assert.Contains(SyntheticWorkspaceFixture.Literal, stringRefs);

            var scriptsDir = Path.Combine(exportDir, "scripts");
            var scripts = CallTool(14, "export_scripts", new JsonObject
            {
                ["output_dir"] = scriptsDir,
            });
            Assert.Contains("ida_il2cpp.py", scripts);
            Assert.True(File.Exists(Path.Combine(scriptsDir, "ida_il2cpp.py")));
            Assert.True(File.Exists(Path.Combine(scriptsDir, "ghidra_il2cpp.py")));
        }
        finally
        {
            if (Directory.Exists(exportDir))
                Directory.Delete(exportDir, recursive: true);
        }
    }

    [Fact]
    public void ToolResponse_IsCappedWithTruncationNotice()
    {
        var capped = McpServer.CapResponse(new string('x', 10_000), 500);
        Assert.True(capped.Length <= 500, $"capped length {capped.Length}");
        Assert.Contains("truncated: response was 10000 characters, cap is 500", capped);
        Assert.Equal("short", McpServer.CapResponse("short", 500));

        using var server = new McpServer(maxResponseChars: 80);
        var raw = server.HandleMessage(
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"no_such_tool_with_a_long_name_to_force_truncation_padding_padding_padding_padding_padding_padding","arguments":{}}}""");
        var text = ParseLine(raw!)["result"]!["content"]![0]!["text"]!.GetValue<string>();
        Assert.True(text.Length <= 80, $"response length {text.Length}: {text}");
        Assert.Contains("truncated", text);
    }

    [Fact]
    public void ToolCall_TimesOutAndNextCallWaitsForIsolation()
    {
        using var gate = new SemaphoreSlim(1, 1);
        using var started = new ManualResetEventSlim();
        using var release = new ManualResetEventSlim();
        var (text, isError) = McpServer.RunBounded(
            () => { started.Set(); release.Wait(TimeSpan.FromSeconds(30)); return "done"; },
            TimeSpan.FromMilliseconds(100), gate);
        Assert.True(isError);
        Assert.Contains("timed out", text);
        Assert.True(started.IsSet);

        // The timed-out work still holds the gate: a second call cannot start (and so
        // cannot race the workspace) until the first actually finishes.
        var (secondText, secondError) = McpServer.RunBounded(
            () => "second", TimeSpan.FromMilliseconds(100), gate);
        Assert.True(secondError);
        Assert.Contains("still running", secondText);

        release.Set();
        var (thirdText, thirdError) = McpServer.RunBounded(
            () => "third", TimeSpan.FromSeconds(30), gate);
        Assert.False(thirdError);
        Assert.Equal("third", thirdText);
    }

    [Fact]
    public void CensusTool_BeforeWorkspaceLoaded_ReturnsIsErrorTrue()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage(
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"census","arguments":{}}}""");
        var resp = ParseLine(raw!);
        Assert.True(resp["result"]!["isError"]!.GetValue<bool>());
        Assert.Contains("No workspace loaded", resp["result"]!["content"]![0]!["text"]!.GetValue<string>());
    }

    [Fact]
    public void ToolsList_CarriesAnnotationsOutputSchemaAndParityTools()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage(
            """{"jsonrpc":"2.0","id":1,"method":"tools/list"}""");
        var tools = ParseLine(raw!)["result"]!["tools"]!.AsArray()
            .ToDictionary(t => t!["name"]!.GetValue<string>(), t => t!);
        Assert.Contains("helpers", tools.Keys);
        Assert.Contains("list_switches", tools.Keys);
        Assert.True(tools["list_switches"]["annotations"]!["readOnlyHint"]!.GetValue<bool>());
        Assert.False(tools["list_switches"]["annotations"]!["destructiveHint"]!.GetValue<bool>());
        Assert.Contains("validate", tools.Keys);
        foreach (var tool in tools.Values)
        {
            Assert.Equal("object", tool["outputSchema"]!["type"]!.GetValue<string>());
            Assert.NotNull(tool["annotations"]!["readOnlyHint"]);
            Assert.False(tool["annotations"]!["openWorldHint"]!.GetValue<bool>());
        }
        Assert.True(tools["census"]["annotations"]!["readOnlyHint"]!.GetValue<bool>());
        Assert.True(tools["helpers"]["annotations"]!["readOnlyHint"]!.GetValue<bool>());
        Assert.True(tools["validate"]["annotations"]!["readOnlyHint"]!.GetValue<bool>());
        Assert.False(tools["apply_write"]["annotations"]!["readOnlyHint"]!.GetValue<bool>());
        Assert.True(tools["apply_write"]["annotations"]!["destructiveHint"]!.GetValue<bool>());
        Assert.NotNull(tools["search_types"]["inputSchema"]!["properties"]!["cursor"]);
    }

    [Fact]
    public void ListSwitchesTool_ListsRegistryWithoutValuesOrWorkspace()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage(
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"list_switches","arguments":{}}}""");
        var result = ParseLine(raw!)["result"]!;
        Assert.False(result["isError"]!.GetValue<bool>());
        var switches = result["structuredContent"]!["data"]!["switches"]!.AsArray();
        Assert.Equal(EnvSwitches.All.Count, switches.Count);
        var names = switches.Select(s => s!["name"]!.GetValue<string>()).ToList();
        Assert.Contains(EnvSwitches.NoCache, names);
        Assert.Contains(EnvSwitches.McpAllowedRoots, names);
        Assert.All(switches, s => Assert.NotNull(s!["state"]));
    }

    [Fact]
    public void ToolError_CarriesStructuredEnvelopeWithProvenance()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage(
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"helpers","arguments":{}}}""");
        var result = ParseLine(raw!)["result"]!;
        Assert.True(result["isError"]!.GetValue<bool>());
        var envelope = result["structuredContent"]!;
        Assert.Null(envelope["data"]);
        Assert.Null(envelope["pagination"]);
        Assert.Contains("No workspace loaded", envelope["error"]!["message"]!.GetValue<string>());
        Assert.False(envelope["truncation"]!["truncated"]!.GetValue<bool>());
        Assert.False(envelope["provenance"]!["workspaceLoaded"]!.GetValue<bool>());
        Assert.NotNull(envelope["provenance"]!["outputSha256"]);
        Assert.NotNull(envelope["provenance"]!["nonDefaultSwitches"]);
    }

    [Fact]
    public void ValidateTool_ReportsSyntaxVerdictAndConfinesPath()
    {
        var root = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), "mcp-validate-" + Guid.NewGuid().ToString("N")));
        try
        {
            File.WriteAllText(Path.Combine(root.FullName, "Clean.cs"),
                "public static class Clean { public static int Add(int a, int b) => a + b; }\n");
            using var server = new McpServer(allowedRoots: [root.FullName]);
            var req = new JsonObject
            {
                ["jsonrpc"] = "2.0",
                ["id"] = 1,
                ["method"] = "tools/call",
                ["params"] = new JsonObject
                {
                    ["name"] = "validate",
                    ["arguments"] = new JsonObject { ["path"] = root.FullName, ["strict"] = true },
                },
            };
            var result = ParseLine(server.HandleMessage(req.ToJsonString())!)["result"]!;
            Assert.False(result["isError"]!.GetValue<bool>());
            var data = result["structuredContent"]!["data"]!;
            Assert.Equal(1, data["Files"]!.GetValue<int>());
            Assert.Equal(0, data["SyntaxErrors"]!.GetValue<int>());
            Assert.True(data["passed"]!.GetValue<bool>());
            Assert.Contains("VALIDATE STRICT", data["verdict"]!.GetValue<string>());

            var outside = new JsonObject
            {
                ["jsonrpc"] = "2.0",
                ["id"] = 2,
                ["method"] = "tools/call",
                ["params"] = new JsonObject
                {
                    ["name"] = "validate",
                    ["arguments"] = new JsonObject { ["path"] = Path.GetTempPath() },
                },
            };
            var denied = ParseLine(server.HandleMessage(outside.ToJsonString())!)["result"]!;
            Assert.True(denied["isError"]!.GetValue<bool>());
            Assert.Contains("outside the allowed roots",
                denied["structuredContent"]!["error"]!["message"]!.GetValue<string>());
        }
        finally
        {
            root.Delete(recursive: true);
        }
    }

    [Fact]
    public void InvalidCursor_IsRejectedNotSilentlyRestarted()
    {
        using var server = new McpServer();
        var raw = server.HandleMessage(
            """{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"search_types","arguments":{"query":"x","cursor":"bogus"}}}""");
        var result = ParseLine(raw!)["result"]!;
        Assert.True(result["isError"]!.GetValue<bool>());
        Assert.Contains("Invalid cursor",
            result["structuredContent"]!["error"]!["message"]!.GetValue<string>());
    }
}
