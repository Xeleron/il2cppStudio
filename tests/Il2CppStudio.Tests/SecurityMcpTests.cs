using System.IO.Compression;
using System.Text;
using System.Text.Json.Nodes;
using System.Xml.Linq;
using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.Services;

namespace Il2CppStudio.Tests;

/// <summary>Hostile-input regression tests using only synthetic names and fixtures.</summary>
public sealed class SecurityMcpTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), "synthetic-sec-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(dir);
        return dir;
    }

    // ---- (c) MCP confinement ----

    private static string ToolText(McpServer server, string name, JsonObject args)
    {
        var req = new JsonObject
        {
            ["jsonrpc"] = "2.0", ["id"] = 1, ["method"] = "tools/call",
            ["params"] = new JsonObject { ["name"] = name, ["arguments"] = args },
        };
        var resp = JsonNode.Parse(server.HandleMessage(req.ToJsonString())!)!;
        return resp["result"]!["content"]![0]!["text"]!.GetValue<string>();
    }

    [Fact]
    public void Mcp_LoadAndExport_OutsideAllowedRoots_AreRejected()
    {
        var root = TempDir();
        var outside = TempDir();
        try
        {
            using var server = new McpServer(allowedRoots: [root]);
            var load = ToolText(server, "load_workspace", new JsonObject { ["path"] = outside });
            Assert.Contains("outside the allowed roots", load);
            var export = ToolText(server, "export_assembly", new JsonObject
            {
                ["assembly"] = "Synthetic", ["output_dir"] = Path.Combine(outside, "out"),
            });
            Assert.Contains("outside the allowed roots", export);
            var scripts = ToolText(server, "export_scripts", new JsonObject
            {
                ["output_dir"] = Path.Combine(root, "..", Path.GetFileName(outside), "scripts"),
            });
            Assert.Contains("outside the allowed roots", scripts);
        }
        finally { Directory.Delete(root, true); Directory.Delete(outside, true); }
    }

    [Fact]
    public void Mcp_SymlinkInsideRootPointingOutside_IsRejected()
    {
        if (OperatingSystem.IsWindows()) return;
        var root = TempDir();
        var outside = TempDir();
        try
        {
            var link = Path.Combine(root, "link");
            Directory.CreateSymbolicLink(link, outside);
            using var server = new McpServer(allowedRoots: [root]);
            var load = ToolText(server, "load_workspace", new JsonObject { ["path"] = link });
            Assert.Contains("outside the allowed roots", load);
            var export = ToolText(server, "export_scripts", new JsonObject
            {
                ["output_dir"] = Path.Combine(link, "scripts"),
            });
            Assert.Contains("outside the allowed roots", export);
        }
        finally { Directory.Delete(root, true); Directory.Delete(outside, true); }
    }

    [Fact]
    public void Mcp_NonStringMethod_DoesNotCrashServer()
    {
        using var server = new McpServer(allowedRoots: [Path.GetTempPath()]);
        var raw = server.HandleMessage("""{"jsonrpc":"2.0","id":1,"method":123}""");
        Assert.NotNull(raw);
        Assert.Contains("error", raw);
        var ping = server.HandleMessage("""{"jsonrpc":"2.0","id":2,"method":"ping"}""");
        Assert.Contains("result", ping!);
    }


}
