using System.Text.Json;
using Il2CppStudio.Gui.Services;
using Il2CppStudio.Gui.ViewModels;

namespace Il2CppStudio.Tests;

public sealed class McpConfigBuilderTests
{
    [Fact]
    public void BuildJson_EscapesWindowsPathAndEmitsMcpSubcommand()
    {
        const string cliPath = @"C:\Tools\Il2CppStudio\bin\il2cppstudio.exe";
        var json = McpConfigBuilder.BuildJson(cliPath);

        using var doc = JsonDocument.Parse(json);
        var server = doc.RootElement.GetProperty("mcpServers").GetProperty("il2cppstudio");
        Assert.Equal(cliPath, server.GetProperty("command").GetString());
        var args = server.GetProperty("args");
        Assert.Equal(1, args.GetArrayLength());
        Assert.Equal("mcp", args[0].GetString());
    }

    [Fact]
    public void BuildJson_HandlesUnixPath_AndRejectsWhitespace()
    {
        const string cliPath = "/opt/il2cppstudio/il2cppstudio";
        var json = McpConfigBuilder.BuildJson(cliPath);

        using var doc = JsonDocument.Parse(json);
        var server = doc.RootElement.GetProperty("mcpServers").GetProperty("il2cppstudio");
        Assert.Equal(cliPath, server.GetProperty("command").GetString());
        Assert.Equal("mcp", server.GetProperty("args")[0].GetString());

        Assert.Throws<ArgumentException>(() => McpConfigBuilder.BuildJson(""));
        Assert.Throws<ArgumentException>(() => McpConfigBuilder.BuildJson("   "));
    }

    [Fact]
    public void ResolveCliPath_FindsSameDirectory_SiblingPortable_DevTree_AndFallback()
    {
        var root = Path.Combine(Path.GetTempPath(), $"il2cpp_mcp_cfg_{Guid.NewGuid():N}");
        try
        {
            var winName = OperatingSystem.IsWindows() ? "il2cppstudio.exe" : "il2cppstudio";
            var isWin = OperatingSystem.IsWindows();

            // 1. Same directory as GUI.
            var sameDir = Path.Combine(root, "same");
            Directory.CreateDirectory(sameDir);
            var sameExe = Path.Combine(sameDir, winName);
            File.WriteAllText(sameExe, "");
            var (p1, f1) = McpConfigBuilder.ResolveCliPath(sameDir, isWindows: isWin, pathEnv: "");
            Assert.True(f1);
            Assert.Equal(Path.GetFullPath(sameExe), p1);

            // 2. Sibling portable CLI archive folder (-gui- -> -cli-).
            var portableRoot = Path.Combine(root, "portable");
            var guiDir = Path.Combine(portableRoot, "il2cppstudio-gui-v2.5.0-win-x64");
            var cliDir = Path.Combine(portableRoot, "il2cppstudio-cli-v2.5.0-win-x64");
            Directory.CreateDirectory(guiDir);
            Directory.CreateDirectory(cliDir);
            var siblingExe = Path.Combine(cliDir, winName);
            File.WriteAllText(siblingExe, "");
            var (p2, f2) = McpConfigBuilder.ResolveCliPath(guiDir, isWindows: isWin, pathEnv: "");
            Assert.True(f2);
            Assert.Equal(Path.GetFullPath(siblingExe), p2);

            // 3. Dev-tree layout (src/Il2CppStudio.Cli/bin/Release/net11.0).
            var repoRoot = Path.Combine(root, "repo");
            var devGuiDir = Path.Combine(repoRoot, "src", "Il2CppStudio.Gui", "bin", "Release", "net11.0");
            var devCliDir = Path.Combine(repoRoot, "src", "Il2CppStudio.Cli", "bin", "Release", "net11.0");
            Directory.CreateDirectory(devGuiDir);
            Directory.CreateDirectory(devCliDir);
            var devExe = Path.Combine(devCliDir, winName);
            File.WriteAllText(devExe, "");
            var (p3, f3) = McpConfigBuilder.ResolveCliPath(devGuiDir, isWindows: isWin, pathEnv: "");
            Assert.True(f3);
            Assert.Equal(Path.GetFullPath(devExe), p3);

            // 4. Fallback when nothing exists on disk or PATH.
            var emptyDir = Path.Combine(root, "empty");
            Directory.CreateDirectory(emptyDir);
            var (p4, f4) = McpConfigBuilder.ResolveCliPath(emptyDir, isWindows: isWin, pathEnv: "");
            Assert.False(f4);
            Assert.Equal("il2cppstudio", p4);
        }
        finally
        {
            if (Directory.Exists(root))
                Directory.Delete(root, recursive: true);
        }
    }

    [Fact]
    public async Task MainViewModel_CopyMcpConfigCommand_CopiesValidJsonAndUpdatesStatus()
    {
        var ui = new CapturingClipboardUiServices();
        using var vm = new MainViewModel { Ui = ui };

        await vm.CopyMcpConfigCommand.ExecuteAsync(null);

        Assert.NotNull(ui.LastClipboardText);
        using var doc = JsonDocument.Parse(ui.LastClipboardText!);
        var server = doc.RootElement.GetProperty("mcpServers").GetProperty("il2cppstudio");
        Assert.False(string.IsNullOrWhiteSpace(server.GetProperty("command").GetString()));
        Assert.Equal("mcp", server.GetProperty("args")[0].GetString());
        Assert.Contains("Copied MCP config", vm.Status, StringComparison.Ordinal);
    }

    private sealed class CapturingClipboardUiServices : IUiServices
    {
        public string? LastClipboardText { get; private set; }

        public Task<string?> PickFolderAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickBinaryFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickMetadataFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickKeysetFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<InstalledAndroidApp?> PickInstalledAppAsync() => Task.FromResult<InstalledAndroidApp?>(null);
        public Task<string?> PromptTextAsync(string title, string message, string watermark, bool maskInput = false) => Task.FromResult<string?>(null);
        public Task<string?> SaveFileAsync(string title, string suggestedName, string extension) => Task.FromResult<string?>(null);
        public Task<string?> SaveTextFileAsync(string title, string suggestedName, string extension, string content) => Task.FromResult<string?>(null);
        public Task SetClipboardAsync(string text) { LastClipboardText = text; return Task.CompletedTask; }
        public Task ShowBootConfigDialogAsync(BootConfigViewModel vm) => Task.CompletedTask;
        public void Post(Action action) => action();
    }
}
