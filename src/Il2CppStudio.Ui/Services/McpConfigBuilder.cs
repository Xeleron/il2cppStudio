using System.Text;
using System.Text.Json;

namespace Il2CppStudio.Gui.Services;

/// <summary>
/// Builds an AOT-safe, properly escaped <c>mcpServers</c> JSON configuration snippet
/// for Antigravity, Claude Desktop/Code, and Cursor pointing at <c>Il2CppStudio.Cli</c>.
/// </summary>
public static class McpConfigBuilder
{
    public static string BuildJson(string cliPath)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(cliPath);

        using var buffer = new MemoryStream();
        using (var writer = new Utf8JsonWriter(buffer, new JsonWriterOptions { Indented = true }))
        {
            writer.WriteStartObject();
            writer.WriteStartObject("mcpServers");
            writer.WriteStartObject("il2cppstudio");
            writer.WriteString("command", cliPath);
            writer.WriteStartArray("args");
            writer.WriteStringValue("mcp");
            writer.WriteEndArray();
            writer.WriteEndObject();
            writer.WriteEndObject();
            writer.WriteEndObject();
        }
        return Encoding.UTF8.GetString(buffer.ToArray());
    }

    public static (string CliPath, bool FoundOnDisk) ResolveCliPath(
        string? baseDirectory = null,
        bool? isWindows = null,
        string? pathEnv = null)
    {
        var win = isWindows ?? OperatingSystem.IsWindows();
        var useDefaultBase = string.IsNullOrWhiteSpace(baseDirectory);
        var baseDir = useDefaultBase ? AppContext.BaseDirectory : baseDirectory!;
        string[] candidateNames = win
            ? ["il2cppstudio.exe", "Il2CppStudio.Cli.exe"]
            : ["il2cppstudio", "Il2CppStudio.Cli"];

        // 1. Same directory as the GUI binary (e.g., local release.cmd dist/<rid>/).
        if (FindInDirectory(baseDir, candidateNames) is { } sameDir)
            return (sameDir, true);

        // 2. Sibling portable CLI archive folder (e.g., il2cppstudio-gui-<tag>-<rid> -> il2cppstudio-cli-<tag>-<rid>).
        var trimmedBase = baseDir.TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar);
        var baseDirName = Path.GetFileName(trimmedBase);
        var parentDir = Directory.GetParent(trimmedBase);
        if (parentDir is { Exists: true })
        {
            if (baseDirName.Contains("-gui-", StringComparison.OrdinalIgnoreCase))
            {
                var exactSibling = Path.Combine(
                    parentDir.FullName,
                    baseDirName.Replace("-gui-", "-cli-", StringComparison.OrdinalIgnoreCase));
                if (FindInDirectory(exactSibling, candidateNames) is { } exactMatch)
                    return (exactMatch, true);
            }

            try
            {
                foreach (var sibling in parentDir.EnumerateDirectories())
                {
                    if (!sibling.Name.StartsWith("il2cppstudio-cli", StringComparison.OrdinalIgnoreCase))
                        continue;
                    if (FindInDirectory(sibling.FullName, candidateNames) is { } siblingMatch)
                        return (siblingMatch, true);
                }
            }
            catch
            {
                // Ignore unreadable parent directories.
            }
        }

        // 3. Dev-tree layout (walk up from bin/<Config>/net11.0 to locate src/Il2CppStudio.Cli/bin/<Config>/net11.0).
        var preferDebug = baseDir.Contains($"{Path.DirectorySeparatorChar}Debug{Path.DirectorySeparatorChar}", StringComparison.OrdinalIgnoreCase)
            || baseDir.EndsWith($"{Path.DirectorySeparatorChar}Debug", StringComparison.OrdinalIgnoreCase)
            || baseDir.Contains("/Debug/", StringComparison.OrdinalIgnoreCase)
            || baseDir.EndsWith("/Debug", StringComparison.OrdinalIgnoreCase);
        string[] configs = preferDebug ? ["Debug", "Release"] : ["Release", "Debug"];

        var probe = parentDir;
        if (Directory.Exists(trimmedBase))
            probe = new DirectoryInfo(trimmedBase);
        for (var depth = 0; probe is not null && depth < 8; depth++, probe = probe.Parent)
        {
            var cliBin = Path.Combine(probe.FullName, "src", "Il2CppStudio.Cli", "bin");
            if (!Directory.Exists(cliBin)) continue;
            foreach (var cfg in configs)
            {
                var cfgDir = Path.Combine(cliBin, cfg, "net11.0");
                if (FindInDirectory(cfgDir, candidateNames) is { } devMatch)
                    return (devMatch, true);
            }
        }

        // 4. PATH lookup (only when pathEnv is supplied explicitly or when resolving for the live app).
        var effectivePath = pathEnv ?? (useDefaultBase ? Environment.GetEnvironmentVariable("PATH") : null);
        if (!string.IsNullOrWhiteSpace(effectivePath))
        {
            var separator = win ? ';' : ':';
            foreach (var entry in effectivePath.Split(separator, StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries))
            {
                if (FindInDirectory(entry, candidateNames) is { } pathMatch)
                    return (pathMatch, true);
            }
        }

        return ("il2cppstudio", false);
    }

    private static string? FindInDirectory(string directory, string[] candidateNames)
    {
        if (string.IsNullOrWhiteSpace(directory) || !Directory.Exists(directory))
            return null;
        foreach (var name in candidateNames)
        {
            var full = Path.Combine(directory, name);
            if (File.Exists(full))
                return Path.GetFullPath(full);
        }
        return null;
    }
}
