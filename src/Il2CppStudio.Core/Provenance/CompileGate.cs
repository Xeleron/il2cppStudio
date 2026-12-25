using System.Diagnostics;
using System.Text.RegularExpressions;

namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// Result of compiling reconstructed output. Syntax errors (CS1xxx: the text does not parse)
/// and binding errors (everything else: names/types do not resolve) are counted separately,
/// because they have different owners: syntax is a printer bug, binding is a recovery gap.
/// Fallback/residue counts come from the census and are reported alongside, never folded
/// into the compile verdict.
/// </summary>
public sealed record CompileGateResult(
    bool CompilerAvailable,
    int SyntaxErrors,
    int BindingErrors,
    IReadOnlyList<string> Diagnostics,
    string? Note)
{
    public bool Passed => CompilerAvailable && SyntaxErrors == 0 && BindingErrors == 0;
}

/// <summary>
/// Compile check for reconstructed C# using the SDK's own compiler (csc from the installed
/// .NET SDK, reference assemblies from the targeting pack). No package dependency: the SDK
/// that builds this tool is the compiler that checks its output. This is a gate over a
/// stated corpus, not a claim that arbitrary exports compile.
/// </summary>
public static partial class CompileGate
{
    [GeneratedRegex(@"error (CS\d+):")]
    private static partial Regex ErrorCodeRegex();

    /// <summary>Compiles the given sources (file name → text) as one library.</summary>
    public static CompileGateResult Check(IReadOnlyDictionary<string, string> sources)
    {
        if (FindCompiler() is not { } compiler)
            return new CompileGateResult(false, -1, -1, [],
                "no .NET SDK compiler found (set DOTNET_ROOT or put dotnet on PATH)");

        var dir = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), $"il2cppstudio-compile-gate-{Guid.NewGuid():N}"));
        try
        {
            var files = new List<string>();
            foreach (var (name, text) in sources.OrderBy(s => s.Key, StringComparer.Ordinal))
            {
                var path = Path.Combine(dir.FullName, Path.GetFileName(name));
                File.WriteAllText(path, text);
                files.Add(path);
            }
            var args = new List<string>
            {
                compiler.CscDll,
                "/nologo",
                "/target:library",
                "/langversion:12",
                "/nullable:enable",
                "/nostdlib",
                $"/out:{Path.Combine(dir.FullName, "Synthetic.dll")}",
            };
            foreach (var reference in compiler.References)
                args.Add($"/reference:{reference}");
            args.AddRange(files);

            var start = new ProcessStartInfo(compiler.Dotnet, args)
            {
                RedirectStandardOutput = true,
                RedirectStandardError = true,
                UseShellExecute = false,
                CreateNoWindow = true,
            };
            using var process = Process.Start(start)
                ?? throw new InvalidOperationException("failed to start the SDK compiler");
            var stdout = process.StandardOutput.ReadToEnd();
            var stderr = process.StandardError.ReadToEnd();
            if (!process.WaitForExit(120_000))
            {
                process.Kill(entireProcessTree: true);
                return new CompileGateResult(true, -1, -1, [], "compiler timed out after 120s");
            }

            var syntax = 0;
            var binding = 0;
            var diagnostics = new List<string>();
            foreach (var line in (stdout + stderr).Split('\n'))
            {
                var match = ErrorCodeRegex().Match(line);
                if (!match.Success) continue;
                var code = int.Parse(match.Groups[1].Value.AsSpan(2));
                // CS1xxx is the syntax/parse range; the rest is binding/semantic.
                if (code is >= 1000 and < 2000) syntax++;
                else binding++;
                if (diagnostics.Count < 50) diagnostics.Add(line.Trim());
            }
            return new CompileGateResult(true, syntax, binding, diagnostics,
                process.ExitCode == 0 ? null : $"compiler exited {process.ExitCode}");
        }
        finally
        {
            try { dir.Delete(recursive: true); } catch { /* temp cleanup is best-effort */ }
        }
    }

    private sealed record Compiler(string Dotnet, string CscDll, IReadOnlyList<string> References);

    private static Compiler? FindCompiler()
    {
        foreach (var root in DotnetRoots())
        {
            var sdkDir = Path.Combine(root, "sdk");
            if (!Directory.Exists(sdkDir)) continue;
            var csc = Directory.EnumerateDirectories(sdkDir)
                .OrderByDescending(d => d, StringComparer.Ordinal)
                .Select(d => Path.Combine(d, "Roslyn", "bincore", "csc.dll"))
                .FirstOrDefault(File.Exists);
            if (csc is null) continue;
            var refDir = Path.Combine(root, "packs", "Microsoft.NETCore.App.Ref");
            if (!Directory.Exists(refDir)) continue;
            var references = Directory.EnumerateDirectories(refDir)
                .OrderByDescending(d => d, StringComparer.Ordinal)
                .Select(d => Path.Combine(d, "ref"))
                .Where(Directory.Exists)
                .SelectMany(d => Directory.EnumerateDirectories(d))
                .OrderByDescending(d => d, StringComparer.Ordinal)
                .Select(d => new[]
                {
                    Path.Combine(d, "System.Runtime.dll"),
                    Path.Combine(d, "System.Console.dll"),
                    Path.Combine(d, "System.Runtime.InteropServices.dll"),
                    Path.Combine(d, "netstandard.dll"),
                })
                .FirstOrDefault(paths => paths.All(File.Exists));
            if (references is null) continue;
            var dotnet = Path.Combine(root, OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet");
            return new Compiler(File.Exists(dotnet) ? dotnet : "dotnet", csc, references);
        }
        return null;
    }

    private static IEnumerable<string> DotnetRoots()
    {
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        string?[] candidates =
        [
            Environment.GetEnvironmentVariable("DOTNET_ROOT"),
            Environment.ProcessPath is { } processPath ? Path.GetDirectoryName(processPath) : null,
            // The runtime directory is <root>/shared/Microsoft.NETCore.App/<version>.
            Path.GetDirectoryName(Path.GetDirectoryName(Path.GetDirectoryName(
                typeof(object).Assembly.Location))),
        ];
        foreach (var candidate in candidates)
            if (!string.IsNullOrEmpty(candidate) && seen.Add(candidate))
                yield return candidate;
        var path = Environment.GetEnvironmentVariable("PATH") ?? "";
        foreach (var entry in path.Split(Path.PathSeparator))
        {
            if (string.IsNullOrWhiteSpace(entry)) continue;
            var dotnet = Path.Combine(entry, OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet");
            if (File.Exists(dotnet) && seen.Add(entry)) yield return entry;
        }
    }
}
