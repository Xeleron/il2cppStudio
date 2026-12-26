using System.Diagnostics;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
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

    /// <summary>Binding/syntax error counts by compiler code (e.g. CS0433 duplicate type), ordinal-sorted.</summary>
    public IReadOnlyDictionary<string, int> ErrorsByCode { get; init; } =
        new Dictionary<string, int>();

    /// <summary>References actually passed to the compiler after corlib dedupe.</summary>
    public int ReferencesUsed { get; init; }

    /// <summary>
    /// Reference file names dropped as duplicates (same simple name, or a second
    /// core-library identity) before compiling, so the dedupe is stated, not silent.
    /// </summary>
    public IReadOnlyList<string> DroppedDuplicateReferences { get; init; } = [];
}

/// <summary>
/// User-facing validation of an exported C# tree: syntax and binding errors separated,
/// fallback/residue markers counted alongside (never folded into the syntax verdict),
/// and the reference set stated. <see cref="Passed"/> is the default verdict (syntax
/// clean); strict mode additionally fails on binding errors and any fallback marker.
/// </summary>
public sealed record ValidateResult(
    int Files,
    bool CompilerAvailable,
    int SyntaxErrors,
    int BindingErrors,
    int FallbackMarkers,
    int ThrowNullBodies,
    int ReferencesUsed,
    IReadOnlyList<string> Diagnostics,
    string? Note)
{
    /// <summary>Total source lines across validated files (compactness numerator).</summary>
    public long SourceLines { get; init; }

    /// <summary>Error counts by compiler code, so a binding total names its dominant class.</summary>
    public IReadOnlyDictionary<string, int> ErrorsByCode { get; init; } =
        new Dictionary<string, int>();

    /// <summary>Duplicate references dropped before compiling (see CompileGateResult).</summary>
    public IReadOnlyList<string> DroppedDuplicateReferences { get; init; } = [];

    public bool Passed => CompilerAvailable && SyntaxErrors == 0;

    public bool StrictPassed => Passed && BindingErrors == 0
        && FallbackMarkers == 0 && ThrowNullBodies == 0;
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

    [GeneratedRegex(@"NativeIntrinsics\.(Asm|Stmt|CallNative|Reinterpret|AsRef|AsPointer)\b")]
    private static partial Regex FallbackRegex();

    [GeneratedRegex(@"throw\s+null\s*;")]
    private static partial Regex ThrowNullRegex();

    /// <summary>
    /// Validates every <c>.cs</c> file under <paramref name="directory"/> (excluding
    /// <c>obj</c>/<c>bin</c>/<c>_checkpoint</c>/<c>.snapshots</c>) as one library.
    /// References: explicit <paramref name="referencePaths"/> when given, else every DLL
    /// under <c>_references/</c> in the tree. The SDK targeting pack is added only when
    /// that set carries no core library of its own: an exported tree references the
    /// Unity BCL corlib (mscorlib / System.Private.CoreLib), and layering the SDK pack
    /// (System.Runtime/netstandard facades over a second corlib) on top makes every
    /// predefined type ambiguous (CS0433 duplicate-corlib). One corlib identity wins —
    /// the exported one — mirroring the generated project's NoStdLib reference set.
    /// Duplicate simple names and duplicate corlib identities keep the first in ordinal
    /// path order and are reported as dropped; the count actually passed to the
    /// compiler is reported so a binding total is never quoted without its reference set.
    /// </summary>
    public static ValidateResult ValidateDirectory(
        string directory, IReadOnlyList<string>? referencePaths = null, int maxFiles = 20_000)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(directory);
        var root = Path.GetFullPath(directory);
        if (!Directory.Exists(root))
            return new ValidateResult(0, false, -1, -1, 0, 0, 0, [],
                $"directory not found: {directory}");

        var files = Directory.EnumerateFiles(root, "*.cs", SearchOption.AllDirectories)
            .Where(f => !IsExcluded(root, f))
            .OrderBy(f => f, StringComparer.Ordinal)
            .Take(maxFiles + 1)
            .ToList();
        if (files.Count > maxFiles)
            return new ValidateResult(files.Count, false, -1, -1, 0, 0, 0, [],
                $"more than {maxFiles} source files; narrow the tree or raise the cap explicitly");

        var sources = new Dictionary<string, string>(StringComparer.Ordinal);
        var fallback = 0;
        var throwNull = 0;
        long sourceLines = 0;
        foreach (var file in files)
        {
            var text = File.ReadAllText(file);
            // Relative path with separators flattened: same-named files in different
            // namespaces must not overwrite each other in the compile staging dir.
            sources[Path.GetRelativePath(root, file).Replace(Path.DirectorySeparatorChar, '_')
                .Replace(Path.AltDirectorySeparatorChar, '_')] = text;
            fallback += FallbackRegex().Count(text);
            throwNull += ThrowNullRegex().Count(text);
            sourceLines += text.Count(c => c == '\n') + (text.Length > 0 && !text.EndsWith('\n') ? 1 : 0);
        }

        var references = ResolveReferences(root, referencePaths);
        var gate = Check(sources, references);
        return new ValidateResult(files.Count, gate.CompilerAvailable, gate.SyntaxErrors,
            gate.BindingErrors, fallback, throwNull, gate.ReferencesUsed, gate.Diagnostics, gate.Note)
        {
            SourceLines = sourceLines,
            ErrorsByCode = gate.ErrorsByCode,
            DroppedDuplicateReferences = gate.DroppedDuplicateReferences,
        };
    }

    private static bool IsExcluded(string root, string file)
    {
        var relative = Path.GetRelativePath(root, file);
        foreach (var segment in relative.Split(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar))
            if (segment is "obj" or "bin" or "_checkpoint" or ".snapshots")
                return true;
        return false;
    }

    private static List<string> ResolveReferences(string root, IReadOnlyList<string>? explicitPaths)
    {
        IEnumerable<string> candidates;
        if (explicitPaths is { Count: > 0 })
        {
            candidates = explicitPaths.SelectMany(p =>
                Directory.Exists(p)
                    ? Directory.EnumerateFiles(p, "*.dll", SearchOption.TopDirectoryOnly)
                    : File.Exists(p) ? [p] : []);
        }
        else
        {
            var refsDir = Path.Combine(root, "_references");
            candidates = Directory.Exists(refsDir)
                ? Directory.EnumerateFiles(refsDir, "*.dll", SearchOption.TopDirectoryOnly)
                : [];
        }
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var references = new List<string>();
        foreach (var candidate in candidates.OrderBy(c => c, StringComparer.Ordinal))
        {
            if (seen.Add(Path.GetFileName(candidate)))
                references.Add(Path.GetFullPath(candidate));
            if (references.Count >= 512) break;
        }
        return references;
    }

    /// <summary>Compiles the given sources (file name → text) as one library, optionally
    /// against extra reference assemblies (referenced mode).</summary>
    public static CompileGateResult Check(
        IReadOnlyDictionary<string, string> sources, IReadOnlyList<string>? extraReferences = null)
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
                "/unsafe",
                "/nostdlib",
                $"/out:{Path.Combine(dir.FullName, "Synthetic.dll")}",
            };
            var (references, dropped) = ResolveCompilerReferences(compiler.References, extraReferences);
            foreach (var reference in references)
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
            if (!process.WaitForExit(600_000))
            {
                process.Kill(entireProcessTree: true);
                return new CompileGateResult(true, -1, -1, [], "compiler timed out after 600s")
                {
                    ReferencesUsed = references.Count,
                    DroppedDuplicateReferences = dropped,
                };
            }

            var syntax = 0;
            var binding = 0;
            var byCode = new Dictionary<string, int>(StringComparer.Ordinal);
            var diagnostics = new List<string>();
            foreach (var line in (stdout + stderr).Split('\n'))
            {
                var match = ErrorCodeRegex().Match(line);
                if (!match.Success) continue;
                var code = int.Parse(match.Groups[1].Value.AsSpan(2));
                byCode[match.Groups[1].Value] = byCode.GetValueOrDefault(match.Groups[1].Value) + 1;
                // CS1xxx is mostly the syntax/parse range; CS1061 (missing
                // member) sits inside it but is a binding error.
                if (code is >= 1000 and < 2000 and not 1061) syntax++;
                else binding++;
                if (diagnostics.Count < 50) diagnostics.Add(line.Trim());
            }
            return new CompileGateResult(true, syntax, binding, diagnostics,
                process.ExitCode == 0 ? null : $"compiler exited {process.ExitCode}")
            {
                ErrorsByCode = byCode.OrderBy(kv => kv.Key, StringComparer.Ordinal)
                    .ToDictionary(kv => kv.Key, kv => kv.Value, StringComparer.Ordinal),
                ReferencesUsed = references.Count,
                DroppedDuplicateReferences = dropped,
            };
        }
        finally
        {
            try { dir.Delete(recursive: true); } catch { /* temp cleanup is best-effort */ }
        }
    }

    /// <summary>
    /// The reference set actually handed to csc, with duplicate-corlib dedupe.
    /// Caller-supplied references win over the SDK targeting pack: when they carry
    /// a core library (an assembly defining <c>System.Object</c> — Unity's mscorlib
    /// or System.Private.CoreLib, pristine or stub), the SDK pack is omitted
    /// entirely, because its System.Runtime/netstandard facades forward to a
    /// second corlib and every predefined type then binds ambiguously (CS0433).
    /// Without a supplied corlib the SDK pack provides the predefined types, as
    /// before. Within the supplied set, duplicate simple names and any second
    /// corlib identity are dropped (first wins, deterministic in caller order)
    /// and reported by file name. Facades that merely forward (netstandard over
    /// the kept corlib) are not corlibs and stay.
    /// </summary>
    internal static (IReadOnlyList<string> References, IReadOnlyList<string> Dropped)
        ResolveCompilerReferences(
            IReadOnlyList<string> sdkReferences, IReadOnlyList<string>? extraReferences)
    {
        var references = new List<string>();
        var dropped = new List<string>();
        var names = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var corlibKept = false;
        if (extraReferences is not null)
        {
            foreach (var reference in extraReferences)
            {
                if (!File.Exists(reference)) continue;
                var name = Path.GetFileName(reference);
                if (!names.Add(name))
                {
                    dropped.Add(name);
                    continue;
                }
                if (DefinesSystemObject(reference))
                {
                    // A self-referencing corlib stub (pre-fix exports) is not a
                    // usable corlib: csc rejects its predefined types (CS0518).
                    // Drop it and let the SDK pack provide the predefined types
                    // instead of flooding the report or duplicating them.
                    if (corlibKept || IsSelfReferencing(reference))
                    {
                        dropped.Add(name);
                        continue;
                    }
                    corlibKept = true;
                }
                references.Add(reference);
            }
        }
        if (!corlibKept)
        {
            foreach (var reference in sdkReferences)
            {
                var name = Path.GetFileName(reference);
                if (names.Add(name)) references.Add(reference);
                else dropped.Add(name);
            }
        }
        return (references, dropped);
    }

    /// <summary>
    /// True when the assembly defines top-level <c>System.Object</c> — the mark of
    /// a core library identity, whatever its file name. Unreadable/non-managed
    /// files are not corlibs; csc reports them itself.
    /// </summary>
    internal static bool DefinesSystemObject(string path)
    {
        try
        {
            using var stream = File.OpenRead(path);
            using var pe = new PEReader(stream);
            if (!pe.HasMetadata) return false;
            var reader = pe.GetMetadataReader();
            foreach (var handle in reader.TypeDefinitions)
            {
                var type = reader.GetTypeDefinition(handle);
                if (type.GetDeclaringType().IsNil
                    && reader.StringComparer.Equals(type.Namespace, "System")
                    && reader.StringComparer.Equals(type.Name, "Object"))
                    return true;
            }
            return false;
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException
            or BadImageFormatException or InvalidOperationException)
        {
            return false;
        }
    }

    /// <summary>
    /// True when the assembly references itself by name — the shape of a stub
    /// corlib whose corlib factory was scoped to a self assembly reference.
    /// csc will not accept such an assembly as the corlib.
    /// </summary>
    internal static bool IsSelfReferencing(string path)
    {
        try
        {
            using var stream = File.OpenRead(path);
            using var pe = new PEReader(stream);
            if (!pe.HasMetadata) return false;
            var reader = pe.GetMetadataReader();
            if (!reader.IsAssembly) return false;
            var ownName = reader.GetString(reader.GetAssemblyDefinition().Name);
            foreach (var handle in reader.AssemblyReferences)
            {
                var reference = reader.GetAssemblyReference(handle);
                if (reader.StringComparer.Equals(reference.Name, ownName))
                    return true;
            }
            return false;
        }
        catch (Exception ex) when (ex is IOException or UnauthorizedAccessException
            or BadImageFormatException or InvalidOperationException)
        {
            return false;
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
                System.Runtime.InteropServices.RuntimeEnvironment.GetRuntimeDirectory()))),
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
