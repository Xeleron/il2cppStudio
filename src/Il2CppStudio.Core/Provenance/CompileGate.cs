using System.Diagnostics;
using System.Reflection.Metadata;
using System.Reflection.PortableExecutable;
using System.Text;
using System.Text.RegularExpressions;
using Il2CppStudio.Core.Diagnostics;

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

    [GeneratedRegex(@"(?<![\w])NativeIntrinsics\.(Asm|Stmt|CallNative|Reinterpret|AsRef|AsPointer)\b")]
    private static partial Regex FallbackRegex();

    [GeneratedRegex(@"(?<![\w])throw\s+null\s*;")]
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
        string directory, IReadOnlyList<string>? referencePaths = null, int maxFiles = 20_000, string? langVersion = null)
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
        var usedSources = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        var fallback = 0;
        var throwNull = 0;
        long sourceLines = 0;
        foreach (var file in files)
        {
            var text = File.ReadAllText(file);
            // Relative path with separators flattened, then made collision-free:
            // A/B.cs and A_B.cs must both reach the compiler, never overwrite each other.
            var staged = UniqueStagedName(Path.GetRelativePath(root, file)
                .Replace(Path.DirectorySeparatorChar, '_')
                .Replace(Path.AltDirectorySeparatorChar, '_'), usedSources);
            sources[staged] = text;
            var (fileFallback, fileThrowNull) = CountMarkers(text);
            fallback += fileFallback;
            throwNull += fileThrowNull;
            sourceLines += text.Count(c => c == '\n') + (text.Length > 0 && !text.EndsWith('\n') ? 1 : 0);
        }

        var references = ResolveReferences(root, referencePaths);
        var gate = Check(sources, references, langVersion);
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
        IReadOnlyDictionary<string, string> sources, IReadOnlyList<string>? extraReferences = null, string? langVersion = null)
    {
        if (FindCompiler() is not { } compiler)
            return new CompileGateResult(false, -1, -1, [],
                "no .NET SDK compiler found (set DOTNET_ROOT or put dotnet on PATH)");

        var dir = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), $"il2cppstudio-compile-gate-{Guid.NewGuid():N}"));
        try
        {
            var files = new List<string>();
            var usedFiles = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
            foreach (var (name, text) in sources.OrderBy(s => s.Key, StringComparer.Ordinal))
            {
                var staged = UniqueStagedName(Path.GetFileName(name), usedFiles);
                var path = Path.Combine(dir.FullName, staged);
                File.WriteAllText(path, text);
                files.Add(path);
            }
            var (references, dropped) = ResolveCompilerReferences(compiler.References, extraReferences);
            var effectiveLang = string.IsNullOrWhiteSpace(langVersion) ? "latest" : langVersion.Trim();
            var rspLines = new List<string>(references.Count + files.Count + 8)
            {
                "/nologo",
                "/target:library",
                $"/langversion:{effectiveLang}",
                "/unsafe",
                "/nostdlib",
                FormatResponseArgument($"/out:{Path.Combine(dir.FullName, "Synthetic.dll")}"),
            };
            // Roslyn rejects /nullable:enable before C# 8, even for sources
            // without nullable annotations (including C# 5 async methods).
            if (!Decompilation.CSharpLanguageVersions.TryParse(effectiveLang, out var language)
                || language >= ICSharpCode.Decompiler.CSharp.LanguageVersion.CSharp8_0)
                rspLines.Add("/nullable:enable");
            foreach (var reference in references)
                rspLines.Add(FormatResponseArgument($"/reference:{reference}"));
            foreach (var file in files)
                rspLines.Add(FormatResponseArgument(file));

            var rspPath = Path.Combine(dir.FullName, "csc.rsp");
            File.WriteAllLines(rspPath, rspLines, new System.Text.UTF8Encoding(encoderShouldEmitUTF8Identifier: false));

            var start = new ProcessStartInfo(compiler.Dotnet, [compiler.CscDll, $"@{rspPath}"])
            {
                UseShellExecute = false,
                CreateNoWindow = true,
            };
            var run = ProcessRunner.Run(start, 600_000);
            if (!run.Started)
                throw new InvalidOperationException($"failed to start the SDK compiler: {run.Error}");
            if (run.TimedOut)
            {
                return new CompileGateResult(true, -1, -1, [], "compiler timed out after 600s")
                {
                    ReferencesUsed = references.Count,
                    DroppedDuplicateReferences = dropped,
                };
            }
            var stdout = run.Stdout;
            var stderr = run.Stderr;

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
                run.ExitCode == 0 ? null : $"compiler exited {run.ExitCode}")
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

    private static string UniqueStagedName(string name, HashSet<string> used)
    {
        if (used.Add(name)) return name;
        var dot = name.LastIndexOf('.');
        var stem = dot > 0 ? name[..dot] : name;
        var extension = dot > 0 ? name[dot..] : "";
        for (var n = 2; ; n++)
        {
            var candidate = $"{stem}__{n}{extension}";
            if (used.Add(candidate)) return candidate;
        }
    }

    /// <summary>
    /// Counts residue markers in code only. Comments and string/char literals are masked
    /// first, so a marker inside reconstructed text (for example a literal argument to
    /// <c>NativeIntrinsics.Asm</c> or a commented-out stub) cannot inflate the count, while
    /// markers inside interpolated-string holes remain code and are still counted.
    /// </summary>
    private static (int Fallback, int ThrowNull) CountMarkers(string source)
    {
        var code = MaskNonCode(source);
        return (FallbackRegex().Count(code), ThrowNullRegex().Count(code));
    }

    private static string MaskNonCode(string source)
    {
        var masked = new StringBuilder(source.Length);
        MaskCode(source, 0, masked, stopAtCloseBrace: false);
        return masked.ToString();
    }

    private static int MaskCode(string source, int index, StringBuilder masked, bool stopAtCloseBrace)
    {
        var braceDepth = 0;
        var i = index;
        while (i < source.Length)
        {
            var c = source[i];
            if (c == '/' && i + 1 < source.Length && source[i + 1] == '/')
            {
                while (i < source.Length && source[i] != '\n') { masked.Append(' '); i++; }
                continue;
            }
            if (c == '/' && i + 1 < source.Length && source[i + 1] == '*')
            {
                masked.Append("  ");
                i += 2;
                while (i < source.Length)
                {
                    if (source[i] == '*' && i + 1 < source.Length && source[i + 1] == '/')
                    {
                        masked.Append("  ");
                        i += 2;
                        break;
                    }
                    masked.Append(source[i] == '\n' ? '\n' : ' ');
                    i++;
                }
                continue;
            }
            if (c == '\'')
            {
                masked.Append(' ');
                i++;
                while (i < source.Length)
                {
                    var ch = source[i];
                    if (ch == '\n') { masked.Append('\n'); i++; break; }
                    if (ch == '\\')
                    {
                        var skip = Math.Min(2, source.Length - i);
                        masked.Append(' ', skip);
                        i += skip;
                        continue;
                    }
                    masked.Append(' ');
                    i++;
                    if (ch == '\'') break;
                }
                continue;
            }
            if (TryStringStart(source, i, out var prefixLength, out var quoteCount,
                out var verbatim, out var interpolated, out var dollarCount))
            {
                i = MaskString(source, i, prefixLength, quoteCount, verbatim, interpolated,
                    dollarCount, masked);
                continue;
            }
            if (stopAtCloseBrace)
            {
                if (c == '{') braceDepth++;
                else if (c == '}')
                {
                    if (braceDepth == 0) return i;
                    braceDepth--;
                }
            }
            masked.Append(c);
            i++;
        }
        return i;
    }

    private static bool TryStringStart(string source, int index, out int prefixLength,
        out int quoteCount, out bool verbatim, out bool interpolated, out int dollarCount)
    {
        prefixLength = 0;
        quoteCount = 0;
        verbatim = false;
        interpolated = false;
        dollarCount = 0;
        var p = index;
        if (p < source.Length && source[p] == '@')
        {
            verbatim = true;
            p++;
        }
        while (p < source.Length && source[p] == '$')
        {
            dollarCount++;
            p++;
        }
        if (!verbatim && p < source.Length && source[p] == '@')
        {
            verbatim = true;
            p++;
        }
        if (p >= source.Length || source[p] != '"') return false;
        interpolated = dollarCount > 0;
        var quoteStart = p;
        while (p < source.Length && source[p] == '"') p++;
        quoteCount = p - quoteStart;
        // Verbatim strings use doubled quotes for escaping, never raw-string delimiters.
        if (verbatim || quoteCount < 3) quoteCount = 1;
        prefixLength = quoteStart - index;
        return true;
    }

    private static int MaskString(string source, int index, int prefixLength, int quoteCount,
        bool verbatim, bool interpolated, int dollarCount, StringBuilder masked)
    {
        masked.Append(' ', prefixLength + quoteCount);
        var p = index + prefixLength + quoteCount;
        if (quoteCount >= 3)
            return MaskRawString(source, p, interpolated, dollarCount, quoteCount, masked);

        while (p < source.Length)
        {
            var c = source[p];
            if (c == '\n')
            {
                masked.Append('\n');
                return p + 1;
            }
            if (!verbatim && c == '\\')
            {
                var skip = Math.Min(2, source.Length - p);
                masked.Append(' ', skip);
                p += skip;
                continue;
            }
            if (c == '"')
            {
                if (verbatim && p + 1 < source.Length && source[p + 1] == '"')
                {
                    masked.Append("  ");
                    p += 2;
                    continue;
                }
                masked.Append(' ');
                return p + 1;
            }
            if (interpolated && c == '{')
            {
                if (p + 1 < source.Length && source[p + 1] == '{')
                {
                    masked.Append("  ");
                    p += 2;
                    continue;
                }
                masked.Append(' ');
                p++;
                p = MaskCode(source, p, masked, stopAtCloseBrace: true);
                if (p < source.Length && source[p] == '}')
                {
                    masked.Append(' ');
                    p++;
                }
                continue;
            }
            if (interpolated && c == '}' && p + 1 < source.Length && source[p + 1] == '}')
            {
                masked.Append("  ");
                p += 2;
                continue;
            }
            masked.Append(' ');
            p++;
        }
        return p;
    }

    private static int MaskRawString(string source, int p, bool interpolated, int dollarCount,
        int quoteCount, StringBuilder masked)
    {
        while (p < source.Length)
        {
            if (source[p] == '"')
            {
                var run = 0;
                while (p + run < source.Length && source[p + run] == '"') run++;
                masked.Append(' ', run);
                p += run;
                if (run >= quoteCount) return p;
                continue;
            }
            if (interpolated && source[p] == '{')
            {
                var run = 0;
                while (p + run < source.Length && source[p + run] == '{') run++;
                masked.Append(' ', run);
                p += run;
                if (run >= dollarCount)
                {
                    p = MaskCode(source, p, masked, stopAtCloseBrace: true);
                    var close = 0;
                    while (close < dollarCount && p < source.Length && source[p] == '}')
                    {
                        masked.Append(' ');
                        p++;
                        close++;
                    }
                }
                continue;
            }
            masked.Append(source[p] == '\n' ? '\n' : ' ');
            p++;
        }
        return p;
    }

    /// <summary>
    /// Formats a single argument for a Roslyn <c>@csc.rsp</c> response file.
    /// Wraps path-bearing arguments containing whitespace, quotes, comment markers
    /// (<c>#</c>/<c>;</c>), or control characters in double quotes, doubling backslashes
    /// immediately before an embedded quote or the closing quote.
    /// </summary>
    internal static string FormatResponseArgument(string arg)
    {
        var needsQuotes = arg.Length == 0;
        if (!needsQuotes)
        {
            foreach (var c in arg)
            {
                if (char.IsWhiteSpace(c) || char.IsControl(c) || c is '"' or '#' or ';')
                {
                    needsQuotes = true;
                    break;
                }
            }
        }
        if (!needsQuotes) return arg;

        var sb = new System.Text.StringBuilder(arg.Length + 4);
        sb.Append('"');
        var backslashes = 0;
        foreach (var c in arg)
        {
            if (c == '\\')
            {
                backslashes++;
                continue;
            }
            if (c == '"')
            {
                sb.Append('\\', backslashes * 2 + 1);
                sb.Append('"');
                backslashes = 0;
                continue;
            }
            if (backslashes > 0)
            {
                sb.Append('\\', backslashes);
                backslashes = 0;
            }
            sb.Append(c);
        }
        if (backslashes > 0)
            sb.Append('\\', backslashes * 2);
        sb.Append('"');
        return sb.ToString();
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

    internal sealed record Compiler(string Dotnet, string CscDll, IReadOnlyList<string> References);

    private static Compiler? FindCompiler() => FindCompiler(DotnetRoots());

    internal static Compiler? FindCompiler(IEnumerable<string> roots)
    {
        foreach (var root in roots)
        {
            var sdkDir = Path.Combine(root, "sdk");
            if (!Directory.Exists(sdkDir)) continue;
            var csc = VersionedDirectories(sdkDir)
                .Select(d => Path.Combine(d, "Roslyn", "bincore", "csc.dll"))
                .FirstOrDefault(File.Exists);
            if (csc is null) continue;
            var refDir = Path.Combine(root, "packs", "Microsoft.NETCore.App.Ref");
            if (!Directory.Exists(refDir)) continue;
            var references = VersionedDirectories(refDir)
                .Select(d => Path.Combine(d, "ref"))
                .Where(Directory.Exists)
                .SelectMany(VersionedDirectories)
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

    /// <summary>
    /// Subdirectories of <paramref name="parent"/> newest version first. The
    /// names are versions — SDK directories (<c>11.0.101</c>), targeting-pack
    /// directories (<c>11.0.0</c>), framework directories (<c>net11.0</c>) —
    /// and ordinal string order ranks <c>8.0.134</c> above <c>11.0.101</c>,
    /// which silently picks an older compiler whose Roslyn then rejects
    /// newer language features in the gate. Parse the version and order by
    /// it; unparseable names sort last, ordinally among themselves.
    /// </summary>
    private static IEnumerable<string> VersionedDirectories(string parent) =>
        Directory.EnumerateDirectories(parent)
            .OrderByDescending(d => DirectoryVersion(Path.GetFileName(d)))
            .ThenByDescending(d => d, StringComparer.Ordinal);

    private static Version DirectoryVersion(string name)
    {
        // Strip a non-numeric prefix (net11.0) and any prerelease/build
        // suffix (11.0.100-preview.1), then parse what remains.
        var start = 0;
        while (start < name.Length && !char.IsAsciiDigit(name[start])) start++;
        var end = start;
        while (end < name.Length && (char.IsAsciiDigit(name[end]) || name[end] == '.')) end++;
        var text = name[start..end].TrimEnd('.');
        if (!text.Contains('.')) text += ".0";
        return Version.TryParse(text, out var version) ? version : new Version(0, 0);
    }

    private static IEnumerable<string> DotnetRoots() => DotnetRoots(
        Environment.GetEnvironmentVariable("DOTNET_ROOT"),
        Environment.ProcessPath,
        System.Runtime.InteropServices.RuntimeEnvironment.GetRuntimeDirectory(),
        Environment.GetEnvironmentVariable("PATH"));

    /// <summary>
    /// Candidate .NET install roots in priority order: DOTNET_ROOT, the running
    /// process's directory, the runtime directory's root, then every PATH entry
    /// carrying a dotnet executable. A PATH dotnet is commonly a symlink into the
    /// real install (for example a link in a shared bin directory pointing at the
    /// install root), and the SDK layout lives beside the link target, not beside
    /// the link, so the final link target's directory is the candidate root. This
    /// matters most for a self-contained publish, where neither the process
    /// directory nor the runtime directory names an SDK install and DOTNET_ROOT
    /// is unset: the symlinked PATH dotnet is the only route to the compiler.
    /// </summary>
    internal static IEnumerable<string> DotnetRoots(
        string? dotnetRoot, string? processPath, string? runtimeDirectory, string? pathVariable)
    {
        var seen = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        string?[] candidates =
        [
            dotnetRoot,
            processPath is not null ? Path.GetDirectoryName(processPath) : null,
            // The runtime directory is <root>/shared/Microsoft.NETCore.App/<version>,
            // reported with a trailing separator; trim it first, or the first
            // GetDirectoryName only strips that separator and the candidate
            // lands on <root>/shared instead of the install root.
            runtimeDirectory is not null
                ? Path.GetDirectoryName(Path.GetDirectoryName(Path.GetDirectoryName(
                    runtimeDirectory.TrimEnd(
                        Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar))))
                : null,
        ];
        foreach (var candidate in candidates)
            if (!string.IsNullOrEmpty(candidate) && seen.Add(candidate))
                yield return candidate;
        foreach (var entry in (pathVariable ?? "").Split(Path.PathSeparator))
        {
            if (string.IsNullOrWhiteSpace(entry)) continue;
            var dotnet = Path.Combine(entry, OperatingSystem.IsWindows() ? "dotnet.exe" : "dotnet");
            if (!File.Exists(dotnet)) continue;
            string? root;
            try
            {
                var target = new FileInfo(dotnet).ResolveLinkTarget(returnFinalTarget: true);
                root = Path.GetDirectoryName(target?.FullName ?? dotnet);
            }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException)
            {
                // An unresolvable link still names its own directory as a
                // candidate, exactly as a plain executable there would.
                root = entry;
            }
            if (!string.IsNullOrEmpty(root) && seen.Add(root)) yield return root;
        }
    }
}
