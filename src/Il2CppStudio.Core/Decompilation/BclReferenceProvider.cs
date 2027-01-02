using System.Collections.Concurrent;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Decompilation;

/// <summary>
/// Locates pristine BCL assemblies used for "Substitute BCL (Clean/Fast)" mode. Search order:
/// explicit directory → Unity install for the detected editor version (MonoBleedingEdge unityaot-*, the
/// exact class libraries IL2CPP compiles for the .NET Framework profile, then 4.7.1-api reference assemblies) →
/// any installed Unity editor (Unity Hub under Program Files, /Applications or ~/Unity) → the build backup's
/// Managed folder → installed Mono reference assemblies (Linux/macOS) → .NET Framework reference assemblies.
/// </summary>
public sealed class BclReferenceProvider
{
    private static readonly string[] BclPrefixes = ["System.", "Microsoft.", "Mono."];
    private static readonly HashSet<string> BclNames = new(StringComparer.OrdinalIgnoreCase)
    {
        "mscorlib", "netstandard", "System", "Mono.Security", "Microsoft.CSharp",
    };

    private readonly ConcurrentDictionary<string, string?> _found = new(StringComparer.OrdinalIgnoreCase);

    public IReadOnlyList<string> SearchDirectories { get; }
    public bool IsCoreClr { get; }

    public static bool IsCoreClrModel(Metadata.MetadataModel model) =>
        model.Assemblies.Any(a => a.Name.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase))
        && !model.Assemblies.Any(a => a.Name.Equals("mscorlib", StringComparison.OrdinalIgnoreCase) && a.TypeCount > 0);

    public BclReferenceProvider(string? explicitDirectory, string? unityVersion, string? backupManagedFolder, IDiagnosticSink sink, bool isCoreClr = false)
    {
        IsCoreClr = isCoreClr;
        var dirs = new List<string>();
        if (explicitDirectory is not null) dirs.Add(explicitDirectory);

        string[] hubRoots = [.. HubRoots()];
        var exact = unityVersion?.Split(' ')[0];
        // Exact per-version BCL cache wins over any installed-editor fallback: a closest-version
        // class library can rename private fields/layouts the build was compiled against.
        if (exact is not null) AddExactVersionCacheDirs(dirs, exact);

        if (isCoreClr)
        {
            if (exact is not null)
                foreach (var hub in hubRoots)
                    AddCoreClrEditorDirs(dirs, hub, exact);
            foreach (var hub in hubRoots)
                if (Directory.Exists(hub))
                    foreach (var version in OrderEditors(Directory.EnumerateDirectories(hub).Select(Path.GetFileName).OfType<string>(), exact))
                        if (!string.Equals(version, exact, StringComparison.OrdinalIgnoreCase))
                            AddCoreClrEditorDirs(dirs, hub, version);

            if (backupManagedFolder is not null) dirs.Add(backupManagedFolder);
            AddHostNetCoreAppDirs(dirs);

            SearchDirectories = [.. dirs.Where(d => File.Exists(Path.Combine(d, "System.Private.CoreLib.dll"))).Distinct(StringComparer.OrdinalIgnoreCase)];
        }
        else
        {
            string MonoDir(string hub, string version) => Path.Combine(hub, version, "Editor", "Data", "MonoBleedingEdge", "lib", "mono");
            var aotProfile = OperatingSystem.IsWindows() ? "unityaot-win32" : OperatingSystem.IsMacOS() ? "unityaot-macos" : "unityaot-linux";
            // Editors older than 2018 ship the Mono 2.0 / unity profile instead of MonoBleedingEdge.
            var preferLegacyMono = IsLegacyUnityVersion(unityVersion);
            if (preferLegacyMono)
                AddLegacyMonoDirs(dirs, hubRoots, exact);

            // The UnityAOT profile is the class library IL2CPP actually compiles against: it carries Mono/Unity
            // additions (System.Linq.Expressions.Interpreter, System.Buffers, System.Threading.Tasks.Sources, ...)
            // that the version-agnostic 4.7.1 reference assemblies lack, so prefer it for every installed editor.
            // Editors are tried closest-first by version, then newest, so the closest BCL surface wins.
            void AddMonoBleedingEdgeProfiles(string hub, string version)
            {
                var mono = MonoDir(hub, version);
                dirs.Add(Path.Combine(mono, aotProfile));
                dirs.Add(Path.Combine(mono, "unityaot"));
                dirs.Add(Path.Combine(mono, "unity_aot"));
                dirs.Add(Path.Combine(mono, "4.7.1-api"));
            }

            if (exact is not null)
                foreach (var hub in hubRoots)
                    AddMonoBleedingEdgeProfiles(hub, exact);
            foreach (var hub in hubRoots)
                if (Directory.Exists(hub))
                    foreach (var version in OrderEditors(Directory.EnumerateDirectories(hub).Select(Path.GetFileName).OfType<string>(), exact))
                        if (!string.Equals(version, exact, StringComparison.OrdinalIgnoreCase))
                            AddMonoBleedingEdgeProfiles(hub, version);

            if (backupManagedFolder is not null) dirs.Add(backupManagedFolder);
            if (OperatingSystem.IsMacOS())
            {
                // Mono ships reference assemblies in its framework bundle; Unity Hub installs do too, but a Mono SDK
                // from Homebrew/official installer is the usual source when no editor is installed.
                dirs.Add("/Library/Frameworks/Mono.framework/Versions/Current/lib/mono/4.8-api");
            }
            else if (!OperatingSystem.IsWindows())
            {
                dirs.Add("/usr/lib/mono/4.8-api");
                dirs.Add("/usr/lib/mono/4.7.1-api");
                dirs.Add("/usr/local/lib/mono/4.8-api");
            }
            var refAsm = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.ProgramFilesX86), "Reference Assemblies", "Microsoft", "Framework", ".NETFramework");
            dirs.Add(Path.Combine(refAsm, "v4.8"));
            dirs.Add(Path.Combine(refAsm, "v4.7.2"));
            if (!preferLegacyMono)
                AddLegacyMonoDirs(dirs, hubRoots, exact);

            SearchDirectories = [.. dirs.Where(d => File.Exists(Path.Combine(d, "mscorlib.dll"))).Distinct(StringComparer.OrdinalIgnoreCase)];
        }
        if (SearchDirectories.Count == 0)
            sink.Warn(DiagnosticCategory.Decompilation, DiagnosticCodes.BclReferenceMissing,
                "No BCL reference assemblies found; BCL types will be decompiled from generated stubs.");
        else
        {
            sink.Info(DiagnosticCategory.Decompilation, DiagnosticCodes.BclSubstituted,
                $"BCL reference directory: {SearchDirectories[0]}");
            // A closest-version fallback BCL is not the class library the build was compiled against:
            // private field names and layouts can differ between editor versions, so reconstructed
            // accesses to BCL internals may not bind against it. Say so instead of substituting silently.
            if (exact is not null && !SearchDirectories[0].Split(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)
                    .Any(segment => segment.Equals(exact, StringComparison.OrdinalIgnoreCase)
                        || segment.Equals(BareVersion(exact), StringComparison.OrdinalIgnoreCase)))
                sink.Warn(DiagnosticCategory.Decompilation, DiagnosticCodes.BclVersionFallback,
                    $"No BCL reference assemblies for Unity {exact}; using closest installed fallback {SearchDirectories[0]}. " +
                    "BCL private member names/layouts may differ from the original build.");
        }
    }

    /// <summary>
    /// Exact-version BCL cache: <c>$IL2CPPSTUDIO_BCL_CACHE_ROOT/&lt;version&gt;/</c> or
    /// <c>~/.il2cppstudio/bcl/&lt;version&gt;/</c>, optionally with the assemblies one level down
    /// (<c>libraries</c>, <c>corlibs</c> or <c>Managed</c>). User-supplied only; nothing is downloaded.
    /// </summary>
    private static void AddExactVersionCacheDirs(List<string> dirs, string exact)
    {
        var roots = new List<string>();
        if (EnvSwitches.GetValue(EnvSwitches.BclCacheRoot) is { Length: > 0 } configured)
            roots.Add(configured);
        roots.Add(Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile),
            ".il2cppstudio", "bcl"));
        // Cache folders are often named by the bare version (2020.3.36) without the
        // editor build suffix (2020.3.36f1); accept both spellings.
        var bare = BareVersion(exact);
        foreach (var root in roots)
        foreach (var version in bare == exact ? new[] { exact } : new[] { exact, bare })
        {
            var versionDir = Path.Combine(root, version);
            dirs.Add(versionDir);
            dirs.Add(Path.Combine(versionDir, "libraries"));
            dirs.Add(Path.Combine(versionDir, "corlibs"));
            dirs.Add(Path.Combine(versionDir, "Managed"));
        }
    }

    private static string BareVersion(string exact)
    {
        var fIndex = exact.IndexOf('f');
        return fIndex > 0 && exact[(fIndex + 1)..].All(char.IsDigit) ? exact[..fIndex] : exact;
    }

    private static void AddCoreClrEditorDirs(List<string> dirs, string hub, string version)
    {
        var netCoreRoot = Path.Combine(hub, version, "Editor", "Data", "DotNetSdk", "shared", "Microsoft.NETCore.App");
        if (Directory.Exists(netCoreRoot))
            foreach (var sub in Directory.EnumerateDirectories(netCoreRoot).OrderByDescending(Path.GetFileName, StringComparer.OrdinalIgnoreCase))
                dirs.Add(sub);
        dirs.Add(Path.Combine(hub, version, "Editor", "Data", "il2cpp", "build", "deploy"));
    }

    private static void AddHostNetCoreAppDirs(List<string> dirs)
    {
        var roots = new List<string>();
        if (OperatingSystem.IsWindows())
        {
            roots.Add(Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles), "dotnet", "shared", "Microsoft.NETCore.App"));
        }
        else
        {
            var home = Environment.GetFolderPath(Environment.SpecialFolder.UserProfile);
            roots.Add("/usr/share/dotnet/shared/Microsoft.NETCore.App");
            roots.Add("/usr/local/share/dotnet/shared/Microsoft.NETCore.App");
            roots.Add(Path.Combine(home, ".dotnet", "shared", "Microsoft.NETCore.App"));
        }
        foreach (var root in roots)
            if (Directory.Exists(root))
                foreach (var sub in Directory.EnumerateDirectories(root).OrderByDescending(Path.GetFileName, StringComparer.OrdinalIgnoreCase))
                    dirs.Add(sub);
    }

    private static bool IsLegacyUnityVersion(string? unityVersion)
    {
        if (string.IsNullOrWhiteSpace(unityVersion)) return false;
        var dot = unityVersion.IndexOf('.');
        if (dot <= 0) return false;
        return int.TryParse(unityVersion.AsSpan(0, dot), out var major) && major < 2018;
    }

    /// <summary>Pre-2018 editors keep the class library in <c>Mono/lib/mono/{unity,2.0}</c>, not MonoBleedingEdge.</summary>
    private static void AddLegacyMonoDirs(List<string> dirs, IEnumerable<string> hubRoots, string? exact)
    {
        foreach (var hub in hubRoots)
        {
            if (!Directory.Exists(hub)) continue;
            foreach (var v in OrderEditors(Directory.EnumerateDirectories(hub).Select(Path.GetFileName).OfType<string>(), exact))
            {
                var legacyMono = Path.Combine(hub, v, "Editor", "Data", "Mono", "lib", "mono");
                dirs.Add(Path.Combine(legacyMono, "unity"));
                dirs.Add(Path.Combine(legacyMono, "2.0"));
            }
        }
    }

    /// <summary>Installed editor versions ordered by closeness to the build's version, then newest first.</summary>
    private static IEnumerable<string> OrderEditors(IEnumerable<string> versions, string? target)
    {
        var targetVersion = ParseEditorVersion(target);
        return targetVersion is null
            ? versions.OrderDescending()
            : versions.OrderBy(v => ParseEditorVersion(v) is { } x ? VersionDistance(x, targetVersion.Value) : long.MaxValue)
                      .ThenByDescending(v => v, StringComparer.Ordinal);
    }

    private static (int Major, int Minor, int Patch)? ParseEditorVersion(string? version)
    {
        if (version is null) return null;
        var parts = version.Split('.');
        if (parts.Length < 2 || !int.TryParse(parts[0], out var major) || !int.TryParse(parts[1], out var minor)) return null;
        var patch = 0;
        if (parts.Length > 2)
        {
            var digits = new string(parts[2].TakeWhile(char.IsDigit).ToArray());
            _ = int.TryParse(digits, out patch);
        }
        return (major, minor, patch);
    }

    private static long VersionDistance((int Major, int Minor, int Patch) a, (int Major, int Minor, int Patch) b) =>
        Math.Abs(a.Major - b.Major) * 1_000_000L + Math.Abs(a.Minor - b.Minor) * 1_000L + Math.Abs(a.Patch - b.Patch);

    /// <summary>Unity Hub editor roots for the current OS (installed editors live directly below them).</summary>
    private static List<string> HubRoots()
    {
        var roots = new List<string>();
        if (OperatingSystem.IsWindows())
        {
            roots.Add(Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles), "Unity", "Hub", "Editor"));
            return roots;
        }
        var home = Environment.GetFolderPath(Environment.SpecialFolder.UserProfile);
        if (OperatingSystem.IsMacOS())
        {
            roots.Add("/Applications/Unity/Hub/Editor");
            roots.Add(Path.Combine(home, "Applications", "Unity", "Hub", "Editor"));
            return roots;
        }
        roots.Add(Path.Combine(home, "Unity", "Hub", "Editor"));
        roots.Add("/opt/unity/hub/Editor");
        roots.Add("/opt/Unity/Hub/Editor");
        return roots;
    }

    public static bool IsBclAssembly(string assemblyName)
    {
        var name = assemblyName.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? assemblyName[..^4] : assemblyName;
        return BclNames.Contains(name) || BclPrefixes.Any(p => name.StartsWith(p, StringComparison.OrdinalIgnoreCase));
    }

    public string? Find(string assemblyName) => _found.GetOrAdd(assemblyName, name =>
    {
        // Metadata-derived names must not traverse out of the search directories.
        var file = SafePath.SanitizeSegment(name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? name : name + ".dll");
        foreach (var d in SearchDirectories)
        {
            var p = Path.Combine(d, file);
            if (File.Exists(p)) return p;
            var facade = Path.Combine(d, "Facades", file);
            if (File.Exists(facade)) return facade;
        }
        return null;
    });
}
