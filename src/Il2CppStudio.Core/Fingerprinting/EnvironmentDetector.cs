using System.Diagnostics;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Fingerprinting;

public sealed record Estimate(string Value, string Confidence, IReadOnlyList<string> Evidence);

public sealed record GameEnvironment
{
    public string? UnityVersion { get; init; }
    public string? UnityVersionSource { get; init; }
    public string? CompanyName { get; init; }
    public string? ProductName { get; init; }
    public string? PlayerLogPath { get; init; }
    public string ScriptingBackend { get; init; } = "Unknown";
    public IReadOnlyList<string> ScriptingAssemblies { get; init; } = [];
    public string? MetadataVersion { get; init; }
    public Estimate? ApiCompatibility { get; init; }
    public Estimate? StrippingLevel { get; init; }
}

/// <summary>
/// Detects the Unity environment of a game folder from the files it ships with. Nothing is hardcoded to a
/// specific game; every estimate lists the evidence it is based on.
/// </summary>
public static partial class EnvironmentDetector
{
    [GeneratedRegex(@"(?<v>(?:[2-9]\d{3}|[56])\.\d{1,2}\.\d{1,3}[abfpxc]\d{1,3})")]
    private static partial Regex UnityVersionRegex();

    public static GameEnvironment Detect(string gameRoot, string? dataFolder, string? binaryPath, MetadataModel? model, IDiagnosticSink sink) =>
        Detect(gameRoot, dataFolder, binaryPath, model, sink, archive: null);

    public static GameEnvironment Detect(string gameRoot, string? dataFolder, string? binaryPath, MetadataModel? model, IDiagnosticSink sink, VirtualArchiveSession? archive)
    {
        string? version = null, source = null;

        if (archive is not null)
        {
            foreach (var name in new[] { "globalgamemanagers", "data.unity3d", "mainData" })
            {
                if (archive.TryGetDataFile(name, out var buf) && ReadVersionFromSerializedBytes(buf.Span) is { } v)
                {
                    version = v;
                    source = name;
                    break;
                }
            }
        }

        if (version is null)
        {
            var candidateFolders = new List<string>();
            if (dataFolder is not null) candidateFolders.Add(dataFolder);
            candidateFolders.Add(gameRoot);
            candidateFolders.Add(Path.Combine(gameRoot, "assets", "bin", "Data"));
            candidateFolders.Add(Path.Combine(gameRoot, "romfs", "Data"));
            candidateFolders.Add(Path.Combine(gameRoot, "1", "Data"));
            candidateFolders.Add(Path.Combine(gameRoot, "Media"));

            foreach (var folder in candidateFolders.Distinct(StringComparer.OrdinalIgnoreCase))
            {
                if (!Directory.Exists(folder)) continue;
                foreach (var name in new[] { "globalgamemanagers", "data.unity3d", "mainData" })
                {
                    var p = Path.Combine(folder, name);
                    if (File.Exists(p) && ReadVersionFromSerializedFile(p) is { } v) { version = v; source = name; break; }
                }
                if (version is not null) break;
            }
        }

        if (version is null && OperatingSystem.IsWindows())
        {
            var player = Path.Combine(gameRoot, "UnityPlayer.dll");
            if (File.Exists(player))
            {
                var fv = FileVersionInfo.GetVersionInfo(player);
                if (fv.FileMajorPart > 0) { version = $"{fv.FileMajorPart}.{fv.FileMinorPart}.{fv.FileBuildPart} (build {fv.FilePrivatePart})"; source = "UnityPlayer.dll version resource"; }
            }
        }

        if (version is null && binaryPath is not null && File.Exists(binaryPath)
            && ReadVersionFromBinaryFile(binaryPath, MetadataMajor(model)) is { } binaryVersion)
        {
            version = binaryVersion;
            source = "native binary version strings (majority agreement)";
        }

        if (version is not null)
            sink.Info(DiagnosticCategory.Fingerprint, DiagnosticCodes.UnityVersionDetected, $"Unity {version} (from {source}).", new() { File = gameRoot });
        else
            sink.Warn(DiagnosticCategory.Fingerprint, DiagnosticCodes.UnityVersionUnknown, "Unity version could not be determined.", new() { File = gameRoot });

        string? company = null, product = null;
        if (archive is not null && archive.TryGetDataFile("app.info", out var appInfoBuf))
        {
            var lines = Encoding.UTF8.GetString(appInfoBuf.Span).Split('\n');
            company = lines.ElementAtOrDefault(0)?.Trim();
            product = lines.ElementAtOrDefault(1)?.Trim();
        }
        else if (dataFolder is not null && File.Exists(Path.Combine(dataFolder, "app.info")))
        {
            var lines = File.ReadAllLines(Path.Combine(dataFolder, "app.info"));
            company = lines.ElementAtOrDefault(0)?.Trim();
            product = lines.ElementAtOrDefault(1)?.Trim();
        }

        string? playerLog = null;
        if (company is not null && product is not null && OperatingSystem.IsWindows())
        {
            var localLow = Path.Combine(System.Environment.GetFolderPath(System.Environment.SpecialFolder.UserProfile), "AppData", "LocalLow");
            playerLog = Path.Combine(localLow, company, product, "Player.log");
            sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.PlayerLogLocation, $"Player.log location: {playerLog}", new() { File = playerLog });
        }

        var backend = binaryPath is not null || model is not null ? "IL2CPP"
            : dataFolder is not null && File.Exists(Path.Combine(dataFolder, "Managed", "Assembly-CSharp.dll")) ? "Mono"
            : "Unknown";
        sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ScriptingBackendDetected, $"Scripting backend: {backend}.", new() { File = gameRoot });

        var scripting = ReadScriptingAssemblies(dataFolder, archive, sink);

        return new GameEnvironment
        {
            UnityVersion = version,
            UnityVersionSource = source,
            CompanyName = company,
            ProductName = product,
            PlayerLogPath = playerLog,
            ScriptingBackend = backend,
            ScriptingAssemblies = scripting,
            MetadataVersion = DisplayMetadataVersion(model?.Statistics.Version, version),
            ApiCompatibility = model is null ? null : EstimateApiCompatibility(model, sink),
            StrippingLevel = model is null ? null : EstimateStripping(model, sink),
        };
    }

    /// <summary>
    /// Unity serialized files store the editor version as a NUL-terminated ASCII string near the start of
    /// the header (offset varies by format version: ~0x14 for old formats, ~0x30 for format 22+). Scanning
    /// the first 4 KiB with a strict version pattern works across all formats.
    /// </summary>
    public static string? ReadVersionFromSerializedFile(string path)
    {
        try
        {
            using var fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite);
            var buf = new byte[Math.Min(4096, fs.Length)];
            fs.ReadExactly(buf);
            return ReadVersionFromSerializedBytes(buf);
        }
        catch { return null; }
    }

    public static string? ReadVersionFromSerializedBytes(ReadOnlySpan<byte> data)
    {
        var slice = data.Length > 4096 ? data[..4096] : data;
        if (TryReadUnityFsRevision(slice) is { } bundleVersion) return bundleVersion;
        Span<byte> ascii = slice.Length <= 4096 ? stackalloc byte[slice.Length] : new byte[slice.Length];
        for (var i = 0; i < slice.Length; i++)
            ascii[i] = slice[i] is >= 0x20 and < 0x7F ? slice[i] : (byte)' ';
        var m = UnityVersionRegex().Match(Encoding.ASCII.GetString(ascii));
        return m.Success ? m.Groups["v"].Value : null;
    }

    private static int? MetadataMajor(MetadataModel? model) =>
        model is not null && int.TryParse(model.Statistics.Version.Split('.')[0], out var major) ? major : null;

    /// <summary>
    /// The metadata header stores only the major version. Unity 6000.x writes the
    /// 31.1 layout while 2022.2+ writes 31.0, so with a proven Unity 6000.x version
    /// the minor is reported as inferred, never as a header fact.
    /// </summary>
    public static string? DisplayMetadataVersion(string? metadataVersion, string? unityVersion)
    {
        if (metadataVersion == "31" && unityVersion is not null
            && int.TryParse(unityVersion.Split('.')[0], out var unityMajor) && unityMajor >= 6000)
            return "31.1 (inferred from Unity version; header stores 31)";
        return metadataVersion;
    }

    /// <summary>Metadata major a Unity major writes, or null when the table has no entry.</summary>
    public static int? ExpectedMetadataMajor(int unityMajor) => unityMajor switch
    {
        >= 6000 => 31,
        2022 or 2023 => 31,
        2021 => 29,
        2020 => 27,
        2019 or 2018 => 24,
        _ => null,
    };

    /// <summary>
    /// Exact Unity version from version strings embedded in the native binary.
    /// The runtime embeds its version repeatedly; a single stray match (game data,
    /// a bundled library) proves nothing, so the winner needs at least three
    /// occurrences, at least three quarters of all candidates, and compatibility
    /// with the metadata major when known. Anything else declines to unknown.
    /// </summary>
    public static string? ReadVersionFromBinaryBytes(ReadOnlySpan<byte> data, int? metadataMajor = null)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        CountVersionCandidates(data, counts);
        return MajorityVersion(counts, metadataMajor);
    }

    public static string? ReadVersionFromBinaryFile(string path, int? metadataMajor = null)
    {
        try
        {
            var counts = new Dictionary<string, int>(StringComparer.Ordinal);
            using var fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite);
            var buffer = new byte[4 * 1024 * 1024 + 64];
            var carry = 0;
            int read;
            while ((read = fs.Read(buffer, carry, buffer.Length - carry)) > 0)
            {
                var total = carry + read;
                CountVersionCandidates(buffer.AsSpan(0, total), counts);
                carry = Math.Min(64, total);
                buffer.AsSpan(total - carry, carry).CopyTo(buffer);
            }
            return MajorityVersion(counts, metadataMajor);
        }
        catch { return null; }
    }

    private static void CountVersionCandidates(ReadOnlySpan<byte> data, Dictionary<string, int> counts)
    {
        var ascii = new byte[data.Length];
        for (var i = 0; i < data.Length; i++)
            ascii[i] = data[i] is >= 0x20 and < 0x7F ? data[i] : (byte)' ';
        foreach (Match m in UnityVersionRegex().Matches(Encoding.ASCII.GetString(ascii)))
        {
            var candidate = m.Groups["v"].Value;
            counts[candidate] = counts.GetValueOrDefault(candidate) + 1;
        }
    }

    private static string? MajorityVersion(Dictionary<string, int> counts, int? metadataMajor)
    {
        if (counts.Count == 0) return null;
        var total = counts.Values.Sum();
        var (winner, winnerCount) = counts.MaxBy(kv => kv.Value);
        if (winnerCount < 3 || winnerCount * 4 < total * 3) return null;
        if (counts.Count(kv => kv.Value == winnerCount) > 1) return null;
        if (metadataMajor is { } major
            && int.TryParse(winner.Split('.')[0], out var unityMajor)
            && ExpectedMetadataMajor(unityMajor) is { } expected && expected != major)
            return null;
        return winner;
    }

    private static string? TryReadUnityFsRevision(ReadOnlySpan<byte> buf)
    {
        int sigLen;
        if (buf.StartsWith("UnityFS\0"u8)) sigLen = 8;
        else if (buf.StartsWith("UnityWeb\0"u8) || buf.StartsWith("UnityRaw\0"u8)) sigLen = 9;
        else return null;

        var pos = sigLen + 4;
        if (pos >= buf.Length) return null;
        var playerEnd = buf[pos..].IndexOf((byte)0);
        if (playerEnd < 0) return null;
        pos += playerEnd + 1;
        if (pos >= buf.Length) return null;
        var revEnd = buf[pos..].IndexOf((byte)0);
        var revSpan = revEnd >= 0 ? buf.Slice(pos, revEnd) : buf[pos..];
        var m = UnityVersionRegex().Match(Encoding.ASCII.GetString(revSpan));
        return m.Success ? m.Groups["v"].Value : null;
    }

    private static IReadOnlyList<string> ReadScriptingAssemblies(string? dataFolder, VirtualArchiveSession? archive, IDiagnosticSink sink)
    {
        if (archive is not null && archive.TryGetDataFile("ScriptingAssemblies.json", out var saBuf))
        {
            try
            {
                using var doc = JsonDocument.Parse(saBuf.Memory);
                return doc.RootElement.TryGetProperty("names", out var names)
                    ? [.. names.EnumerateArray().Select(e => e.GetString()).OfType<string>()]
                    : [];
            }
            catch (Exception ex)
            {
                sink.Warn(DiagnosticCategory.Fingerprint, DiagnosticCodes.FileAccessFailed, $"ScriptingAssemblies.json unreadable: {ex.Message}", new() { File = saBuf.VirtualPath }, ex);
                return [];
            }
        }

        var p = dataFolder is null ? null : Path.Combine(dataFolder, "ScriptingAssemblies.json");
        if (p is null || !File.Exists(p)) return [];
        try
        {
            using var doc = JsonDocument.Parse(File.ReadAllText(p));
            return doc.RootElement.TryGetProperty("names", out var names)
                ? [.. names.EnumerateArray().Select(e => e.GetString()).OfType<string>()]
                : [];
        }
        catch (Exception ex)
        {
            sink.Warn(DiagnosticCategory.Fingerprint, DiagnosticCodes.FileAccessFailed, $"ScriptingAssemblies.json unreadable: {ex.Message}", new() { File = p }, ex);
            return [];
        }
    }

    /// <summary>
    /// .NET Framework profile ships mscorlib with full-framework assemblies (System.Data, System.Drawing,
    /// System.Configuration, ...) referenced directly; the .NET Standard 2.1 profile routes through netstandard.dll.
    /// </summary>
    private static Estimate EstimateApiCompatibility(MetadataModel model, IDiagnosticSink sink)
    {
        var names = model.Assemblies.Select(a => a.Name).ToHashSet(StringComparer.OrdinalIgnoreCase);
        var frameworkOnly = new[] { "System.Data", "System.Drawing", "System.Configuration", "System.Web", "System.Transactions", "System.EnterpriseServices", "Microsoft.CSharp" }
            .Where(names.Contains).ToList();
        var evidence = new List<string>();
        if (names.Contains("netstandard")) evidence.Add("netstandard facade present");
        if (frameworkOnly.Count > 0) evidence.Add("full-framework assemblies present: " + string.Join(", ", frameworkOnly));

        var gameRefsNetStandard = model.Assemblies
            .Where(a => a.Name.StartsWith("Assembly-CSharp", StringComparison.OrdinalIgnoreCase))
            .Any(a => a.References.Contains("netstandard", StringComparer.OrdinalIgnoreCase));
        evidence.Add(gameRefsNetStandard ? "Assembly-CSharp references netstandard" : "Assembly-CSharp references mscorlib directly");

        var value = !gameRefsNetStandard && frameworkOnly.Count > 0 ? ".NET Framework" : gameRefsNetStandard ? ".NET Standard 2.1" : ".NET Framework (likely)";
        var est = new Estimate(value, frameworkOnly.Count > 0 || gameRefsNetStandard ? "Medium" : "Low", evidence);
        sink.Info(DiagnosticCategory.Fingerprint, DiagnosticCodes.ApiCompatibilityEstimate, $"API compatibility: {est.Value} ({est.Confidence}) - {string.Join("; ", evidence)}");
        return est;
    }

    /// <summary>
    /// Managed stripping removes unused BCL types. mscorlib keeps roughly 1500+ types with Minimal stripping
    /// and far fewer with Medium/High. This is a coarse heuristic and is reported as such.
    /// </summary>
    private static Estimate EstimateStripping(MetadataModel model, IDiagnosticSink sink)
    {
        var corlib = model.Assemblies.FirstOrDefault(a => a.Name.Equals("mscorlib", StringComparison.OrdinalIgnoreCase) && a.TypeCount > 0)
            ?? model.Assemblies.FirstOrDefault(a => a.Name.Equals("System.Private.CoreLib", StringComparison.OrdinalIgnoreCase))
            ?? model.Assemblies.FirstOrDefault(a => a.Name.Equals("mscorlib", StringComparison.OrdinalIgnoreCase));
        var corlibLabel = corlib?.Name ?? "mscorlib";
        var count = corlib?.TypeCount ?? 0;
        var value = count switch
        {
            0 => "Unknown",
            >= 1500 => "Minimal (or Disabled)",
            >= 900 => "Low",
            >= 500 => "Medium",
            _ => "High",
        };
        var est = new Estimate(value, "Low", [$"{corlibLabel} type count = {count}"]);
        sink.Info(DiagnosticCategory.Fingerprint, DiagnosticCodes.StrippingEstimate, $"Managed stripping estimate: {est.Value} ({corlibLabel} has {count} types; heuristic).");
        return est;
    }
}
