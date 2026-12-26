using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;

namespace Il2CppStudio.Core.Workspace;

/// <summary>One completed assembly in a checkpoint manifest.</summary>
public sealed record CheckpointEntry(
    string Assembly,
    string Directory,
    string Fingerprint,
    int Files,
    string TreeSha256,
    string CensusFile,
    int Types,
    int MethodsLifted,
    bool Substituted,
    string? StubFile,
    string? CppFile);

/// <summary>
/// Per-assembly checkpoint manifest for resumable whole-game export, stored under
/// <c>_checkpoint/manifest.json</c> with one census fragment per assembly beside it.
/// An assembly is skipped on resume only when its manifest fingerprint matches the
/// current input/options <b>and</b> the on-disk tree hash still matches the recorded
/// hash — a tampered, truncated or stale tree is re-exported, never trusted.
/// The manifest carries no timestamps, so identical exports produce identical manifests.
/// </summary>
public sealed class ExportCheckpoint
{
    public const string CheckpointDirectoryName = "_checkpoint";

    private readonly string _outDir;
    private readonly Dictionary<string, CheckpointEntry> _entries = new(StringComparer.Ordinal);

    private ExportCheckpoint(string outDir) => _outDir = outDir;

    public string CheckpointDir => Path.Combine(_outDir, CheckpointDirectoryName);
    public IReadOnlyCollection<CheckpointEntry> Entries => _entries.Values;

    public static ExportCheckpoint Load(string outDir)
    {
        var checkpoint = new ExportCheckpoint(Path.GetFullPath(outDir));
        var manifestPath = Path.Combine(checkpoint.CheckpointDir, "manifest.json");
        if (!File.Exists(manifestPath)) return checkpoint;
        try
        {
            var root = JsonNode.Parse(File.ReadAllText(manifestPath)) as JsonObject;
            if (root?["assemblies"] is not JsonArray assemblies) return checkpoint;
            foreach (var node in assemblies)
            {
                if (node is not JsonObject obj) continue;
                var entry = new CheckpointEntry(
                    obj["assembly"]?.GetValue<string>() ?? "",
                    obj["directory"]?.GetValue<string>() ?? "",
                    obj["fingerprint"]?.GetValue<string>() ?? "",
                    obj["files"]?.GetValue<int>() ?? 0,
                    obj["treeSha256"]?.GetValue<string>() ?? "",
                    obj["censusFile"]?.GetValue<string>() ?? "",
                    obj["types"]?.GetValue<int>() ?? 0,
                    obj["methodsLifted"]?.GetValue<int>() ?? 0,
                    obj["substituted"]?.GetValue<bool>() ?? false,
                    obj["stubFile"]?.GetValue<string>(),
                    obj["cppFile"]?.GetValue<string>());
                if (entry.Assembly.Length > 0)
                    checkpoint._entries[entry.Assembly] = entry;
            }
        }
        catch (Exception ex) when (ex is JsonException or IOException or InvalidOperationException)
        {
            // A corrupt manifest means no assembly is trusted; everything re-exports.
            checkpoint._entries.Clear();
        }
        return checkpoint;
    }

    /// <summary>
    /// True when the assembly may be skipped: entry present, fingerprint matches,
    /// census fragment present, and the recorded tree hash matches the tree on disk.
    /// </summary>
    public bool TryGetComplete(string assembly, string fingerprint, out CheckpointEntry entry)
    {
        entry = null!;
        if (!_entries.TryGetValue(assembly, out var found)) return false;
        if (!string.Equals(found.Fingerprint, fingerprint, StringComparison.Ordinal)) return false;
        var dir = Path.Combine(_outDir, found.Directory);
        if (!Directory.Exists(dir)) return false;
        if (!File.Exists(Path.Combine(CheckpointDir, found.CensusFile))) return false;
        var (files, hash) = HashTree(dir);
        if (files != found.Files || !string.Equals(hash, found.TreeSha256, StringComparison.Ordinal))
            return false;
        entry = found;
        return true;
    }

    /// <summary>Records a completed assembly (hashing its tree) and persists the manifest atomically.</summary>
    public CheckpointEntry Record(
        string assembly, string relativeDirectory, string fingerprint, string censusFile,
        int types, int methodsLifted, bool substituted, string? stubFile, string? cppFile)
    {
        var (files, hash) = HashTree(Path.Combine(_outDir, relativeDirectory));
        var entry = new CheckpointEntry(assembly, relativeDirectory, fingerprint, files, hash,
            censusFile, types, methodsLifted, substituted, stubFile, cppFile);
        _entries[assembly] = entry;
        Save();
        return entry;
    }

    public void Save()
    {
        Directory.CreateDirectory(CheckpointDir);
        var assemblies = new JsonArray();
        foreach (var entry in _entries.Values.OrderBy(e => e.Assembly, StringComparer.Ordinal))
        {
            assemblies.Add((JsonNode)new JsonObject
            {
                ["assembly"] = entry.Assembly,
                ["directory"] = entry.Directory,
                ["fingerprint"] = entry.Fingerprint,
                ["files"] = entry.Files,
                ["treeSha256"] = entry.TreeSha256,
                ["censusFile"] = entry.CensusFile,
                ["types"] = entry.Types,
                ["methodsLifted"] = entry.MethodsLifted,
                ["substituted"] = entry.Substituted,
                ["stubFile"] = entry.StubFile,
                ["cppFile"] = entry.CppFile,
            });
        }
        var root = new JsonObject
        {
            ["schemaVersion"] = 1,
            ["assemblies"] = assemblies,
        };
        var manifestPath = Path.Combine(CheckpointDir, "manifest.json");
        var temp = manifestPath + $".tmp-{Guid.NewGuid():N}";
        try
        {
            File.WriteAllText(temp, root.ToJsonString(new JsonSerializerOptions { WriteIndented = true }) + "\n",
                new UTF8Encoding(false));
            File.Move(temp, manifestPath, overwrite: true);
        }
        finally
        {
            if (File.Exists(temp)) File.Delete(temp);
        }
    }

    /// <summary>
    /// Deterministic tree hash: SHA-256 over sorted relative paths and per-file SHA-256.
    /// Order-preserving by construction — parallel writers cannot change the result.
    /// </summary>
    public static (int Files, string Sha256) HashTree(string directory)
    {
        var root = Path.GetFullPath(directory);
        var files = Directory.EnumerateFiles(root, "*", SearchOption.AllDirectories)
            .Select(f => Path.GetRelativePath(root, f).Replace(Path.DirectorySeparatorChar, '/'))
            .OrderBy(f => f, StringComparer.Ordinal)
            .ToList();
        using var sha = SHA256.Create();
        foreach (var relative in files)
        {
            var pathBytes = Encoding.UTF8.GetBytes(relative + "\n");
            sha.TransformBlock(pathBytes, 0, pathBytes.Length, null, 0);
            using var stream = File.OpenRead(Path.Combine(root, relative.Replace('/', Path.DirectorySeparatorChar)));
            var fileHash = SHA256.HashData(stream);
            sha.TransformBlock(fileHash, 0, fileHash.Length, null, 0);
        }
        sha.TransformFinalBlock([], 0, 0);
        return (files.Count, Convert.ToHexString(sha.Hash!).ToLowerInvariant());
    }

    /// <summary>
    /// Input fingerprint for resume: SHA-256 of the native binary and metadata file
    /// contents when they are plain files (archives fall back to inventory + mode),
    /// plus the export options that change output bytes.
    /// </summary>
    public static string InputFingerprint(Il2CppWorkspace ws, string assembly, bool includeIl)
    {
        var sb = new StringBuilder();
        sb.Append(ws.ModeLabel).Append('|').Append(ws.SubstituteBcl).Append('|')
            .Append(includeIl).Append('|').Append(assembly).Append('|')
            .Append(ws.Model.Statistics.Types).Append('|').Append(ws.Model.Statistics.Methods);
        foreach (var path in new[] { ws.Files.BinaryPath, ws.Files.MetadataPath })
        {
            sb.Append('|');
            if (path is not null && File.Exists(path))
            {
                using var stream = File.OpenRead(path);
                sb.Append(Convert.ToHexString(SHA256.HashData(stream)).ToLowerInvariant());
            }
            else
            {
                sb.Append("archive-or-missing");
            }
        }
        return Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(sb.ToString())))
            .ToLowerInvariant();
    }
}
