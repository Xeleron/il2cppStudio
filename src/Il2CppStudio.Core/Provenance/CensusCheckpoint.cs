using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Provenance;

/// <summary>Outcome of a checkpointed census: merged report plus resume accounting.</summary>
public sealed record CensusCheckpointResult(
    CensusReport Report,
    int Chunks,
    int ResumedChunks,
    int Methods);

/// <summary>
/// Whole-game census in bounded, resumable chunks. Methods are grouped into
/// consecutive chunks of at most a method budget (a single assembly larger than
/// the budget is split across chunks); each chunk is lifted, classified, and persisted
/// as a census fragment plus a manifest entry (input fingerprint + fragment
/// SHA-256) before the next chunk starts, and its lift results are evicted so
/// peak memory tracks one chunk plus the merged report, not the whole game.
/// With resume, a chunk is skipped only when the manifest fingerprint matches
/// the current input/options <b>and</b> the fragment hash verifies — a corrupt
/// or stale fragment is recomputed, never trusted. The merged report is built
/// from the fragments with the same deterministic aggregation as an
/// uninterrupted census, so resumed and uninterrupted runs agree.
/// </summary>
public static class CensusCheckpoint
{
    public const string CheckpointDirectoryName = "_census-checkpoint";
    public const int DefaultChunkMethodBudget = 5_000;

    /// <summary>Groups assemblies (name order) into bounded consecutive chunks.</summary>
    internal static List<List<AssemblyModel>> ChunkAssemblies(
        IReadOnlyList<AssemblyModel> assemblies, int methodBudget)
    {
        var chunks = new List<List<AssemblyModel>>();
        var current = new List<AssemblyModel>();
        var currentMethods = 0;
        foreach (var asm in assemblies)
        {
            var methods = CountMethods(asm);
            if (current.Count > 0 && currentMethods + methods > methodBudget)
            {
                chunks.Add(current);
                current = [];
                currentMethods = 0;
            }
            current.Add(asm);
            currentMethods += methods;
        }
        if (current.Count > 0) chunks.Add(current);
        return chunks;
    }

    /// <summary>One bounded chunk: assemblies touched plus the exact method slice.</summary>
    internal sealed record ChunkSlice(List<AssemblyModel> Assemblies, List<int> MethodIndices);

    /// <summary>
    /// Groups methods (assembly name order, then type/method order) into chunks
    /// of at most <paramref name="methodBudget"/> methods, splitting assemblies
    /// larger than the budget. Assembly-granular chunks OOMed on the whole-game
    /// sample (a 37k-method assembly, then cumulative BCL lifting); the slice
    /// bound plus eviction and a compacting collection between chunks is what
    /// keeps peak memory tracking one chunk.
    /// </summary>
    internal static List<ChunkSlice> ChunkSlices(
        IReadOnlyList<AssemblyModel> assemblies, int methodBudget)
    {
        var chunks = new List<ChunkSlice>();
        var current = new ChunkSlice([], []);
        foreach (var asm in assemblies)
        {
            foreach (var index in MethodIndices([asm]))
            {
                if (current.MethodIndices.Count >= methodBudget)
                {
                    chunks.Add(current);
                    current = new ChunkSlice([], []);
                }
                if (current.Assemblies.Count == 0 || current.Assemblies[^1] != asm)
                    current.Assemblies.Add(asm);
                current.MethodIndices.Add(index);
            }
        }
        if (current.MethodIndices.Count > 0) chunks.Add(current);
        return chunks;
    }

    private static int CountMethods(AssemblyModel asm)
    {
        var count = 0;
        void Walk(TypeModel type)
        {
            count += type.Methods.Count;
            foreach (var nested in type.NestedTypes) Walk(nested);
        }
        foreach (var ns in asm.Namespaces)
            foreach (var type in ns.Types)
                Walk(type);
        return count;
    }

    public static CensusCheckpointResult Build(
        Il2CppWorkspace ws,
        string outDir,
        Func<AssemblyModel, bool>? filter = null,
        bool resume = false,
        int chunkMethodBudget = DefaultChunkMethodBudget,
        IProgress<string>? progress = null,
        CancellationToken ct = default)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(outDir);
        if (chunkMethodBudget <= 0)
            throw new ArgumentOutOfRangeException(nameof(chunkMethodBudget), "chunk budget must be positive");
        var assemblies = ws.Model.Assemblies
            .Where(a => filter is null || filter(a))
            .OrderBy(a => a.Name, StringComparer.Ordinal)
            .ToList();
        var chunks = ChunkSlices(assemblies, chunkMethodBudget);
        var checkpointDir = Path.Combine(Path.GetFullPath(outDir), CheckpointDirectoryName);
        Directory.CreateDirectory(checkpointDir);

        // One fingerprint for the whole run: hashing the binary+metadata per
        // chunk would dominate small chunks. Chunk shape is part of it, so a
        // different budget or assembly selection never resumes stale fragments.
        var fingerprint = Fingerprint(ws, assemblies, chunkMethodBudget);
        var manifest = resume ? LoadManifest(checkpointDir, fingerprint) : new Dictionary<int, ManifestEntry>();
        var fragmentPaths = new List<string>(chunks.Count);
        var resumed = 0;
        var methods = 0;

        for (var i = 0; i < chunks.Count; i++)
        {
            ct.ThrowIfCancellationRequested();
            var chunk = chunks[i];
            var chunkAssemblies = chunk.Assemblies;
            var fragmentName = $"chunk-{i:D3}.census.json";
            var fragmentPath = Path.Combine(checkpointDir, fragmentName);
            if (resume
                && manifest.TryGetValue(i, out var entry)
                && entry.Assemblies.SequenceEqual(chunkAssemblies.Select(a => a.Name), StringComparer.Ordinal)
                && File.Exists(fragmentPath)
                && HashFile(fragmentPath) == entry.FragmentSha256
                && TryReadFragment(fragmentPath, out var resumedFragment))
            {
                resumed++;
                methods += entry.Methods;
                fragmentPaths.Add(fragmentPath);
                progress?.Report(
                    $"Census chunk {i + 1}/{chunks.Count} resumed ({chunkAssemblies.Count} assemblies, {entry.Methods:N0} methods).");
                continue;
            }

            var names = chunkAssemblies.Select(a => a.Name).ToHashSet(StringComparer.Ordinal);
            // Sub-chunk the slice and evict lift results between sub-chunks:
            // retaining a whole 5,000-method chunk's lift results (plus stub
            // modules) OOMed whole-game census in a BCL-heavy slice even with
            // per-method budgets. Only classified methods accumulate.
            var classified = new List<(string, CensusMethod)>(chunk.MethodIndices.Count);
            var provider = ws.BodyProvider as Lifting.LiftingBodyProvider;
            var priorDegree = provider?.MaxDegreeOfParallelism ?? 0;
            if (provider is not null) provider.MaxDegreeOfParallelism = 1;
            try
            {
                const int subChunkMethods = 500;
                for (var offset = 0; offset < chunk.MethodIndices.Count; offset += subChunkMethods)
                {
                    ct.ThrowIfCancellationRequested();
                    var sub = chunk.MethodIndices.Skip(offset).Take(subChunkMethods).ToList();
                    var part = WorkspaceCensus.Build(ws, a => names.Contains(a.Name),
                        ensureLifted: true, ct: ct, methodIndices: sub.ToHashSet());
                    foreach (var asm in part.Assemblies)
                        foreach (var method in asm.Methods)
                            classified.Add((asm.Name, method));
                    provider?.EvictResults(sub);
                    part = null!;
                    GC.Collect(2, GCCollectionMode.Aggressive, blocking: true, compacting: true);
                    if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_CENSUS_TRACE") == "1")
                        progress?.Report(
                            $"Census chunk {i + 1}/{chunks.Count} sub {offset / subChunkMethods + 1}: " +
                            $"managed {GC.GetTotalMemory(false) / (1024 * 1024):N0} MiB after eviction.");
                }
            }
            finally
            {
                if (provider is not null) provider.MaxDegreeOfParallelism = priorDegree;
            }
            var fragment = CensusClassifier.BuildReport(classified);
            // Evict this chunk's lift results before the next chunk lifts: the
            // fragment on disk is the record, stub bodies stay in their modules.
            // A compacting collection returns the chunk's heap; without it the
            // whole-game run OOMed in chunk 2 despite eviction (fragment
            // reports were also retained then; now only paths are).
            provider?.EvictResults(chunk.MethodIndices);
            WriteJsonAtomic(fragmentPath, fragment);
            manifest[i] = new ManifestEntry(
                chunkAssemblies.Select(a => a.Name).ToList(), fragmentName, HashFile(fragmentPath), fragment.Methods);
            SaveManifest(checkpointDir, fingerprint, chunkMethodBudget, manifest);
            methods += fragment.Methods;
            fragmentPaths.Add(fragmentPath);
            progress?.Report(
                $"Census chunk {i + 1}/{chunks.Count} done ({chunkAssemblies.Count} assemblies, {fragment.Methods:N0} methods).");
            fragment = null!;
            GC.Collect(2, GCCollectionMode.Aggressive, blocking: true, compacting: true);
        }

        // Merge by streaming fragments back one at a time; only the merged
        // method list (the report itself) is retained.
        var merged = new List<(string, CensusMethod)>(methods);
        foreach (var path in fragmentPaths)
        {
            if (!TryReadFragment(path, out var fragment))
                throw new InvalidOperationException($"census fragment unreadable: {path}");
            foreach (var asm in fragment.Assemblies)
                foreach (var method in asm.Methods)
                    merged.Add((asm.Name, method));
        }
        var report = CensusClassifier.BuildReport(merged);
        return new CensusCheckpointResult(report, chunks.Count, resumed, methods);
    }

    private static IEnumerable<int> MethodIndices(List<AssemblyModel> chunk)
    {
        foreach (var asm in chunk)
            foreach (var ns in asm.Namespaces)
                foreach (var type in ns.Types)
                    foreach (var index in MethodIndices(type))
                        yield return index;

        static IEnumerable<int> MethodIndices(TypeModel type)
        {
            foreach (var method in type.Methods) yield return method.Index;
            foreach (var nested in type.NestedTypes)
                foreach (var index in MethodIndices(nested))
                    yield return index;
        }
    }

    private sealed record ManifestEntry(
        IReadOnlyList<string> Assemblies, string FragmentFile, string FragmentSha256, int Methods);

    private static string Fingerprint(
        Il2CppWorkspace ws, IReadOnlyList<AssemblyModel> assemblies, int chunkMethodBudget)
    {
        var sb = new StringBuilder();
        sb.Append(ExportCheckpoint.InputFingerprint(ws, "census", includeIl: false));
        sb.Append('|').Append(chunkMethodBudget);
        foreach (var asm in assemblies) sb.Append('|').Append(asm.Name);
        return Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(sb.ToString())))
            .ToLowerInvariant();
    }

    private static Dictionary<int, ManifestEntry> LoadManifest(string checkpointDir, string fingerprint)
    {
        var entries = new Dictionary<int, ManifestEntry>();
        var path = Path.Combine(checkpointDir, "manifest.json");
        if (!File.Exists(path)) return entries;
        try
        {
            var root = JsonNode.Parse(File.ReadAllText(path)) as JsonObject;
            if (root?["fingerprint"]?.GetValue<string>() != fingerprint) return entries;
            if (root["chunks"] is not JsonArray chunks) return entries;
            foreach (var node in chunks)
            {
                if (node is not JsonObject obj) continue;
                var index = obj["index"]?.GetValue<int>() ?? -1;
                if (index < 0) continue;
                var assemblies = (obj["assemblies"] as JsonArray)?
                    .Select(n => n?.GetValue<string>() ?? "").ToList() ?? [];
                entries[index] = new ManifestEntry(
                    assemblies,
                    obj["fragmentFile"]?.GetValue<string>() ?? "",
                    obj["fragmentSha256"]?.GetValue<string>() ?? "",
                    obj["methods"]?.GetValue<int>() ?? 0);
            }
        }
        catch (Exception ex) when (ex is JsonException or IOException or InvalidOperationException)
        {
            // A corrupt manifest means no chunk is trusted; everything recomputes.
            entries.Clear();
        }
        return entries;
    }

    private static void SaveManifest(
        string checkpointDir, string fingerprint, int chunkMethodBudget,
        Dictionary<int, ManifestEntry> manifest)
    {
        var chunks = new JsonArray();
        foreach (var (index, entry) in manifest.OrderBy(kv => kv.Key))
        {
            chunks.Add((JsonNode)new JsonObject
            {
                ["index"] = index,
                ["assemblies"] = new JsonArray(entry.Assemblies.Select(a => (JsonNode)a).ToArray()),
                ["fragmentFile"] = entry.FragmentFile,
                ["fragmentSha256"] = entry.FragmentSha256,
                ["methods"] = entry.Methods,
            });
        }
        var root = new JsonObject
        {
            ["schemaVersion"] = 1,
            ["fingerprint"] = fingerprint,
            ["chunkMethodBudget"] = chunkMethodBudget,
            ["chunks"] = chunks,
        };
        WriteTextAtomic(Path.Combine(checkpointDir, "manifest.json"),
            root.ToJsonString(new JsonSerializerOptions { WriteIndented = true }) + "\n");
    }

    private static bool TryReadFragment(string path, out CensusReport fragment)
    {
        try
        {
            fragment = JsonSerializer.Deserialize(
                File.ReadAllText(path), WorkspaceSerializer.JsonContext.CensusReport)!;
            return fragment is not null;
        }
        catch (Exception ex) when (ex is JsonException or IOException or InvalidOperationException)
        {
            fragment = null!;
            return false;
        }
    }

    private static void WriteJsonAtomic(string path, CensusReport fragment)
    {
        var temp = path + $".tmp-{Guid.NewGuid():N}";
        try
        {
            WorkspaceSerializer.WriteJson(temp, fragment, WorkspaceSerializer.JsonContext.CensusReport);
            File.Move(temp, path, overwrite: true);
        }
        finally
        {
            if (File.Exists(temp)) File.Delete(temp);
        }
    }

    private static void WriteTextAtomic(string path, string text)
    {
        var temp = path + $".tmp-{Guid.NewGuid():N}";
        try
        {
            File.WriteAllText(temp, text, new UTF8Encoding(false));
            File.Move(temp, path, overwrite: true);
        }
        finally
        {
            if (File.Exists(temp)) File.Delete(temp);
        }
    }

    private static string HashFile(string path)
    {
        using var stream = File.OpenRead(path);
        return Convert.ToHexString(SHA256.HashData(stream)).ToLowerInvariant();
    }
}
