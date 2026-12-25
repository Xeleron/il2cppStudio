using System.Buffers.Binary;
using System.Security.Cryptography;
using System.Text;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// Content-addressed cache of inline-copy attribution (<see cref="InlineCopyMatcher"/>),
/// the whole-image disassembly sweep that otherwise repeats on every load.
/// Keyed by SHA-256 over the full binary and metadata contents, this build's
/// identity, and a digest of the helper classification the candidate set was
/// derived from — so a changed binary, metadata, build, signature library or
/// helper result cannot hit a stale entry. Entries are validated against the
/// live candidate set and symbol map on read; anything inconsistent is a miss
/// and the sweep recomputes. <c>IL2CPPSTUDIO_NO_CACHE=1</c> disables it with
/// the other derived-data caches (cold measurement).
/// </summary>
internal static class InlineCopyCache
{
    private const uint Magic = 0x4343494C; // "ILCC"
    private const int FormatVersion = 1;
    private const int MaxMatches = 1_000_000;

    public static bool IsDisabled => Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_CACHE") == "1";

    private static string CacheDirectory => Path.Combine(SecureCache.Root, "inline-copy-cache");

    public static string ComputeKey(IBinaryImage image, GlobalMetadata md, RuntimeHelperMap map)
    {
        using var hasher = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        Span<byte> word = stackalloc byte[8];
        BinaryPrimitives.WriteInt32LittleEndian(word[..4], FormatVersion);
        hasher.AppendData(word[..4]);
        Span<byte> mvid = stackalloc byte[16];
        typeof(InlineCopyCache).Assembly.ManifestModule.ModuleVersionId.TryWriteBytes(mvid);
        hasher.AppendData(mvid);
        // Helper classification digest: candidate set and attribution inputs.
        foreach (var va in map.Stats.Keys.OrderBy(v => v))
        {
            BinaryPrimitives.WriteUInt64LittleEndian(word, va);
            hasher.AppendData(word);
            BinaryPrimitives.WriteInt32LittleEndian(word[..4], (int)map.KindOf(va));
            hasher.AppendData(word[..4]);
            hasher.AppendData(map.ExportNames.ContainsKey(va) ? [1] : [0]);
        }
        var helperDigest = hasher.GetHashAndReset();
        return SecureCache.ContentKey("inline-copy-v1", helperDigest, image.Data, md.RawFileMemory);
    }

    public static bool TryRead(
        string key,
        IReadOnlySet<ulong> candidates,
        MethodAddressMap addressMap,
        out List<InlineCopyMatch> matches)
    {
        matches = [];
        if (IsDisabled || string.IsNullOrEmpty(key)) return false;
        var path = Path.Combine(CacheDirectory, SafePath.SanitizeSegment(key) + ".bin");
        if (!File.Exists(path) || SecureCache.IsSymlink(path)) return false;
        try
        {
            using var fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read);
            using var br = new BinaryReader(fs, Encoding.UTF8);
            if (fs.Length < 12 || br.ReadUInt32() != Magic || br.ReadInt32() != FormatVersion)
                return false;
            if (br.ReadString() != key) return false;
            var count = br.ReadInt32();
            if (count < 0 || count > MaxMatches) return false;
            const int recordBytes = 8 + 8 + 4 + 4 + 4;
            if (fs.Length != fs.Position + (long)count * recordBytes) return false;
            var seen = new HashSet<ulong>();
            var result = new List<InlineCopyMatch>(count);
            for (var i = 0; i < count; i++)
            {
                var va = br.ReadUInt64();
                var originalVa = br.ReadUInt64();
                var methodIndex = br.ReadInt32();
                var methodSpecIndex = br.ReadInt32();
                var instructions = br.ReadInt32();
                if (!candidates.Contains(va) || !seen.Add(va) || instructions < 0)
                    return false;
                var original = addressMap.CandidatesAt(originalVa)
                    .FirstOrDefault(s => s.MethodIndex == methodIndex && s.MethodSpecIndex == methodSpecIndex);
                if (original is null) return false;
                result.Add(new InlineCopyMatch(va, original, instructions));
            }
            result.Sort((a, b) => a.Va.CompareTo(b.Va));
            matches = result;
            return true;
        }
        catch
        {
            matches = [];
            return false;
        }
    }

    public static void TryWrite(string key, IReadOnlyList<InlineCopyMatch> matches)
    {
        if (IsDisabled || string.IsNullOrEmpty(key) || matches.Count > MaxMatches) return;
        var dir = CacheDirectory;
        var path = Path.Combine(dir, SafePath.SanitizeSegment(key) + ".bin");
        var tmp = Path.Combine(dir, $"{SafePath.SanitizeSegment(key)}.{Guid.NewGuid():N}.tmp");
        try
        {
            SecureCache.CreatePrivateDirectory(dir);
            using (var fs = new FileStream(tmp, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            using (var bw = new BinaryWriter(fs, Encoding.UTF8))
            {
                bw.Write(Magic);
                bw.Write(FormatVersion);
                bw.Write(key);
                bw.Write(matches.Count);
                foreach (var m in matches.OrderBy(m => m.Va))
                {
                    bw.Write(m.Va);
                    bw.Write(m.Original.Va);
                    bw.Write(m.Original.MethodIndex);
                    bw.Write(m.Original.MethodSpecIndex);
                    bw.Write(m.Instructions);
                }
            }
            SecureCache.RestrictFile(tmp);
            File.Move(tmp, path, overwrite: true);
        }
        catch
        {
            try { if (File.Exists(tmp)) File.Delete(tmp); } catch { /* best-effort temp cleanup */ }
        }
    }
}
