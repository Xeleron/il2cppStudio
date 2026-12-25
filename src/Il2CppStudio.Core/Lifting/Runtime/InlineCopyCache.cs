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
/// identity, the ABI, every matcher kill-switch in effect, and a digest of the
/// helper classification (kinds and export names) the candidate set was
/// derived from — so a changed binary, metadata, build, signature library,
/// helper result, or matcher configuration cannot hit a stale entry: a sweep
/// run with a tier disabled must never be served to a later load that has it
/// enabled (or the reverse), or the matched count depends on which load
/// happened to write the cache first. Entries are validated against the
/// live candidate set and symbol map on read; anything inconsistent is a miss
/// and the sweep recomputes. <c>IL2CPPSTUDIO_NO_CACHE=1</c> disables it with
/// the other derived-data caches (cold measurement).
///
/// Attribution tiers that prove identity from the copy body itself
/// (self-spec, rgctx-chain, call-site rebinding) record the copy's own
/// address as the original's address: there is no registered body at that
/// address to resolve against, so the record carries the proven identity
/// (method/spec indices and display name) and read-back reconstructs it
/// directly. Requiring a registered original for those records made every
/// warm load miss and re-run the whole sweep.
/// </summary>
internal static class InlineCopyCache
{
    private const uint Magic = 0x4343494C; // "ILCC"
    private const int FormatVersion = 2;
    private const int MaxMatches = 1_000_000;
    private const int MaxNameLength = 8192;

    /// <summary>Environment kill-switches that change what the matcher attributes.
    /// Every one is part of the cache key.</summary>
    internal static readonly string[] MatcherSwitches =
    [
        "IL2CPPSTUDIO_NO_GENERIC_SPEC_COPY",
        "IL2CPPSTUDIO_NO_GENERIC_SPEC_NORM",
        "IL2CPPSTUDIO_NO_GENERIC_SPEC_REBIND",
        "IL2CPPSTUDIO_NO_GENERIC_SPEC_SELF",
        "IL2CPPSTUDIO_NO_GENERIC_SPEC_RGCTX_CHAIN",
        "IL2CPPSTUDIO_NO_GENERIC_MARKER_ONLY",
    ];

    public static bool IsDisabled => Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_CACHE") == "1";

    private static string CacheDirectory => Path.Combine(SecureCache.Root, "inline-copy-cache");

    /// <summary>Digest of the matcher kill-switch state, so sweeps run under
    /// different switch settings never share a cache entry.</summary>
    internal static byte[] MatcherSwitchDigest(Func<string, string?> getVariable)
    {
        using var hasher = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        foreach (var name in MatcherSwitches)
        {
            hasher.AppendData(Encoding.UTF8.GetBytes(name));
            hasher.AppendData([0]);
            hasher.AppendData(Encoding.UTF8.GetBytes(getVariable(name) ?? ""));
            hasher.AppendData([0]);
        }
        return hasher.GetHashAndReset();
    }

    public static string ComputeKey(IBinaryImage image, GlobalMetadata md, RuntimeHelperMap map, NativeAbi abi)
    {
        using var hasher = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        Span<byte> word = stackalloc byte[8];
        BinaryPrimitives.WriteInt32LittleEndian(word[..4], FormatVersion);
        hasher.AppendData(word[..4]);
        BinaryPrimitives.WriteInt32LittleEndian(word[..4], (int)abi);
        hasher.AppendData(word[..4]);
        Span<byte> mvid = stackalloc byte[16];
        typeof(InlineCopyCache).Assembly.ManifestModule.ModuleVersionId.TryWriteBytes(mvid);
        hasher.AppendData(mvid);
        hasher.AppendData(MatcherSwitchDigest(Environment.GetEnvironmentVariable));
        // Helper classification digest: candidate set and attribution inputs.
        // Export names are included by value, not just presence: the callee
        // matcher treats known CRT names differently from other exports.
        foreach (var va in map.Stats.Keys.OrderBy(v => v))
        {
            BinaryPrimitives.WriteUInt64LittleEndian(word, va);
            hasher.AppendData(word);
            BinaryPrimitives.WriteInt32LittleEndian(word[..4], (int)map.KindOf(va));
            hasher.AppendData(word[..4]);
            hasher.AppendData(Encoding.UTF8.GetBytes(map.ExportNames.GetValueOrDefault(va) ?? ""));
            hasher.AppendData([0]);
        }
        var helperDigest = hasher.GetHashAndReset();
        return SecureCache.ContentKey("inline-copy-v2", helperDigest, image.Data, md.RawFileMemory);
    }

    public static bool TryRead(
        string key,
        IReadOnlySet<ulong> candidates,
        MethodAddressMap addressMap,
        out List<InlineCopyMatch> matches) =>
        TryRead(key, candidates, addressMap.CandidatesAt, out matches, CacheDirectory, IsDisabled);

    internal static bool TryRead(
        string key,
        IReadOnlySet<ulong> candidates,
        Func<ulong, IReadOnlyList<NativeSymbol>> candidatesAt,
        out List<InlineCopyMatch> matches,
        string cacheDirectory,
        bool disabled)
    {
        matches = [];
        if (disabled || string.IsNullOrEmpty(key)) return false;
        var path = Path.Combine(cacheDirectory, SafePath.SanitizeSegment(key) + ".bin");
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
            var seen = new HashSet<ulong>();
            var result = new List<InlineCopyMatch>(count);
            for (var i = 0; i < count; i++)
            {
                var va = br.ReadUInt64();
                var originalVa = br.ReadUInt64();
                var methodIndex = br.ReadInt32();
                var methodSpecIndex = br.ReadInt32();
                var instructions = br.ReadInt32();
                var displayName = br.ReadString();
                var cppSymbol = br.ReadBoolean() ? br.ReadString() : null;
                if (!candidates.Contains(va) || !seen.Add(va) || instructions < 0
                    || methodIndex < 0 || methodSpecIndex < -1
                    || displayName.Length == 0 || displayName.Length > MaxNameLength
                    || cppSymbol is { Length: > MaxNameLength })
                    return false;
                NativeSymbol original;
                if (originalVa == va)
                {
                    // Self-attributed copy: identity was proven from the body
                    // itself; no registered body exists at this address.
                    original = new NativeSymbol(va, methodIndex, methodSpecIndex, displayName, cppSymbol);
                }
                else
                {
                    var live = candidatesAt(originalVa)
                        .FirstOrDefault(s => s.MethodIndex == methodIndex && s.MethodSpecIndex == methodSpecIndex);
                    if (live is null) return false;
                    original = live;
                }
                result.Add(new InlineCopyMatch(va, original, instructions));
            }
            if (fs.Position != fs.Length) return false;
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

    public static void TryWrite(string key, IReadOnlyList<InlineCopyMatch> matches) =>
        TryWrite(key, matches, CacheDirectory, IsDisabled);

    internal static void TryWrite(string key, IReadOnlyList<InlineCopyMatch> matches, string cacheDirectory, bool disabled)
    {
        if (disabled || string.IsNullOrEmpty(key) || matches.Count > MaxMatches) return;
        var dir = cacheDirectory;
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
                    bw.Write(m.Original.DisplayName);
                    bw.Write(m.Original.CppSymbol is not null);
                    if (m.Original.CppSymbol is { } cpp) bw.Write(cpp);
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
