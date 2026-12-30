using System.Buffers.Binary;
using System.IO.Compression;
using System.Security.Cryptography;
using System.Text;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Decompilation;

internal readonly record struct CachedDecompiledType(int TypeIndex, string FileName, string CSharpText, string IlText);
internal readonly record struct CachedErrorEntry(int TypeIndex, DecompilationErrorLog.Entry Entry);

/// <summary>
/// Compressed per-assembly cache of decompiled C# (and optional IL) type outputs keyed by SHA-256 over the binary/metadata
/// fingerprint, assembly image name, decompilation options, and BCL reference path. Supports both full-assembly hits and
/// incremental subset/partial reuse (merging newly decompiled types sorted by <c>TypeIndex</c>). Written atomically via
/// <see cref="SecureCache.AtomicReplaceFile"/>.
/// </summary>
internal static class DecompileCache
{
    private const uint Magic = 0x43444C49; // "ILDC"
    private const int FormatVersion = 5;
    private const long MaxDecompressedBytes = 1L << 30; // 1 GiB decompression cap

    public static bool IsDisabled => EnvSwitches.IsOn(EnvSwitches.NoCache);

    public static string CacheDirectory
    {
        get
        {
            var overrideDir = EnvSwitches.GetValue(EnvSwitches.CacheDir);
            return !string.IsNullOrWhiteSpace(overrideDir)
                ? overrideDir
                : Path.Combine(SecureCache.Root, "decompile-cache");
        }
    }

    public static string ComputeKey(
        string fingerprint,
        string imageName,
        bool includeIl,
        bool substituteBcl,
        bool showTokens,
        string? bclRefDir,
        bool relaxInlinedAccess = false,
        ICSharpCode.Decompiler.CSharp.LanguageVersion languageVersion = ICSharpCode.Decompiler.CSharp.LanguageVersion.CSharp9_0,
        bool sanitizeNames = false)
    {
        using var hasher = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        Span<byte> hdr = stackalloc byte[13];
        BinaryPrimitives.WriteInt32LittleEndian(hdr[0..4], FormatVersion);
        hdr[4] = includeIl ? (byte)1 : (byte)0;
        hdr[5] = substituteBcl ? (byte)1 : (byte)0;
        hdr[6] = showTokens ? (byte)1 : (byte)0;
        hdr[7] = relaxInlinedAccess ? (byte)1 : (byte)0;
        BinaryPrimitives.WriteInt32LittleEndian(hdr[8..12], (int)CSharpLanguageVersions.Normalize(languageVersion));
        hdr[12] = sanitizeNames ? (byte)1 : (byte)0;
        hasher.AppendData(hdr);

        // Both the transform assembly (deterministic MVID for this build) and the decompiler
        // library it calls into are part of the output contract.
        Span<byte> mvid = stackalloc byte[16];
        typeof(DecompileCache).Assembly.ManifestModule.ModuleVersionId.TryWriteBytes(mvid);
        hasher.AppendData(mvid);
        typeof(ICSharpCode.Decompiler.CSharp.CSharpDecompiler).Assembly.ManifestModule.ModuleVersionId.TryWriteBytes(mvid);
        hasher.AppendData(mvid);

        AppendLengthPrefixedUtf8(hasher, fingerprint);
        AppendLengthPrefixedUtf8(hasher, imageName);
        AppendLengthPrefixedUtf8(hasher, bclRefDir ?? "");

        Span<byte> hash = stackalloc byte[32];
        hasher.TryGetHashAndReset(hash, out _);
        return Convert.ToHexString(hash).ToLowerInvariant();
    }

    private static void AppendLengthPrefixedUtf8(IncrementalHash hasher, string value)
    {
        var bytes = Encoding.UTF8.GetBytes(value);
        Span<byte> lenBuf = stackalloc byte[4];
        BinaryPrimitives.WriteInt32LittleEndian(lenBuf, bytes.Length);
        hasher.AppendData(lenBuf);
        hasher.AppendData(bytes);
    }

    public static bool TryRead(string cacheKey, out List<CachedDecompiledType> entries, string? cacheDir = null) =>
        TryRead(cacheKey, out entries, out _, cacheDir);

    public static bool TryRead(
        string cacheKey,
        out List<CachedDecompiledType> entries,
        out List<DecompilationErrorLog.Entry> errorEntries,
        string? cacheDir = null)
    {
        entries = [];
        errorEntries = [];
        if (!TryReadMap(cacheKey, out var byType, out var taggedErrors, cacheDir))
            return false;
        entries = [.. byType.Values.OrderBy(static e => e.TypeIndex)];
        errorEntries = [.. taggedErrors.Select(static e => e.Entry)];
        return true;
    }

    public static bool TryReadMap(
        string cacheKey,
        out Dictionary<int, CachedDecompiledType> byType,
        out List<CachedErrorEntry> errorEntries,
        string? cacheDir = null)
    {
        byType = [];
        errorEntries = [];
        if (IsDisabled || string.IsNullOrEmpty(cacheKey)) return false;

        var path = Path.Combine(cacheDir ?? CacheDirectory, SafePath.SanitizeSegment(cacheKey) + ".dcache");
        if (!File.Exists(path) || SecureCache.IsSymlink(path)) return false;

        try
        {
            using var fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read);
            using var hdrBr = new BinaryReader(fs, Encoding.UTF8, leaveOpen: true);
            if (fs.Length < 12) return false;
            if (hdrBr.ReadUInt32() != Magic || hdrBr.ReadInt32() != FormatVersion) return false;
            if (hdrBr.ReadString() != cacheKey) return false;

            using var brotli = new BrotliStream(fs, CompressionMode.Decompress, leaveOpen: false);
            using var capped = new CappedReadStream(brotli, MaxDecompressedBytes);
            using var buffered = new BufferedStream(capped, 65536);
            using var br = new BinaryReader(buffered, Encoding.UTF8);
            var count = br.ReadInt32();
            if (count < 0 || count > 2_000_000) return false;
            byType = new Dictionary<int, CachedDecompiledType>(count);
            for (var i = 0; i < count; i++)
            {
                var typeIndex = br.ReadInt32();
                var fileName = br.ReadString();
                var cs = br.ReadString();
                var il = br.ReadString();
                byType[typeIndex] = new CachedDecompiledType(typeIndex, fileName, cs, il);
            }
            var errorCount = br.ReadInt32();
            if (errorCount < 0 || errorCount > 1_000_000) return false;
            errorEntries = new List<CachedErrorEntry>(errorCount);
            for (var i = 0; i < errorCount; i++)
            {
                var ownerTypeIndex = br.ReadInt32();
                var kind = br.ReadString();
                var member = br.ReadString();
                var rva = br.ReadBoolean() ? br.ReadString() : null;
                var message = br.ReadString();
                var action = br.ReadBoolean() ? br.ReadString() : null;
                errorEntries.Add(new CachedErrorEntry(
                    ownerTypeIndex,
                    new DecompilationErrorLog.Entry(default, kind, member, rva, message, action)));
            }
            return true;
        }
        catch
        {
            byType = [];
            errorEntries = [];
            return false;
        }
    }

    public static void Write(
        string cacheKey,
        IReadOnlyList<CachedDecompiledType> entries,
        string? cacheDir = null,
        IReadOnlyList<DecompilationErrorLog.Entry>? errorEntries = null)
    {
        var tagged = errorEntries is null
            ? null
            : errorEntries.Select(static e => new CachedErrorEntry(-1, e)).ToList();
        WriteTagged(cacheKey, entries, tagged, cacheDir);
    }

    public static void WriteMerged(
        string cacheKey,
        IReadOnlyDictionary<int, CachedDecompiledType>? existingTypes,
        IReadOnlyList<CachedDecompiledType> newTypes,
        IReadOnlyList<CachedErrorEntry>? existingErrors,
        IReadOnlyList<CachedErrorEntry>? newErrors,
        string? cacheDir = null)
    {
        var merged = new Dictionary<int, CachedDecompiledType>(
            (existingTypes?.Count ?? 0) + newTypes.Count);
        if (existingTypes is not null)
        {
            foreach (var (k, v) in existingTypes)
                merged[k] = v;
        }
        var updatedIndices = new HashSet<int>(newTypes.Count);
        foreach (var e in newTypes)
        {
            merged[e.TypeIndex] = e;
            updatedIndices.Add(e.TypeIndex);
        }

        var mergedErrors = new List<CachedErrorEntry>();
        if (existingErrors is not null)
        {
            foreach (var err in existingErrors)
            {
                if (err.TypeIndex >= 0 && !updatedIndices.Contains(err.TypeIndex))
                    mergedErrors.Add(err);
            }
        }
        if (newErrors is not null)
            mergedErrors.AddRange(newErrors);

        WriteTagged(cacheKey, [.. merged.Values.OrderBy(static e => e.TypeIndex)], mergedErrors, cacheDir);
    }

    public static void WriteTagged(
        string cacheKey,
        IReadOnlyList<CachedDecompiledType> entries,
        IReadOnlyList<CachedErrorEntry>? errorEntries,
        string? cacheDir = null)
    {
        if (IsDisabled || string.IsNullOrEmpty(cacheKey)) return;

        var sorted = entries.OrderBy(static e => e.TypeIndex).ToList();
        var dir = cacheDir ?? CacheDirectory;
        var safeKey = SafePath.SanitizeSegment(cacheKey);
        var path = Path.Combine(dir, safeKey + ".dcache");
        var tmp = Path.Combine(dir, $"{safeKey}.{Guid.NewGuid():N}.tmp");
        try
        {
            SecureCache.CreatePrivateDirectory(dir);
            using (var fs = new FileStream(tmp, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            {
                using (var hdrBw = new BinaryWriter(fs, Encoding.UTF8, leaveOpen: true))
                {
                    hdrBw.Write(Magic);
                    hdrBw.Write(FormatVersion);
                    hdrBw.Write(cacheKey);
                }
                using var brotli = new BrotliStream(fs, new BrotliCompressionOptions { Quality = 0 }, leaveOpen: false);
                using var buffered = new BufferedStream(brotli, 65536);
                using var bw = new BinaryWriter(buffered, Encoding.UTF8);
                bw.Write(sorted.Count);
                foreach (var e in sorted)
                {
                    bw.Write(e.TypeIndex);
                    bw.Write(e.FileName);
                    bw.Write(e.CSharpText);
                    bw.Write(e.IlText);
                }
                bw.Write(errorEntries?.Count ?? 0);
                if (errorEntries is not null)
                {
                    foreach (var te in errorEntries)
                    {
                        var e = te.Entry;
                        bw.Write(te.TypeIndex);
                        bw.Write(e.Kind);
                        bw.Write(e.Member);
                        bw.Write(e.Rva is not null);
                        if (e.Rva is not null) bw.Write(e.Rva);
                        bw.Write(e.Message);
                        bw.Write(e.Action is not null);
                        if (e.Action is not null) bw.Write(e.Action);
                    }
                }
            }
            SecureCache.RestrictFile(tmp);
            SecureCache.AtomicReplaceFile(tmp, path);
        }
        catch
        {
            try { if (File.Exists(tmp)) File.Delete(tmp); } catch { /* best-effort temp cleanup */ }
        }
    }

    /// <summary>Read stream that fails fast once a decompression budget is exceeded (zip-bomb guard).</summary>
    private sealed class CappedReadStream(Stream inner, long limit) : Stream
    {
        private long _read;
        public override bool CanRead => true;
        public override bool CanSeek => false;
        public override bool CanWrite => false;
        public override long Length => throw new NotSupportedException();
        public override long Position { get => _read; set => throw new NotSupportedException(); }
        public override void Flush() { }
        public override int Read(byte[] buffer, int offset, int count)
        {
            var n = inner.Read(buffer, offset, count);
            _read += n;
            if (_read > limit) throw new InvalidDataException("Decompressed cache exceeds size limit.");
            return n;
        }
        public override long Seek(long offset, SeekOrigin origin) => throw new NotSupportedException();
        public override void SetLength(long value) => throw new NotSupportedException();
        public override void Write(byte[] buffer, int offset, int count) => throw new NotSupportedException();
        protected override void Dispose(bool disposing)
        {
            if (disposing) inner.Dispose();
            base.Dispose(disposing);
        }
    }
}
