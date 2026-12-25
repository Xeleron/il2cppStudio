using System.Buffers.Binary;
using System.Security.Cryptography;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Registration;

internal readonly record struct CachedRegistration(
    ulong MetadataRegistrationVa,
    ulong CodeRegistrationVa,
    ulong CodeGenModulesArrayVa,
    Dictionary<ulong, MetadataUsage> MetadataUsages);

/// <summary>
/// Binary cache of scanned IL2CPP registration VAs and runtime metadata-usage globals keyed by SHA-256 over the
/// <b>full contents</b> of the binary and <c>global-metadata.dat</c> (no name/length/mtime shortcuts, so a
/// same-length same-mtime modification cannot hit a stale entry). Stored in the per-user private cache root;
/// the embedded key is verified on read and symlinked cache files are never trusted.
/// </summary>
internal static class RegistrationCache
{
    private const uint Magic = 0x43524C49; // "ILRC"
    private const int FormatVersion = 3;

    public static string CacheDirectory
    {
        get
        {
            var overrideDir = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_REG_CACHE_DIR");
            return !string.IsNullOrWhiteSpace(overrideDir)
                ? overrideDir
                : Path.Combine(SecureCache.Root, "reg-cache");
        }
    }

    public static string ComputeKey(IBinaryImage image, GlobalMetadata md)
    {
        // The build identity is part of the key: the cached usages are the
        // output of this build's scan logic, and serving a previous build's
        // scan to a load whose matcher expects the current one makes results
        // depend on which build populated the cache first.
        Span<byte> header = stackalloc byte[32];
        BinaryPrimitives.WriteInt32LittleEndian(header[0..4], FormatVersion);
        BinaryPrimitives.WriteInt32LittleEndian(header[4..8], image.Is64Bit ? 8 : 4);
        BinaryPrimitives.WriteInt32LittleEndian(header[8..12], md.Version.Major);
        BinaryPrimitives.WriteInt32LittleEndian(header[12..16], md.Version.Minor);
        typeof(RegistrationCache).Assembly.ManifestModule.ModuleVersionId.TryWriteBytes(header[16..32]);
        return SecureCache.ContentKey("reg-cache", header.ToArray(), image.Data, md.RawFileMemory);
    }

    public static bool TryRead(IBinaryImage image, GlobalMetadata md, out CachedRegistration cached, string? cacheDir = null)
    {
        cached = default;
        var key = ComputeKey(image, md);
        var cachePath = Path.Combine(cacheDir ?? CacheDirectory, key + ".bin");
        if (!File.Exists(cachePath) || SecureCache.IsSymlink(cachePath)) return false;

        try
        {
            using var fs = new FileStream(cachePath, FileMode.Open, FileAccess.Read, FileShare.Read);
            using var br = new BinaryReader(fs);
            if (fs.Length < 4 + 4 + 8 + 8 + 8 + 4) return false;
            if (br.ReadUInt32() != Magic || br.ReadInt32() != FormatVersion) return false;
            if (br.ReadString() != key) return false;

            var metaVa = br.ReadUInt64();
            var codeVa = br.ReadUInt64();
            var modulesVa = br.ReadUInt64();
            var usageCount = br.ReadInt32();
            if (usageCount < 0 || usageCount > 10_000_000) return false;

            const int recordBytes = 8 + 1 + 4;
            var expectedLength = fs.Position + (long)usageCount * recordBytes;
            if (fs.Length != expectedLength) return false;

            var usages = new Dictionary<ulong, MetadataUsage>(usageCount);
            for (var i = 0; i < usageCount; i++)
            {
                var va = br.ReadUInt64();
                var kindByte = br.ReadByte();
                var idx = br.ReadInt32();
                if (kindByte > (byte)MetadataUsageKind.FieldRva) return false;
                usages[va] = new MetadataUsage(va, (MetadataUsageKind)kindByte, idx);
            }

            cached = new CachedRegistration(metaVa, codeVa, modulesVa, usages);
            return true;
        }
        catch
        {
            return false;
        }
    }

    public static void TryWrite(IBinaryImage image, GlobalMetadata md, in CachedRegistration entry, string? cacheDir = null)
    {
        var dir = cacheDir ?? CacheDirectory;
        var key = ComputeKey(image, md);
        var cachePath = Path.Combine(dir, key + ".bin");
        var tmpPath = Path.Combine(dir, $"{key}.{Guid.NewGuid():N}.tmp");

        try
        {
            SecureCache.CreatePrivateDirectory(dir);
            using (var fs = new FileStream(tmpPath, FileMode.CreateNew, FileAccess.Write, FileShare.None))
            using (var bw = new BinaryWriter(fs))
            {
                bw.Write(Magic);
                bw.Write(FormatVersion);
                bw.Write(key);
                bw.Write(entry.MetadataRegistrationVa);
                bw.Write(entry.CodeRegistrationVa);
                bw.Write(entry.CodeGenModulesArrayVa);
                bw.Write(entry.MetadataUsages.Count);
                foreach (var u in entry.MetadataUsages.Values)
                {
                    bw.Write(u.Va);
                    bw.Write((byte)u.Kind);
                    bw.Write(u.Index);
                }
            }
            SecureCache.RestrictFile(tmpPath);
            File.Move(tmpPath, cachePath, overwrite: true);
        }
        catch
        {
            try { if (File.Exists(tmpPath)) File.Delete(tmpPath); } catch { /* best-effort temp cleanup */ }
        }
    }
}
