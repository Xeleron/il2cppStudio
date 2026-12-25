using System.Buffers.Binary;
using System.IO.Compression;
using System.Text;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Extracts the iOS IL2CPP binary (<c>Payload/&lt;App&gt;.app/Frameworks/UnityFramework.framework/UnityFramework</c>,
/// falling back to the main app executable via <c>Info.plist</c> <c>CFBundleExecutable</c>, app bundle name, or
/// Mach-O header probing), <c>global-metadata.dat</c>, and Unity data headers from an <c>.ipa</c> archive into a cached
/// temp folder without modifying the source archive.
/// </summary>
public static class IpaExtractor
{
    private static readonly string[] WantedExactNames =
    [
        "global-metadata.dat",
        "data.unity3d",
        "globalgamemanagers",
        "mainData",
        "ScriptingAssemblies.json",
        "boot.config",
        "Info.plist",
    ];

    private static readonly HashSet<string> NonBinaryExtensions = new(StringComparer.OrdinalIgnoreCase)
    {
        ".plist", ".png", ".jpg", ".jpeg", ".gif", ".webp", ".car", ".nib", ".storyboardc",
        ".json", ".strings", ".stringsdict", ".mobileprovision", ".txt", ".xml", ".html",
        ".css", ".js", ".ttf", ".otf", ".wav", ".mp3", ".ogg", ".m4a", ".mp4", ".bin",
        ".dat", ".momd", ".mom", ".omo", ".entitlements", ".xcent", ".cer", ".der",
    };

    public static bool IsIpaPath(string path) =>
        Path.GetExtension(path).Equals(".ipa", StringComparison.OrdinalIgnoreCase);

    public static string? Extract(string ipaPath, IDiagnosticSink sink)
    {
        var info = new FileInfo(ipaPath);
        if (!info.Exists)
        {
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.GameFolderNotFound,
                $"'{ipaPath}' does not exist.", new() { File = ipaPath });
            return null;
        }

        var cacheKey = SecureCache.ContentKey([ipaPath], "ipa-v2");
        var (cache, verifiedHit) = SecureCache.Prepare("ipa", cacheKey);
        if (verifiedHit && HasMetadata(cache))
            return cache;

        Directory.CreateDirectory(cache);
        var fullCachePrefix = Path.GetFullPath(cache).TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar)
                              + Path.DirectorySeparatorChar;

        var count = 0;
        try
        {
            using var archive = ZipFile.OpenRead(ipaPath);
            var resolved = ResolveAppBinary(archive);

            foreach (var entry in archive.Entries)
            {
                var norm = NormalizeEntryPath(entry.FullName);
                if (norm.Length == 0 || norm.EndsWith('/')) continue;
                if (!IsWantedEntry(norm, resolved.AppRootPrefix, resolved.BinaryEntryNorm)) continue;

                var target = Path.GetFullPath(Path.Combine(cache, norm.Replace('/', Path.DirectorySeparatorChar)));
                if (!target.StartsWith(fullCachePrefix, StringComparison.OrdinalIgnoreCase)) continue;
                Directory.CreateDirectory(Path.GetDirectoryName(target)!);
                BoundedStream.ExtractEntryCapped(entry, target);
                count++;
            }
        }
        catch (Exception ex)
        {
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.FileAccessFailed,
                $"Failed to extract '{Path.GetFileName(ipaPath)}': {ex.Message}", new() { File = ipaPath }, ex);
            return null;
        }

        if (count > 0 && HasMetadata(cache))
            cache = SecureCache.Publish(cache, cacheKey);
        sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExtractionCompleted,
            $"IPA: extracted {count} IL2CPP files from '{Path.GetFileName(ipaPath)}' to '{cache}'.",
            new() { File = ipaPath });
        return cache;
    }

    public static VirtualArchiveSession? OpenZeroCopy(string ipaPath, IDiagnosticSink sink)
    {
        if (!File.Exists(ipaPath))
        {
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.GameFolderNotFound,
                $"'{ipaPath}' does not exist.", new() { File = ipaPath });
            return null;
        }

        ZipZeroCopyReader? reader = null;
        VirtualFileBuffer? metadata = null;
        string? metadataVirtual = null;
        VirtualFileBuffer? binary = null;
        string? binaryVirtual = null;
        var dataFiles = new Dictionary<string, VirtualFileBuffer>(StringComparer.OrdinalIgnoreCase);

        try
        {
            reader = ZipZeroCopyReader.Open(ipaPath);
            var resolved = ResolveAppBinary(reader);

            foreach (var entry in reader.Entries)
            {
                var norm = NormalizeEntryPath(entry.FullName);
                if (norm.Length == 0 || norm.EndsWith('/')) continue;
                if (!IsWantedEntry(norm, resolved.AppRootPrefix, resolved.BinaryEntryNorm)) continue;

                var vPath = $"{ipaPath}::{norm}";
                var fileName = Path.GetFileName(norm);
                if (fileName.Equals("global-metadata.dat", StringComparison.OrdinalIgnoreCase))
                {
                    metadata ??= reader.OpenBuffer(entry);
                    metadataVirtual ??= vPath;
                    continue;
                }

                if (resolved.BinaryEntryNorm is not null
                    && norm.Equals(resolved.BinaryEntryNorm, StringComparison.OrdinalIgnoreCase))
                {
                    binary ??= reader.OpenBuffer(entry);
                    binaryVirtual ??= vPath;
                    continue;
                }

                if (!dataFiles.ContainsKey(fileName))
                    dataFiles[fileName] = reader.OpenBuffer(entry);
            }

            var session = new VirtualArchiveSession
            {
                PrimaryArchivePath = ipaPath,
                Metadata = metadata,
                MetadataVirtualPath = metadataVirtual,
                Binary = binary,
                BinaryVirtualPath = binaryVirtual,
                DataFiles = dataFiles,
            };
            session.AddOwner(reader);
            sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExtractionCompleted,
                $"IPA: mapped '{Path.GetFileName(ipaPath)}' in-memory (zero-copy metadata={metadata?.IsZeroCopy == true}, zero-copy binary={binary?.IsZeroCopy == true}).",
                new() { File = ipaPath });
            return session;
        }
        catch (Exception ex)
        {
            metadata?.Dispose();
            binary?.Dispose();
            foreach (var d in dataFiles.Values) d.Dispose();
            reader?.Dispose();
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.FileAccessFailed,
                $"Failed to open '{Path.GetFileName(ipaPath)}': {ex.Message}", new() { File = ipaPath }, ex);
            return null;
        }
    }

    private readonly record struct ResolvedAppBinary(string? AppRootPrefix, string? BinaryEntryNorm);

    private static ResolvedAppBinary ResolveAppBinary(ZipArchive archive)
    {
        var entries = new List<(string Norm, long Length, ZipArchiveEntry Entry)>(archive.Entries.Count);
        foreach (var e in archive.Entries)
            entries.Add((NormalizeEntryPath(e.FullName), e.Length, e));

        return ResolveAppBinaryCore(
            entries.Select(e => (e.Norm, e.Length)),
            infoNorm =>
            {
                var entry = entries.FirstOrDefault(x => x.Norm.Equals(infoNorm, StringComparison.OrdinalIgnoreCase)).Entry;
                if (entry is null || entry.Length <= 0 || entry.Length > 4 * 1024 * 1024) return null;
                using var s = entry.Open();
                using var ms = new MemoryStream((int)entry.Length);
                BoundedStream.CopyToCapped(s, ms);
                return ms.ToArray();
            },
            candNorm =>
            {
                var entry = entries.FirstOrDefault(x => x.Norm.Equals(candNorm, StringComparison.OrdinalIgnoreCase)).Entry;
                if (entry is null || entry.Length < 8) return false;
                using var s = entry.Open();
                Span<byte> hdr = stackalloc byte[512];
                var total = 0;
                while (total < hdr.Length)
                {
                    var n = s.Read(hdr[total..]);
                    if (n == 0) break;
                    total += n;
                }
                return MachOBinaryImage.IsMachO(hdr[..total]);
            });
    }

    private static ResolvedAppBinary ResolveAppBinary(ZipZeroCopyReader reader)
    {
        var byNorm = new Dictionary<string, ZipZeroCopyEntry>(StringComparer.OrdinalIgnoreCase);
        foreach (var e in reader.Entries)
        {
            var norm = NormalizeEntryPath(e.FullName);
            if (norm.Length > 0 && !norm.EndsWith('/'))
                byNorm.TryAdd(norm, e);
        }

        return ResolveAppBinaryCore(
            byNorm.Select(kv => (kv.Key, kv.Value.UncompressedSize)),
            infoNorm =>
            {
                if (!byNorm.TryGetValue(infoNorm, out var entry) || entry.UncompressedSize <= 0 || entry.UncompressedSize > 4 * 1024 * 1024)
                    return null;
                using var buf = reader.OpenBuffer(entry);
                return buf.ToByteArray();
            },
            candNorm =>
            {
                if (!byNorm.TryGetValue(candNorm, out var entry) || entry.UncompressedSize < 8)
                    return false;
                using var buf = reader.OpenBuffer(entry);
                var len = Math.Min(buf.Length, 512);
                return MachOBinaryImage.IsMachO(buf.Span[..len]);
            });
    }

    private static ResolvedAppBinary ResolveAppBinaryCore(
        IEnumerable<(string Norm, long Length)> entries,
        Func<string, byte[]?> readPlistBytes,
        Func<string, bool> isMachOEntry)
    {
        string? appRootPrefix = null;
        string? appStem = null;
        string? unityFrameworkNorm = null;
        string? infoPlistNorm = null;
        var topLevelCandidates = new List<(string Norm, string Name, long Length)>();

        foreach (var (norm, length) in entries)
        {
            if (norm.Length == 0 || norm.EndsWith('/')) continue;
            if (!norm.StartsWith("Payload/", StringComparison.OrdinalIgnoreCase)) continue;
            var rest = norm["Payload/".Length..];
            var slash = rest.IndexOf('/');
            if (slash <= 4 || !rest[..slash].EndsWith(".app", StringComparison.OrdinalIgnoreCase)) continue;

            var prefix = "Payload/" + rest[..(slash + 1)];
            if (appRootPrefix is null)
            {
                appRootPrefix = prefix;
                appStem = Path.GetFileNameWithoutExtension(rest[..slash]);
            }
            else if (!prefix.Equals(appRootPrefix, StringComparison.OrdinalIgnoreCase))
            {
                continue;
            }

            var rel = rest[(slash + 1)..];
            if (rel.Equals("Frameworks/UnityFramework.framework/UnityFramework", StringComparison.OrdinalIgnoreCase))
                unityFrameworkNorm = norm;
            else if (rel.Equals("Info.plist", StringComparison.OrdinalIgnoreCase))
                infoPlistNorm = norm;
            else if (!rel.Contains('/') && length >= 8)
                topLevelCandidates.Add((norm, rel, length));
        }

        if (appRootPrefix is null)
            return new ResolvedAppBinary(null, null);
        if (unityFrameworkNorm is not null)
            return new ResolvedAppBinary(appRootPrefix, unityFrameworkNorm);

        // Tier 1 fallback: CFBundleExecutable declared in Payload/<App>.app/Info.plist
        if (infoPlistNorm is not null && readPlistBytes(infoPlistNorm) is { Length: > 0 } plistBytes
            && TryReadBundleExecutable(plistBytes) is { Length: > 0 } cfBundleExe)
        {
            var plistTarget = appRootPrefix + cfBundleExe;
            var match = topLevelCandidates.FirstOrDefault(c => c.Norm.Equals(plistTarget, StringComparison.OrdinalIgnoreCase));
            if (match.Norm is not null && isMachOEntry(match.Norm))
                return new ResolvedAppBinary(appRootPrefix, match.Norm);
        }

        // Tier 2 fallback: Payload/<App>.app/<AppStem>
        if (!string.IsNullOrEmpty(appStem))
        {
            var stemTarget = appRootPrefix + appStem;
            var match = topLevelCandidates.FirstOrDefault(c => c.Norm.Equals(stemTarget, StringComparison.OrdinalIgnoreCase));
            if (match.Norm is not null && isMachOEntry(match.Norm))
                return new ResolvedAppBinary(appRootPrefix, match.Norm);
        }

        // Tier 3 fallback: largest direct top-level file in Payload/<App>.app/ with a Mach-O / Fat Mach-O header
        foreach (var cand in topLevelCandidates
                     .Where(c => IsPlausibleTopLevelAppBinary(c.Name))
                     .OrderByDescending(c => c.Length))
        {
            if (isMachOEntry(cand.Norm))
                return new ResolvedAppBinary(appRootPrefix, cand.Norm);
        }

        return new ResolvedAppBinary(appRootPrefix, null);
    }

    internal static bool IsPlausibleTopLevelAppBinary(string fileName)
    {
        if (string.IsNullOrWhiteSpace(fileName) || fileName.StartsWith('.'))
            return false;
        if (fileName.Equals("PkgInfo", StringComparison.OrdinalIgnoreCase)
            || fileName.Equals("CodeResources", StringComparison.OrdinalIgnoreCase))
            return false;
        var ext = Path.GetExtension(fileName);
        return string.IsNullOrEmpty(ext) || !NonBinaryExtensions.Contains(ext);
    }

    /// <summary>
    /// Reads <c>CFBundleExecutable</c> from either an XML property list or an Apple binary property list
    /// (<c>bplist00</c>) in pure managed code with zero reflection or external dependencies.
    /// </summary>
    internal static string? TryReadBundleExecutable(ReadOnlySpan<byte> data)
    {
        if (data.Length >= 8 && data[..8].SequenceEqual("bplist00"u8))
            return TryReadBinaryPlistKey(data, "CFBundleExecutable");

        var text = Encoding.UTF8.GetString(data);
        const string keyTag = "<key>CFBundleExecutable</key>";
        var keyIdx = text.IndexOf(keyTag, StringComparison.Ordinal);
        if (keyIdx < 0) return null;

        var afterKey = text.AsSpan(keyIdx + keyTag.Length);
        var strOpen = afterKey.IndexOf("<string>", StringComparison.Ordinal);
        if (strOpen < 0) return null;
        var nextKey = afterKey.IndexOf("<key>", StringComparison.Ordinal);
        if (nextKey >= 0 && nextKey < strOpen) return null;

        var valueSpan = afterKey[(strOpen + "<string>".Length)..];
        var strClose = valueSpan.IndexOf("</string>", StringComparison.Ordinal);
        if (strClose < 0) return null;

        var raw = valueSpan[..strClose].ToString().Trim()
            .Replace("&amp;", "&")
            .Replace("&lt;", "<")
            .Replace("&gt;", ">")
            .Replace("&quot;", "\"")
            .Replace("&apos;", "'");
        return raw.Length > 0 ? raw : null;
    }

    private static string? TryReadBinaryPlistKey(ReadOnlySpan<byte> data, string targetKey)
    {
        if (data.Length < 40) return null; // 8-byte header + 32-byte trailer minimum
        var trailer = data[^32..];
        var offsetIntSize = trailer[6];
        var objectRefSize = trailer[7];
        var numObjects = BinaryPrimitives.ReadUInt64BigEndian(trailer.Slice(8, 8));
        var topObject = BinaryPrimitives.ReadUInt64BigEndian(trailer.Slice(16, 8));
        var offsetTableOffset = BinaryPrimitives.ReadUInt64BigEndian(trailer.Slice(24, 8));

        if (offsetIntSize is not (1 or 2 or 4 or 8) || objectRefSize is not (1 or 2 or 4 or 8))
            return null;
        if (numObjects == 0 || topObject >= numObjects)
            return null;
        if (offsetTableOffset < 8 || offsetTableOffset > (ulong)data.Length - 32)
            return null;
        var offsetTableBytes = numObjects * offsetIntSize;
        if (offsetTableBytes > (ulong)(data.Length - 32) - offsetTableOffset)
            return null;

        static ulong ReadIntBE(ReadOnlySpan<byte> span, int pos, int size)
        {
            ulong val = 0;
            for (var i = 0; i < size; i++)
                val = (val << 8) | span[pos + i];
            return val;
        }

        static bool TryGetObjectOffset(ReadOnlySpan<byte> span, ulong offsetTableOffset, ulong numObjects, byte offsetIntSize, ulong objIdx, out int offset)
        {
            offset = 0;
            if (objIdx >= numObjects) return false;
            var pos = (int)offsetTableOffset + (int)objIdx * offsetIntSize;
            var rawOff = ReadIntBE(span, pos, offsetIntSize);
            if (rawOff < 8 || rawOff >= offsetTableOffset) return false;
            offset = (int)rawOff;
            return true;
        }

        static bool TryReadLength(ReadOnlySpan<byte> span, ref int p, int info, out int count)
        {
            count = 0;
            if (info < 0x0F)
            {
                count = info;
                return true;
            }
            if (p >= span.Length) return false;
            var extMarker = span[p++];
            if ((extMarker & 0xF0) != 0x10) return false;
            var intBytes = 1 << (extMarker & 0x03);
            if (p + intBytes > span.Length) return false;
            var rawLen = ReadIntBE(span, p, intBytes);
            p += intBytes;
            if (rawLen > int.MaxValue) return false;
            count = (int)rawLen;
            return true;
        }

        static string? TryReadPlistString(ReadOnlySpan<byte> span, ulong offsetTableOffset, ulong numObjects, byte offsetIntSize, ulong objIdx)
        {
            if (!TryGetObjectOffset(span, offsetTableOffset, numObjects, offsetIntSize, objIdx, out var off) || off >= span.Length)
                return null;
            var marker = span[off];
            var kind = (marker & 0xF0) >> 4;
            var info = marker & 0x0F;
            var p = off + 1;
            if (!TryReadLength(span, ref p, info, out var len)) return null;

            return kind switch
            {
                0x5 when p + len <= span.Length => Encoding.ASCII.GetString(span.Slice(p, len)),
                0x6 when p + len * 2 <= span.Length => Encoding.BigEndianUnicode.GetString(span.Slice(p, len * 2)),
                0x7 when p + len <= span.Length => Encoding.UTF8.GetString(span.Slice(p, len)),
                _ => null,
            };
        }

        if (!TryGetObjectOffset(data, offsetTableOffset, numObjects, offsetIntSize, topObject, out var rootOff) || rootOff >= data.Length)
            return null;
        var rootMarker = data[rootOff];
        if (((rootMarker & 0xF0) >> 4) != 0xD) // must be dict
            return null;
        var rp = rootOff + 1;
        if (!TryReadLength(data, ref rp, rootMarker & 0x0F, out var pairCount))
            return null;

        var totalRefsBytes = (long)pairCount * 2 * objectRefSize;
        if (totalRefsBytes < 0 || rp + totalRefsBytes > (long)offsetTableOffset)
            return null;

        for (var i = 0; i < pairCount; i++)
        {
            var keyRef = ReadIntBE(data, rp + i * objectRefSize, objectRefSize);
            if (string.Equals(TryReadPlistString(data, offsetTableOffset, numObjects, offsetIntSize, keyRef), targetKey, StringComparison.Ordinal))
            {
                var valRef = ReadIntBE(data, rp + (pairCount + i) * objectRefSize, objectRefSize);
                var val = TryReadPlistString(data, offsetTableOffset, numObjects, offsetIntSize, valRef)?.Trim();
                return string.IsNullOrEmpty(val) ? null : val;
            }
        }
        return null;
    }

    private static string NormalizeEntryPath(string fullName) =>
        fullName.Replace('\\', '/').TrimStart('/');

    private static bool HasMetadata(string dir) =>
        Directory.Exists(dir) && Directory.EnumerateFiles(dir, "global-metadata.dat", SearchOption.AllDirectories).Any();

    private static bool IsWantedEntry(string norm, string? appRootPrefix, string? binaryEntryNorm)
    {
        if (binaryEntryNorm is not null && norm.Equals(binaryEntryNorm, StringComparison.OrdinalIgnoreCase))
            return true;

        if (appRootPrefix is not null && norm.StartsWith(appRootPrefix, StringComparison.OrdinalIgnoreCase))
        {
            var rel = norm[appRootPrefix.Length..];
            if (rel.Equals("Frameworks/UnityFramework.framework/UnityFramework", StringComparison.OrdinalIgnoreCase))
                return true;
            if (rel.Equals("Info.plist", StringComparison.OrdinalIgnoreCase))
                return true;
            if (rel.StartsWith("Data/Managed/Metadata/global-metadata.dat", StringComparison.OrdinalIgnoreCase))
                return true;
            if (rel.StartsWith("Data/Managed/Resources/", StringComparison.OrdinalIgnoreCase)
                && rel.EndsWith("-resources.dat", StringComparison.OrdinalIgnoreCase))
                return true;
            if (rel.StartsWith("Data/", StringComparison.OrdinalIgnoreCase) && !rel["Data/".Length..].Contains('/', StringComparison.Ordinal))
            {
                var fileName = Path.GetFileName(rel);
                if (WantedExactNames.Contains(fileName, StringComparer.OrdinalIgnoreCase))
                    return true;
            }
            return false;
        }

        var name = Path.GetFileName(norm);
        return WantedExactNames.Contains(name, StringComparer.OrdinalIgnoreCase);
    }
}
