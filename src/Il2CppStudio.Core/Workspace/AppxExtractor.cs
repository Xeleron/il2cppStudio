using System.IO.Compression;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Maps unencrypted Xbox/Windows UWP packages (<c>.appx</c>, <c>.msix</c>, <c>.appxbundle</c>, <c>.msixbundle</c>)
/// into an in-memory <see cref="VirtualArchiveSession"/> and detects encrypted <c>.xvc</c>/<c>.msixvc</c> containers.
/// </summary>
public static class AppxExtractor
{
    private static readonly string[] WantedDataNames =
    [
        "data.unity3d",
        "globalgamemanagers",
        "mainData",
        "ScriptingAssemblies.json",
        "boot.config",
        "app.info",
        "AppxManifest.xml",
    ];

    public static bool IsAppxPath(string path)
    {
        var ext = Path.GetExtension(path);
        return ext.Equals(".appx", StringComparison.OrdinalIgnoreCase)
            || ext.Equals(".msix", StringComparison.OrdinalIgnoreCase)
            || ext.Equals(".appxbundle", StringComparison.OrdinalIgnoreCase)
            || ext.Equals(".msixbundle", StringComparison.OrdinalIgnoreCase);
    }

    public static bool IsEncryptedXboxPackagePath(string path)
    {
        var ext = Path.GetExtension(path);
        return ext.Equals(".xvc", StringComparison.OrdinalIgnoreCase)
            || ext.Equals(".msixvc", StringComparison.OrdinalIgnoreCase);
    }

    public static bool IsEncryptedXboxPackageFile(string path)
    {
        if (IsEncryptedXboxPackagePath(path))
            return true;
        try
        {
            using var fs = File.OpenRead(path);
            if (fs.Length < 0x208) return false;
            fs.Position = 0x200;
            Span<byte> magic = stackalloc byte[8];
            return fs.Read(magic) == 8 && magic.SequenceEqual("msft-xvd"u8);
        }
        catch
        {
            return false;
        }
    }

    public static VirtualArchiveSession? OpenZeroCopy(string packagePath, IDiagnosticSink sink)
    {
        if (!File.Exists(packagePath))
        {
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.GameFolderNotFound,
                $"'{packagePath}' does not exist.", new() { File = packagePath });
            return null;
        }

        if (IsBundlePath(packagePath))
            return OpenBundleZeroCopy(packagePath, sink);

        ZipZeroCopyReader? reader = null;
        try
        {
            reader = ZipZeroCopyReader.Open(packagePath);
            var session = MapAppxEntries(packagePath, reader, sink);
            session.AddOwner(reader);
            sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExtractionCompleted,
                $"APPX: mapped '{Path.GetFileName(packagePath)}' in-memory (zero-copy metadata={session.Metadata?.IsZeroCopy == true}, zero-copy binary={session.Binary?.IsZeroCopy == true}).",
                new() { File = packagePath });
            return session;
        }
        catch (Exception ex)
        {
            reader?.Dispose();
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.FileAccessFailed,
                $"Failed to open '{Path.GetFileName(packagePath)}': {ex.Message}", new() { File = packagePath }, ex);
            return null;
        }
    }

    private static bool IsBundlePath(string path)
    {
        var ext = Path.GetExtension(path);
        return ext.Equals(".appxbundle", StringComparison.OrdinalIgnoreCase)
            || ext.Equals(".msixbundle", StringComparison.OrdinalIgnoreCase);
    }

    private static VirtualArchiveSession MapAppxEntries(string displayPrefix, ZipZeroCopyReader reader, IDiagnosticSink sink)
    {
        VirtualFileBuffer? metadata = null;
        string? metadataVirtual = null;
        var metadataPriority = int.MaxValue;

        VirtualFileBuffer? binary = null;
        string? binaryVirtual = null;
        var binaryPriority = int.MaxValue;

        var dataFiles = new Dictionary<string, VirtualFileBuffer>(StringComparer.OrdinalIgnoreCase);

        try
        {
            foreach (var entry in reader.Entries)
            {
                var norm = entry.FullName.Replace('\\', '/').TrimStart('/');
                if (norm.Length == 0 || norm.EndsWith('/')) continue;

                var vPath = $"{displayPrefix}::{norm}";
                var fileName = Path.GetFileName(norm);

                if (fileName.Equals("global-metadata.dat", StringComparison.OrdinalIgnoreCase))
                {
                    var prio = norm.Equals("Data/il2cpp_data/Metadata/global-metadata.dat", StringComparison.OrdinalIgnoreCase) ? 0
                        : norm.EndsWith("/il2cpp_data/Metadata/global-metadata.dat", StringComparison.OrdinalIgnoreCase) ? 1 : 2;
                    if (prio < metadataPriority)
                    {
                        metadata?.Dispose();
                        metadata = reader.OpenBuffer(entry);
                        metadataVirtual = vPath;
                        metadataPriority = prio;
                    }
                    continue;
                }

                if (fileName.Equals("GameAssembly.dll", StringComparison.OrdinalIgnoreCase))
                {
                    var prio = norm.Equals("GameAssembly.dll", StringComparison.OrdinalIgnoreCase) ? 0 : 1;
                    if (prio < binaryPriority)
                    {
                        binary?.Dispose();
                        binary = reader.OpenBuffer(entry);
                        binaryVirtual = vPath;
                        binaryPriority = prio;
                    }
                    continue;
                }

                if (fileName.EndsWith("-resources.dat", StringComparison.OrdinalIgnoreCase)
                    || IsWantedDataEntry(norm, fileName))
                {
                    if (!dataFiles.ContainsKey(fileName))
                        dataFiles[fileName] = reader.OpenBuffer(entry);
                }
            }

            return new VirtualArchiveSession
            {
                PrimaryArchivePath = displayPrefix,
                Metadata = metadata,
                MetadataVirtualPath = metadataVirtual,
                Binary = binary,
                BinaryVirtualPath = binaryVirtual,
                DataFiles = dataFiles,
            };
        }
        catch
        {
            metadata?.Dispose();
            binary?.Dispose();
            foreach (var d in dataFiles.Values) d.Dispose();
            throw;
        }
    }

    private static VirtualArchiveSession? OpenBundleZeroCopy(string bundlePath, IDiagnosticSink sink)
    {
        ZipZeroCopyReader? bundleReader = null;
        try
        {
            bundleReader = ZipZeroCopyReader.Open(bundlePath);
            var candidates = bundleReader.Entries
                .Where(e =>
                {
                    var ext = Path.GetExtension(e.FullName);
                    return ext.Equals(".appx", StringComparison.OrdinalIgnoreCase)
                        || ext.Equals(".msix", StringComparison.OrdinalIgnoreCase);
                })
                .OrderBy(e => BundleEntryRank(e.FullName))
                .ThenByDescending(e => e.UncompressedSize)
                .ToList();

            foreach (var innerEntry in candidates)
            {
                var normInner = innerEntry.FullName.Replace('\\', '/').TrimStart('/');
                if (bundleReader.TryOpenNestedStored(innerEntry) is { } nestedReader)
                {
                    var session = MapAppxEntries($"{bundlePath}::{normInner}", nestedReader, sink);
                    if (session.Metadata is not null || session.Binary is not null)
                    {
                        session.AddOwner(nestedReader);
                        session.AddOwner(bundleReader);
                        sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExtractionCompleted,
                            $"APPXBUNDLE: mapped '{Path.GetFileName(bundlePath)}::{normInner}' zero-copy (metadata={session.Metadata?.IsZeroCopy == true}, binary={session.Binary?.IsZeroCopy == true}).",
                            new() { File = bundlePath });
                        return session;
                    }
                    session.Dispose();
                    nestedReader.Dispose();
                    continue;
                }

                // Inner package is Deflate-compressed: inspect its central directory from memory and extract only IL2CPP payloads.
                using var compressedBuf = bundleReader.OpenBuffer(innerEntry);
                using var ms = new MemoryStream(compressedBuf.ToByteArray(), writable: false);
                using var archive = new ZipArchive(ms, ZipArchiveMode.Read);
                if (MapAppxEntries($"{bundlePath}::{normInner}", bundlePath, archive) is { } memSession)
                {
                    bundleReader.Dispose();
                    sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.ExtractionCompleted,
                        $"APPXBUNDLE: loaded '{Path.GetFileName(bundlePath)}::{normInner}' from compressed bundle entry.",
                        new() { File = bundlePath });
                    return memSession;
                }
            }

            var empty = new VirtualArchiveSession { PrimaryArchivePath = bundlePath };
            empty.AddOwner(bundleReader);
            return empty;
        }
        catch (Exception ex)
        {
            bundleReader?.Dispose();
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.FileAccessFailed,
                $"Failed to open '{Path.GetFileName(bundlePath)}': {ex.Message}", new() { File = bundlePath }, ex);
            return null;
        }
    }

    private static VirtualArchiveSession? MapAppxEntries(string displayPrefix, string primaryPath, ZipArchive archive)
    {
        VirtualFileBuffer? metadata = null;
        string? metadataVirtual = null;
        var metadataPriority = int.MaxValue;

        VirtualFileBuffer? binary = null;
        string? binaryVirtual = null;
        var binaryPriority = int.MaxValue;

        var dataFiles = new Dictionary<string, VirtualFileBuffer>(StringComparer.OrdinalIgnoreCase);

        static byte[] ReadAll(ZipArchiveEntry entry)
        {
            using var s = entry.Open();
            if (entry.Length > IO.BoundedStream.MaxEntryBytes)
                throw new InvalidDataException("Archive entry exceeds the size safety limit.");
            using var ms = new MemoryStream(entry.Length > 0 && entry.Length <= int.MaxValue ? (int)entry.Length : 4096);
            IO.BoundedStream.CopyToCapped(s, ms);
            return ms.ToArray();
        }

        foreach (var entry in archive.Entries)
        {
            var norm = entry.FullName.Replace('\\', '/').TrimStart('/');
            if (norm.Length == 0 || norm.EndsWith('/')) continue;

            var vPath = $"{displayPrefix}::{norm}";
            var fileName = Path.GetFileName(norm);

            if (fileName.Equals("global-metadata.dat", StringComparison.OrdinalIgnoreCase))
            {
                var prio = norm.Equals("Data/il2cpp_data/Metadata/global-metadata.dat", StringComparison.OrdinalIgnoreCase) ? 0
                    : norm.EndsWith("/il2cpp_data/Metadata/global-metadata.dat", StringComparison.OrdinalIgnoreCase) ? 1 : 2;
                if (prio < metadataPriority)
                {
                    metadata?.Dispose();
                    metadata = VirtualFileBuffer.FromArray(vPath, ReadAll(entry));
                    metadataVirtual = vPath;
                    metadataPriority = prio;
                }
                continue;
            }

            if (fileName.Equals("GameAssembly.dll", StringComparison.OrdinalIgnoreCase))
            {
                var prio = norm.Equals("GameAssembly.dll", StringComparison.OrdinalIgnoreCase) ? 0 : 1;
                if (prio < binaryPriority)
                {
                    binary?.Dispose();
                    binary = VirtualFileBuffer.FromArray(vPath, ReadAll(entry));
                    binaryVirtual = vPath;
                    binaryPriority = prio;
                }
                continue;
            }

            if (fileName.EndsWith("-resources.dat", StringComparison.OrdinalIgnoreCase)
                || IsWantedDataEntry(norm, fileName))
            {
                if (!dataFiles.ContainsKey(fileName))
                    dataFiles[fileName] = VirtualFileBuffer.FromArray(vPath, ReadAll(entry));
            }
        }

        if (metadata is null && binary is null)
        {
            foreach (var d in dataFiles.Values) d.Dispose();
            return null;
        }

        return new VirtualArchiveSession
        {
            PrimaryArchivePath = primaryPath,
            Metadata = metadata,
            MetadataVirtualPath = metadataVirtual,
            Binary = binary,
            BinaryVirtualPath = binaryVirtual,
            DataFiles = dataFiles,
        };
    }

    private static bool IsWantedDataEntry(string norm, string fileName)
    {
        if (!WantedDataNames.Contains(fileName, StringComparer.OrdinalIgnoreCase))
            return false;
        // Root AppxManifest.xml or top-level Data/* header files.
        return !norm.Contains('/')
            || (norm.StartsWith("Data/", StringComparison.OrdinalIgnoreCase)
                && !norm["Data/".Length..].Contains('/', StringComparison.Ordinal));
    }

    private static int BundleEntryRank(string entryName)
    {
        var name = Path.GetFileNameWithoutExtension(entryName);
        if (name.Contains("scale-", StringComparison.OrdinalIgnoreCase)
            || name.Contains("language-", StringComparison.OrdinalIgnoreCase)
            || name.Contains("dxfeaturelevel-", StringComparison.OrdinalIgnoreCase))
            return 100;
        if (name.Contains("x64", StringComparison.OrdinalIgnoreCase)) return 0;
        if (name.Contains("arm64", StringComparison.OrdinalIgnoreCase)) return 1;
        if (name.Contains("x86", StringComparison.OrdinalIgnoreCase)) return 2;
        if (name.Contains("arm", StringComparison.OrdinalIgnoreCase)) return 3;
        return 10;
    }
}
