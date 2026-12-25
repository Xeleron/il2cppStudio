using System.IO.Compression;

namespace Il2CppStudio.Core.IO;

/// <summary>
/// Decompression/extraction size limits for untrusted containers: a crafted archive must fail
/// fast with a diagnostic instead of filling disk or RAM (zip/brotli/gzip bombs).
/// </summary>
public static class BoundedStream
{
    /// <summary>Generous per-entry cap: real IL2CPP binaries/metadata stay well below this.</summary>
    public const long MaxEntryBytes = 1L << 30; // 1 GiB

    /// <summary>Copies at most <paramref name="limit"/> bytes; throws <see cref="InvalidDataException"/> beyond it.</summary>
    public static long CopyToCapped(Stream source, Stream destination, long limit = MaxEntryBytes)
    {
        var buffer = new byte[81920];
        long total = 0;
        int read;
        while ((read = source.Read(buffer, 0, buffer.Length)) > 0)
        {
            total += read;
            if (total > limit)
                throw new InvalidDataException($"Decompressed data exceeds the {limit:N0}-byte safety limit.");
            destination.Write(buffer, 0, read);
        }
        return total;
    }

    /// <summary>Extracts one zip entry to disk under the size cap (declared and actual).</summary>
    public static void ExtractEntryCapped(ZipArchiveEntry entry, string target)
    {
        if (entry.Length > MaxEntryBytes)
            throw new InvalidDataException($"Archive entry '{entry.FullName}' exceeds the size safety limit.");
        using var source = entry.Open();
        using var destination = new FileStream(target, FileMode.Create, FileAccess.Write, FileShare.None);
        CopyToCapped(source, destination);
    }

    /// <summary>Reads a stream fully into memory, failing fast beyond <paramref name="limit"/>.</summary>
    public static byte[] ReadAllCapped(Stream source, long limit = MaxEntryBytes)
    {
        using var output = new MemoryStream();
        CopyToCapped(source, output, limit);
        return output.ToArray();
    }
}
