using System.Security.Cryptography;
using System.Text;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Private, content-addressed on-disk caches for extracted containers and derived data.
///
/// Design: caches live under the per-user local application-data directory (never the shared
/// temp directory), created with owner-only permissions where the OS supports it. A cache
/// entry is keyed by SHA-256 over the <b>full contents</b> of its inputs plus a caller tag
/// (extractor/format version, key fingerprint) — not name/length/mtime, so a same-length,
/// same-mtime modification cannot hit a stale entry. An entry is only trusted when its
/// <c>.complete</c> marker contains exactly that key; a pre-planted or symlinked directory is
/// never trusted or written through — extraction falls back to a fresh unpredictable
/// directory instead. The marker is published atomically after extraction completes, so a
/// concurrent or crashed extraction is never observed as complete.
///
/// Residual risk: a process already running as the same user can plant a marker with the
/// correct key (the key is derivable from the input content). Same-user attackers are outside
/// this boundary; the private root keeps other local users out.
/// </summary>
public static class SecureCache
{
    public const int FormatVersion = 2;
    private const string MarkerName = ".complete";

    /// <summary>Per-user private cache root (env override for tests/CI: IL2CPPSTUDIO_CACHE_ROOT).</summary>
    public static string Root
    {
        get
        {
            var overrideRoot = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_CACHE_ROOT");
            if (!string.IsNullOrWhiteSpace(overrideRoot)) return overrideRoot;
            var local = Environment.GetFolderPath(Environment.SpecialFolder.LocalApplicationData);
            return !string.IsNullOrWhiteSpace(local)
                ? Path.Combine(local, "Il2CppStudio", "cache")
                : Path.Combine(Path.GetTempPath(), "Il2CppStudio-" + Environment.UserName, "cache");
        }
    }

    /// <summary>SHA-256 over the full contents of <paramref name="files"/> plus a caller tag.</summary>
    public static string ContentKey(IEnumerable<string> files, string tag)
    {
        using var hasher = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        hasher.AppendData(Encoding.UTF8.GetBytes($"v{FormatVersion}\0{tag}\0"));
        Span<byte> length = stackalloc byte[8];
        foreach (var file in files)
        {
            using var stream = new FileStream(file, FileMode.Open, FileAccess.Read, FileShare.Read);
            System.Buffers.Binary.BinaryPrimitives.WriteInt64LittleEndian(length, stream.Length);
            hasher.AppendData(length);
            var buffer = new byte[81920];
            int read;
            while ((read = stream.Read(buffer, 0, buffer.Length)) > 0)
                hasher.AppendData(buffer.AsSpan(0, read));
        }
        return Convert.ToHexString(hasher.GetHashAndReset()).ToLowerInvariant();
    }

    /// <summary>SHA-256 over in-memory inputs plus a caller tag (registration/decompile caches).</summary>
    public static string ContentKey(string tag, params ReadOnlyMemory<byte>[] inputs)
    {
        using var hasher = IncrementalHash.CreateHash(HashAlgorithmName.SHA256);
        hasher.AppendData(Encoding.UTF8.GetBytes($"v{FormatVersion}\0{tag}\0"));
        Span<byte> length = stackalloc byte[8];
        foreach (var input in inputs)
        {
            System.Buffers.Binary.BinaryPrimitives.WriteInt64LittleEndian(length, input.Length);
            hasher.AppendData(length);
            hasher.AppendData(input.Span);
        }
        return Convert.ToHexString(hasher.GetHashAndReset()).ToLowerInvariant();
    }

    /// <summary>
    /// Returns the cache directory for (<paramref name="kind"/>, <paramref name="key"/>) and
    /// whether it is a verified hit (marker matches the key and the directory is not a
    /// symlink). On a miss the directory is created owner-only; if something unverified or
    /// symlinked already occupies the expected path, an unpredictable sibling is used instead
    /// so planted content is neither trusted nor written through.
    /// </summary>
    public static (string Directory, bool VerifiedHit) Prepare(string kind, string key) =>
        Prepare(Root, kind, key);

    internal static (string Directory, bool VerifiedHit) Prepare(string root, string kind, string key)
    {
        var kindDir = Path.Combine(root, SafePath.SanitizeSegment(kind));
        CreatePrivateDirectory(root);
        CreatePrivateDirectory(kindDir);
        var expected = Path.Combine(kindDir, SafePath.SanitizeSegment(key));
        if (Directory.Exists(expected) && !IsSymlink(expected) && MarkerMatches(expected, key))
            return (expected, true);
        if (!Directory.Exists(expected) && !File.Exists(expected))
        {
            try
            {
                CreatePrivateDirectory(expected);
                // Re-check after creation: another process may have published meanwhile.
                return (expected, MarkerMatches(expected, key));
            }
            catch (IOException) { /* fall through to unpredictable directory */ }
        }
        // Occupied by unverified/symlinked content: never trust or write through it.
        var fresh = expected + "-" + Guid.NewGuid().ToString("N");
        CreatePrivateDirectory(fresh);
        return (fresh, false);
    }

    /// <summary>
    /// Atomically publishes the completion marker binding the entry to <paramref name="key"/>
    /// and returns the final directory. When extraction used an unpredictable fallback
    /// directory (expected path was occupied by unverified content), the unverified occupant
    /// inside the private cache root is removed and the fresh extraction claims the expected
    /// path, so later loads hit the verified entry instead of bypassing the cache forever.
    /// A symlinked occupant is never deleted or followed; the fallback directory is kept.
    /// </summary>
    public static string Publish(string directory, string key)
    {
        var marker = Path.Combine(directory, MarkerName);
        var tmp = Path.Combine(directory, MarkerName + "." + Guid.NewGuid().ToString("N") + ".tmp");
        using (var stream = new FileStream(tmp, FileMode.CreateNew, FileAccess.Write, FileShare.None))
        {
            var bytes = Encoding.UTF8.GetBytes($"v{FormatVersion}\n{key}\n");
            stream.Write(bytes);
            stream.Flush(flushToDisk: true);
        }
        RestrictFile(tmp);
        File.Move(tmp, marker, overwrite: true);

        var parent = Path.GetDirectoryName(Path.GetFullPath(directory));
        var expected = parent is null ? directory : Path.Combine(parent, SafePath.SanitizeSegment(key));
        if (string.Equals(Path.GetFullPath(directory), expected, StringComparison.Ordinal))
            return directory;
        try
        {
            if (Directory.Exists(expected) && !IsSymlink(expected)
                && SafePath.IsUnderRoot(parent!, expected))
            {
                Directory.Delete(expected, recursive: true);
                Directory.Move(directory, expected);
                return expected;
            }
            if (!Directory.Exists(expected) && !File.Exists(expected))
            {
                Directory.Move(directory, expected);
                return expected;
            }
        }
        catch
        {
            // Keep the verified fallback directory; correctness does not depend on claiming.
        }
        return directory;
    }

    /// <summary>True when the directory's marker binds it to exactly <paramref name="key"/>.</summary>
    public static bool MarkerMatches(string directory, string key)
    {
        try
        {
            var marker = Path.Combine(directory, MarkerName);
            if (!File.Exists(marker) || IsSymlink(marker)) return false;
            return File.ReadAllText(marker).Trim() == $"v{FormatVersion}\n{key}";
        }
        catch
        {
            return false;
        }
    }

    public static bool IsSymlink(string path)
    {
        try
        {
            FileSystemInfo info = Directory.Exists(path) ? new DirectoryInfo(path) : new FileInfo(path);
            return info.LinkTarget is not null;
        }
        catch
        {
            return true; // fail closed
        }
    }

    /// <summary>Creates a directory (and parents) with owner-only permissions on Unix.</summary>
    public static void CreatePrivateDirectory(string path)
    {
        Directory.CreateDirectory(path);
        if (!OperatingSystem.IsWindows())
        {
            try { File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute); }
            catch { /* best effort: filesystem may not support modes */ }
        }
    }

    /// <summary>Restricts a file to owner read/write on Unix.</summary>
    public static void RestrictFile(string path)
    {
        if (!OperatingSystem.IsWindows())
        {
            try { File.SetUnixFileMode(path, UnixFileMode.UserRead | UnixFileMode.UserWrite); }
            catch { /* best effort */ }
        }
    }
}
