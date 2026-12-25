using System.Security.Cryptography;
using System.Text;

namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Turns untrusted (metadata-derived) names into single filesystem path segments that are safe on
/// every OS, and verifies containment under an output root. A hostile name such as
/// <c>../../evil.dll</c>, a rooted path, a Windows reserved device name, or a name containing
/// separators/control characters can never escape the directory it is written into.
/// </summary>
public static class SafePath
{
    private const int MaxSegmentLength = 150;

    private static readonly HashSet<string> ReservedNames = new(StringComparer.OrdinalIgnoreCase)
    {
        "CON", "PRN", "AUX", "NUL",
        "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9",
        "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9",
    };

    private static StringComparison PathComparison =>
        OperatingSystem.IsWindows() ? StringComparison.OrdinalIgnoreCase : StringComparison.Ordinal;

    /// <summary>
    /// Sanitizes <paramref name="name"/> to one path segment using a fixed cross-platform invalid
    /// set (not the host OS set, so an export made on Linux is still safe on Windows). Only the
    /// final segment is kept; separators, drive/UNC prefixes, control characters and
    /// <c>&lt;&gt;:"/\|?*</c> become <c>_</c>; reserved device names are prefixed; over-long
    /// names are truncated on a scalar boundary with a deterministic hash suffix so distinct
    /// long names keep distinct segments.
    /// </summary>
    public static string SanitizeSegment(string? name)
    {
        if (string.IsNullOrWhiteSpace(name)) return "_";
        // Keep only the last segment across both separator spellings, then sanitize what remains.
        var leaf = name.Replace('\\', '/');
        var slash = leaf.LastIndexOf('/');
        if (slash >= 0) leaf = leaf[(slash + 1)..];

        var sb = new StringBuilder(leaf.Length);
        foreach (var c in leaf)
            sb.Append(c < 0x20 || c == 0x7F || c is '<' or '>' or ':' or '"' or '/' or '\\' or '|' or '?' or '*' or '`'
                ? '_'
                : c);
        var s = sb.ToString().Trim('.', ' ');
        if (s.Length == 0) return "_";

        var stem = s;
        var dot = s.IndexOf('.');
        if (dot > 0) stem = s[..dot];
        if (ReservedNames.Contains(stem.TrimEnd('.', ' ')))
            s = "_" + s;

        if (s.Length > MaxSegmentLength)
        {
            var hash = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(s)))[..8].ToLowerInvariant();
            var keep = MaxSegmentLength - hash.Length - 1;
            // Do not split a surrogate pair at the truncation boundary.
            if (char.IsHighSurrogate(s[keep - 1])) keep--;
            s = s[..keep].TrimEnd('.', ' ') + "-" + hash;
        }
        return s.Length == 0 ? "_" : s;
    }

    /// <summary>
    /// Returns a deterministic unique segment for <paramref name="name"/> within
    /// <paramref name="used"/> (which the caller should create case-insensitively, matching the
    /// least capable filesystem the output may land on): the sanitized name, then
    /// <c>name_2.ext</c>, <c>name_3.ext</c>, … The chosen segment is added to the set.
    /// </summary>
    public static string UniqueSegment(string? name, HashSet<string> used)
    {
        var segment = SanitizeSegment(name);
        if (used.Add(segment)) return segment;
        var dot = segment.LastIndexOf('.');
        var stem = dot > 0 ? segment[..dot] : segment;
        var ext = dot > 0 ? segment[dot..] : "";
        for (var i = 2; ; i++)
        {
            var candidate = $"{stem}_{i}{ext}";
            if (used.Add(candidate)) return candidate;
        }
    }

    /// <summary>True when <paramref name="candidate"/> resolves to <paramref name="root"/> or below it.</summary>
    public static bool IsUnderRoot(string root, string candidate)
    {
        var fullRoot = Path.GetFullPath(root).TrimEnd(Path.DirectorySeparatorChar, Path.AltDirectorySeparatorChar);
        var fullCandidate = Path.GetFullPath(candidate);
        if (string.Equals(fullCandidate, fullRoot, PathComparison)) return true;
        return fullCandidate.StartsWith(fullRoot + Path.DirectorySeparatorChar, PathComparison)
               || fullCandidate.StartsWith(fullRoot + Path.AltDirectorySeparatorChar, PathComparison);
    }

    /// <summary>
    /// Combines <paramref name="root"/> with the sanitized form of an untrusted name and asserts
    /// the result stays under the root. Throws rather than ever returning an escaping path.
    /// </summary>
    public static string ContainedPath(string root, string? untrustedName)
    {
        var fullRoot = Path.GetFullPath(root);
        var path = Path.GetFullPath(Path.Combine(fullRoot, SanitizeSegment(untrustedName)));
        if (!IsUnderRoot(fullRoot, path))
            throw new InvalidOperationException("Refusing to write outside the output directory.");
        return path;
    }

    /// <summary>
    /// Resolves symlinks in the longest existing prefix of <paramref name="path"/> (the final
    /// components may not exist yet, e.g. an export directory) so containment checks cannot be
    /// bypassed through a symlinked directory inside an allowed root.
    /// </summary>
    public static string ResolveExistingPrefix(string path)
    {
        var full = Path.GetFullPath(path);
        var missing = new List<string>();
        var current = full;
        while (!File.Exists(current) && !Directory.Exists(current))
        {
            var parent = Path.GetDirectoryName(current);
            if (parent is null) break;
            missing.Add(Path.GetFileName(current));
            current = parent;
        }
        var resolved = ResolveLink(current);
        for (var i = missing.Count - 1; i >= 0; i--)
            resolved = Path.Combine(resolved, missing[i]);
        return Path.GetFullPath(resolved);
    }

    private static string ResolveLink(string path)
    {
        // Follow a chain of links; bounded so a link cycle cannot loop forever.
        for (var depth = 0; depth < 40; depth++)
        {
            FileSystemInfo? info = Directory.Exists(path) ? new DirectoryInfo(path)
                : File.Exists(path) ? new FileInfo(path) : null;
            if (info?.LinkTarget is not { } target) return path;
            path = Path.GetFullPath(Path.IsPathRooted(target)
                ? target
                : Path.Combine(Path.GetDirectoryName(path)!, target));
        }
        return path;
    }

    /// <summary>
    /// True when <paramref name="candidate"/>, with symlinks in its existing prefix resolved,
    /// lies under one of <paramref name="roots"/> (themselves symlink-resolved).
    /// </summary>
    public static bool IsUnderAnyRoot(IEnumerable<string> roots, string candidate)
    {
        var resolvedCandidate = ResolveExistingPrefix(candidate);
        foreach (var root in roots)
        {
            if (IsUnderRoot(ResolveExistingPrefix(root), resolvedCandidate))
                return true;
        }
        return false;
    }
}
