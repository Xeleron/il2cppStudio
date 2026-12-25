using System.Security.Cryptography;
using System.Text;

namespace Il2CppStudio.Core.Workspace;

/// <summary>Outcome of a controlled write (or dry-run).</summary>
public sealed record ControlledWriteResult(
    string Path,
    bool DryRun,
    bool Existed,
    bool Written,
    string? BeforeSha256,
    string AfterSha256,
    string? SnapshotPath,
    int Bytes);

/// <summary>
/// Controlled writes: the only path by which an MCP caller may put
/// content into an export tree. Guarantees, all enforced before any byte lands:
/// containment under an explicit root (symlinks in the existing prefix resolved),
/// a text-extension allowlist, a size cap, refuse-overwrite by default, a snapshot of
/// the previous content whenever an overwrite is explicitly allowed, dry-run that
/// writes nothing, and an atomic replace (temp file in the same directory + move).
/// </summary>
public static class ControlledWrite
{
    /// <summary>Hard cap on one controlled write, in UTF-8 bytes.</summary>
    public const int MaxBytes = 1_048_576;

    private static readonly HashSet<string> AllowedExtensions = new(StringComparer.OrdinalIgnoreCase)
    {
        ".cs", ".md", ".json", ".txt", ".py", ".h", ".il",
    };

    public static ControlledWriteResult Apply(
        string root,
        string relativePath,
        string content,
        bool dryRun = false,
        bool allowOverwrite = false)
    {
        ArgumentException.ThrowIfNullOrWhiteSpace(root);
        ArgumentException.ThrowIfNullOrWhiteSpace(relativePath);
        ArgumentNullException.ThrowIfNull(content);

        var bytes = Encoding.UTF8.GetBytes(content);
        if (bytes.Length > MaxBytes)
            throw new InvalidOperationException(
                $"Refusing controlled write of {bytes.Length} bytes (cap {MaxBytes}).");
        if (content.Contains('\0'))
            throw new InvalidOperationException("Refusing controlled write containing NUL bytes.");

        var resolvedRoot = SafePath.ResolveExistingPrefix(root);
        var target = SafePath.ResolveExistingPrefix(Path.Combine(resolvedRoot, relativePath));
        if (!SafePath.IsUnderRoot(resolvedRoot, target) || string.Equals(resolvedRoot, target, StringComparison.Ordinal))
            throw new InvalidOperationException(
                $"Refusing controlled write outside the root: '{relativePath}'.");
        var extension = Path.GetExtension(target);
        if (!AllowedExtensions.Contains(extension))
            throw new InvalidOperationException(
                $"Refusing controlled write with extension '{extension}' " +
                $"(allowed: {string.Join(", ", AllowedExtensions.OrderBy(e => e, StringComparer.Ordinal))}).");

        var existed = File.Exists(target);
        string? beforeHash = null;
        if (existed)
        {
            beforeHash = Sha256Hex(File.ReadAllBytes(target));
            if (!allowOverwrite && !dryRun)
                throw new InvalidOperationException(
                    $"Refusing to overwrite '{relativePath}' without allow_overwrite " +
                    $"(existing sha256 {beforeHash}). Dry-run first, or allow overwrite to snapshot and replace.");
        }

        var afterHash = Sha256Hex(bytes);
        if (dryRun)
            return new ControlledWriteResult(target, DryRun: true, existed, Written: false,
                beforeHash, afterHash, SnapshotPath: null, bytes.Length);

        string? snapshotPath = null;
        if (existed)
        {
            var snapshotDir = Path.Combine(resolvedRoot, ".snapshots");
            Directory.CreateDirectory(snapshotDir);
            snapshotPath = Path.Combine(snapshotDir,
                $"{beforeHash![..16]}-{SafePath.SanitizeSegment(Path.GetFileName(target))}");
            if (!File.Exists(snapshotPath))
                File.Copy(target, snapshotPath);
        }

        Directory.CreateDirectory(Path.GetDirectoryName(target)!);
        var temp = target + $".tmp-{Guid.NewGuid():N}";
        try
        {
            File.WriteAllBytes(temp, bytes);
            File.Move(temp, target, overwrite: true);
        }
        finally
        {
            if (File.Exists(temp)) File.Delete(temp);
        }
        return new ControlledWriteResult(target, DryRun: false, existed, Written: true,
            beforeHash, afterHash, snapshotPath, bytes.Length);
    }

    public static string Sha256Hex(byte[] bytes) =>
        Convert.ToHexString(SHA256.HashData(bytes)).ToLowerInvariant();
}
