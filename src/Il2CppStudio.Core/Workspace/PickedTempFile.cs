namespace Il2CppStudio.Core.Workspace;

/// <summary>
/// Lifecycle for stream-backed file picks (e.g. Android SAF) that must be materialized to a
/// local temp copy before use. Key material picked this way is copied into a private,
/// unpredictable directory and deleted as soon as the load that needed it finishes — never
/// persisted in settings and never left behind in shared temp.
/// </summary>
public static class PickedTempFile
{
    /// <summary>Creates a fresh private directory for one picked-file copy.</summary>
    public static string CreatePickedDirectory()
    {
        var dir = Path.Combine(SecureCache.Root, "picked", Guid.NewGuid().ToString("N"));
        SecureCache.CreatePrivateDirectory(Path.Combine(SecureCache.Root, "picked"));
        SecureCache.CreatePrivateDirectory(dir);
        return dir;
    }

    /// <summary>True when <paramref name="path"/> is a materialized picked copy (…/picked/&lt;guid&gt;/file).</summary>
    public static bool IsPickedCopy(string? path)
    {
        if (string.IsNullOrWhiteSpace(path)) return false;
        var dir = Path.GetDirectoryName(Path.GetFullPath(path));
        var parent = dir is null ? null : Path.GetDirectoryName(dir);
        return dir is not null && parent is not null
               && Guid.TryParseExact(Path.GetFileName(dir), "N", out _)
               && string.Equals(Path.GetFileName(parent), "picked", StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>
    /// Deletes a picked copy and its private directory. Refuses anything that is not a picked
    /// copy, so a user's real key file can never be deleted through this path.
    /// </summary>
    public static bool TryDeletePickedCopy(string? path)
    {
        if (!IsPickedCopy(path)) return false;
        try
        {
            var dir = Path.GetDirectoryName(Path.GetFullPath(path!))!;
            if (SecureCache.IsSymlink(dir)) return false;
            Directory.Delete(dir, recursive: true);
            return true;
        }
        catch
        {
            return false;
        }
    }
}
