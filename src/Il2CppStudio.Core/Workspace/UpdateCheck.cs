using System.Security.Cryptography;

namespace Il2CppStudio.Core.Workspace;

/// <summary>Result of comparing the running version with the latest published release.</summary>
public sealed record UpdateCheckResult(
    bool UpdateAvailable,
    string CurrentVersion,
    string? LatestVersion,
    string? ReleaseUrl,
    string Note);

/// <summary>
/// Pure update-check logic: version comparison and checksum verification. This type performs
/// no network access and never downloads or installs anything. The design contract
/// (docs/release-and-updates.md) is: an explicit, user-triggered check against the project's
/// release feed; the result is shown with the release URL; artifacts are unsigned unless
/// signing is configured outside the repo, so a SHA-256 checksum match proves integrity
/// against the published sums file, never publisher identity, and the UI must say so.
/// Auto-install is deliberately not implemented while artifacts are unsigned.
/// </summary>
public static class UpdateCheck
{
    /// <summary>Parses a version tag like <c>v1.2.3</c> / <c>1.2.3-beta.1</c>; null when unparseable.</summary>
    public static (int Major, int Minor, int Patch, string Prerelease)? ParseVersion(string? text)
    {
        if (string.IsNullOrWhiteSpace(text)) return null;
        var t = text.Trim();
        if (t.StartsWith('v') || t.StartsWith('V')) t = t[1..];
        var dash = t.IndexOf('-');
        var core = dash >= 0 ? t[..dash] : t;
        var pre = dash >= 0 ? t[(dash + 1)..] : "";
        var parts = core.Split('.');
        if (parts.Length is < 1 or > 3) return null;
        var nums = new int[3];
        for (var i = 0; i < parts.Length; i++)
            if (!int.TryParse(parts[i], out nums[i]) || nums[i] < 0) return null;
        return (nums[0], nums[1], nums[2], pre);
    }

    /// <summary>Negative/zero/positive like <see cref="IComparable.CompareTo"/>; a release outranks its prereleases.</summary>
    public static int CompareVersions(string a, string b)
    {
        var pa = ParseVersion(a);
        var pb = ParseVersion(b);
        if (pa is null || pb is null) return string.Compare(a, b, StringComparison.Ordinal);
        var (aMaj, aMin, aPat, aPre) = pa.Value;
        var (bMaj, bMin, bPat, bPre) = pb.Value;
        if (aMaj != bMaj) return aMaj.CompareTo(bMaj);
        if (aMin != bMin) return aMin.CompareTo(bMin);
        if (aPat != bPat) return aPat.CompareTo(bPat);
        if (aPre.Length == 0 && bPre.Length == 0) return 0;
        if (aPre.Length == 0) return 1;
        if (bPre.Length == 0) return -1;
        return string.Compare(aPre, bPre, StringComparison.Ordinal);
    }

    public static UpdateCheckResult Evaluate(string currentVersion, string? latestTag, string? releaseUrl)
    {
        if (ParseVersion(latestTag) is null)
            return new UpdateCheckResult(false, currentVersion, null, releaseUrl,
                "Latest release version could not be determined; no update is offered.");
        var available = CompareVersions(latestTag!, currentVersion) > 0;
        return new UpdateCheckResult(available, currentVersion, latestTag, releaseUrl,
            available
                ? "A newer release is available. Artifacts are unsigned unless signing is configured " +
                  "outside the repo; verify the download against the published SHA256SUMS file. " +
                  "A checksum match proves integrity, not publisher identity. Nothing is downloaded automatically."
                : "This build is up to date with the latest published release.");
    }

    /// <summary>
    /// Verifies a downloaded artifact against a <c>SHA256SUMS</c> file body
    /// (<c>&lt;hex&gt;  &lt;filename&gt;</c> lines). Returns false when the file is not listed.
    /// </summary>
    public static bool VerifyChecksum(string sumsFileText, string fileName, ReadOnlySpan<byte> content)
    {
        var expected = ExpectedChecksum(sumsFileText, fileName);
        if (expected is null) return false;
        var actual = Convert.ToHexString(SHA256.HashData(content));
        return string.Equals(actual, expected, StringComparison.OrdinalIgnoreCase);
    }

    public static string? ExpectedChecksum(string sumsFileText, string fileName)
    {
        foreach (var rawLine in sumsFileText.Split('\n'))
        {
            var line = rawLine.Trim();
            if (line.Length == 0) continue;
            var split = line.IndexOfAny([' ', '\t']);
            if (split <= 0) continue;
            var hash = line[..split];
            var name = line[(split + 1)..].Trim().TrimStart('*');
            if (string.Equals(name, fileName, StringComparison.Ordinal)
                && hash.Length == 64 && hash.All(Uri.IsHexDigit))
                return hash;
        }
        return null;
    }
}
