using System.Text.RegularExpressions;

namespace Il2CppStudio.Tests;

/// <summary>
/// Rule anchor check: every reconstruction rule in docs/reconstruction-rules.md must
/// carry a Tests section naming at least one test class that exists in the
/// test project, so a rule cannot silently lose its synthetic fixtures.
/// </summary>
public sealed partial class ReconstructionRuleAnchorTests
{
    [GeneratedRegex(@"`([A-Za-z0-9]+Tests)`")]
    private static partial Regex TestClassName();

    [Fact]
    public void EveryRule_NamesAnExistingTestClass()
    {
        var root = FindRepoRoot();
        var rules = File.ReadAllText(Path.Combine(root, "docs", "reconstruction-rules.md"));
        var testFiles = Directory.EnumerateFiles(
                Path.Combine(root, "tests", "Il2CppStudio.Tests"), "*.cs")
            .Select(Path.GetFileNameWithoutExtension)
            .ToHashSet(StringComparer.Ordinal);

        var sections = rules.Split("\n## Rule: ", StringSplitOptions.RemoveEmptyEntries);
        Assert.True(sections.Length > 1, "no reconstruction rules found");
        foreach (var section in sections.Skip(1))
        {
            var title = section.Split('\n')[0].Trim();
            var testsAt = section.IndexOf("**Tests.**", StringComparison.Ordinal);
            Assert.True(testsAt >= 0, $"rule '{title}' has no Tests section");
            var named = TestClassName().Matches(section[testsAt..])
                .Select(m => m.Groups[1].Value).ToList();
            Assert.True(named.Count > 0, $"rule '{title}' names no test class");
            Assert.True(named.Any(testFiles.Contains),
                $"rule '{title}' names only missing test classes: {string.Join(", ", named)}");
        }
    }

    private static string FindRepoRoot()
    {
        var dir = new DirectoryInfo(AppContext.BaseDirectory);
        while (dir is not null)
        {
            if (File.Exists(Path.Combine(dir.FullName, "docs", "reconstruction-rules.md")))
                return dir.FullName;
            dir = dir.Parent;
        }
        throw new InvalidOperationException("repo root with docs/reconstruction-rules.md not found");
    }
}
