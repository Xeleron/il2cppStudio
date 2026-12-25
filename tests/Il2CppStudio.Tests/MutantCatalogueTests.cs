using System.Text.Json;

namespace Il2CppStudio.Tests;

/// <summary>
/// The hand-mutant catalogue (tests/mutants/mutant-catalogue.json, run by
/// scripts/run_mutants.py) must never rot: every entry's anchor occurs
/// exactly once in its target file, so a refactor that moves the code
/// fails here until the catalogue is updated.
/// </summary>
public sealed class MutantCatalogueTests
{
    private static string RepoRoot()
    {
        var dir = new DirectoryInfo(AppContext.BaseDirectory);
        while (dir is not null && !File.Exists(Path.Combine(dir.FullName, "tests", "mutants", "mutant-catalogue.json")))
            dir = dir.Parent;
        Assert.NotNull(dir);
        return dir!.FullName;
    }

    [Fact]
    public void CatalogueAnchorsOccurExactlyOnce()
    {
        var root = RepoRoot();
        using var doc = JsonDocument.Parse(
            File.ReadAllText(Path.Combine(root, "tests", "mutants", "mutant-catalogue.json")));
        var mutants = doc.RootElement.GetProperty("mutants");
        Assert.True(mutants.GetArrayLength() >= 20);
        var ids = new HashSet<string>(StringComparer.Ordinal);
        foreach (var mutant in mutants.EnumerateArray())
        {
            var id = mutant.GetProperty("id").GetString()!;
            Assert.True(ids.Add(id), $"duplicate mutant id {id}");
            var file = mutant.GetProperty("file").GetString()!;
            var find = mutant.GetProperty("find").GetString()!;
            var replace = mutant.GetProperty("replace").GetString()!;
            Assert.NotEqual(find, replace);
            var text = File.ReadAllText(Path.Combine(root, file));
            var occurrences = text.Split(find).Length - 1;
            Assert.True(occurrences == 1,
                $"mutant {id}: anchor occurs {occurrences} times in {file}, expected exactly 1");
        }
    }
}
