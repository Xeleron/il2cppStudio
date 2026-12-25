using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic-corpus gates: census ratchet pass/fail, compile syntax-vs-binding separation,
/// determinism double-run, and the checked-in baseline matching the corpus.
/// </summary>
public sealed class CensusGateTests
{
    [Fact]
    public void CorpusCoversEveryCategoryWithKnownResidue()
    {
        var report = SyntheticCorpus.BuildReport();
        Assert.Equal(8, report.Methods);
        Assert.Equal(1, report.EmptySilent);
        Assert.Equal(2, report.CategoryCounts["restored"]);
        Assert.Equal(1, report.CategoryCounts["partial"]);
        Assert.Equal(1, report.CategoryCounts["stub"]);
        Assert.Equal(1, report.CategoryCounts["marker-only"]);
        Assert.Equal(1, report.CategoryCounts["empty-silent"]);
        Assert.Equal(2, report.CategoryCounts["legit-empty"]);
        Assert.Equal(2, report.IntrinsicCounts["Asm"]);
        Assert.Equal(1, report.IntrinsicCounts["CallNative"]);
        Assert.Equal(report.Ledger.TotalNativeInstructions, report.Ledger.Accounted);
        Assert.Equal(0, report.Ledger.Unaccounted);
        // Probe elision is booked as boilerplate under its proof rule in the corpus ledger.
        var compute = report.Assemblies.Single().Methods
            .Single(m => m.Identity.Type == "Widget" && m.Identity.Method == "ComputeValue");
        Assert.Contains(compute.Ledger.Entries,
            e => e.ProofRuleId == LedgerProofRules.PInvokeCacheProbe && e.Instructions == 9);
    }

    [Fact]
    public void GatePassesAtBaseline()
    {
        var baseline = CensusBaseline.FromReport(SyntheticCorpus.BuildReport());
        var result = CensusGate.Run(baseline);
        Assert.True(result.Deterministic, result.SummaryText());
        if (!result.Compile.CompilerAvailable)
            Assert.Skip($"SDK compiler unavailable: {result.Compile.Note}");
        Assert.True(result.Passed, result.SummaryText());
        Assert.Equal(0, result.Compile.SyntaxErrors);
        Assert.Equal(0, result.Compile.BindingErrors);
        Assert.Equal(3, result.FallbackMethods);
    }

    [Fact]
    public void GateFailsWhenBaselineExceeded()
    {
        var baseline = CensusBaseline.FromReport(SyntheticCorpus.BuildReport());
        // Artificially tighten the ratchet: pretend empty-silent and Asm residue were zero.
        var tightened = baseline with
        {
            CategoryCounts = new Dictionary<string, int>(baseline.CategoryCounts) { ["empty-silent"] = 0 },
            IntrinsicCounts = new Dictionary<string, int>(baseline.IntrinsicCounts) { ["Asm"] = 0 },
        };
        var violations = CensusGate.Compare(SyntheticCorpus.BuildReport(), tightened);
        Assert.Contains(violations, v => v.Contains("category.empty-silent"));
        Assert.Contains(violations, v => v.Contains("intrinsic.Asm"));
    }

    [Fact]
    public void DeterminismDoubleRunIsByteIdentical()
    {
        var first = CensusGate.BundleJson(SyntheticCorpus.BuildReport());
        var second = CensusGate.BundleJson(SyntheticCorpus.BuildReport());
        Assert.Equal(first, second);
        Assert.Contains("\"EmptySilent\": 1", first);
    }

    [Fact]
    public void CompileGateSeparatesSyntaxFromBindingErrors()
    {
        var syntax = CompileGate.Check(new Dictionary<string, string>
        {
            ["Widget.cs"] = "public sealed class Widget { public int ComputeValue(int value) { return value + ; } }",
        });
        if (!syntax.CompilerAvailable)
            Assert.Skip($"SDK compiler unavailable: {syntax.Note}");
        Assert.True(syntax.SyntaxErrors > 0, string.Join("\n", syntax.Diagnostics));
        Assert.Equal(0, syntax.BindingErrors);

        var binding = CompileGate.Check(new Dictionary<string, string>
        {
            ["Widget.cs"] = "public sealed class Widget { public int ComputeValue(int value) => Missing.ComputeValue(value); }",
        });
        Assert.Equal(0, binding.SyntaxErrors);
        Assert.True(binding.BindingErrors > 0, string.Join("\n", binding.Diagnostics));
    }

    [Fact]
    public void CheckedInBaselineMatchesCorpus()
    {
        var path = FindBaseline();
        if (path is null)
            Assert.Skip("checked-in baseline not found from the test working directory");
        var baseline = CensusGate.ReadBaseline(path);
        Assert.Empty(CensusGate.Compare(SyntheticCorpus.BuildReport(), baseline));
        // The checked-in file is exactly what --update-baseline would write.
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), $"census-baseline-{Guid.NewGuid():N}"));
        try
        {
            var rewritten = Path.Combine(dir.FullName, "census-baseline.json");
            CensusGate.WriteBaseline(rewritten, CensusBaseline.FromReport(SyntheticCorpus.BuildReport()));
            Assert.Equal(File.ReadAllText(path), File.ReadAllText(rewritten));
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    private static string? FindBaseline()
    {
        foreach (var start in new[] { Directory.GetCurrentDirectory(), AppContext.BaseDirectory })
        {
            var dir = new DirectoryInfo(start);
            while (dir is not null)
            {
                var candidate = Path.Combine(dir.FullName, "tests", "corpus", "census-baseline.json");
                if (File.Exists(candidate)) return candidate;
                dir = dir.Parent;
            }
        }
        return null;
    }
}
