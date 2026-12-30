using Il2CppStudio.Core;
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
            SdkCompilerGate.Unavailable(result.Compile.Note);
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
    public void BundleJsonExcludesNonDefaultSwitchProvenance()
    {
        // The switches describe the process, not the corpus: a switch toggled
        // between the two generations of the determinism double-run (for
        // example by a parallel test) must not drift the bundle bytes. The
        // provenance itself is not hidden: the report summary still names it.
        var report = SyntheticCorpus.BuildReport();
        var bisected = report with { NonDefaultSwitches = [EnvSwitches.NoCache] };
        Assert.Equal(CensusGate.BundleJson(report), CensusGate.BundleJson(bisected));
        Assert.DoesNotContain(EnvSwitches.NoCache, CensusGate.BundleJson(bisected));
        Assert.Contains(EnvSwitches.NoCache, bisected.SummaryText());
    }

    [Fact]
    public void CensusReportStampsBuildIdentityOutsideDeterminismBundle()
    {
        // A census number without its head cannot be attributed. The
        // report and summary carry the build identity; the determinism
        // bundle excludes it so the double-run hash stays corpus-only.
        var report = SyntheticCorpus.BuildReport();
        Assert.NotEqual("", report.BuildIdentity);
        Assert.Contains(report.BuildIdentity, report.SummaryText());
        Assert.DoesNotContain(report.BuildIdentity, CensusGate.BundleJson(report));
        var other = report with { BuildIdentity = "0.0.0+other" };
        Assert.Equal(CensusGate.BundleJson(report), CensusGate.BundleJson(other));
    }

    [Fact]
    public void CompileGateSeparatesSyntaxFromBindingErrors()
    {
        var syntax = CompileGate.Check(new Dictionary<string, string>
        {
            ["Widget.cs"] = "public sealed class Widget { public int ComputeValue(int value) { return value + ; } }",
        });
        if (!syntax.CompilerAvailable)
            SdkCompilerGate.Unavailable(syntax.Note);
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
