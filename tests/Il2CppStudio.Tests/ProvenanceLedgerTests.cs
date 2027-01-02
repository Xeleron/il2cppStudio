using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Provenance ledger accounting on synthetic generic methods: every native instruction is
/// classified exactly once, boilerplate deletions name their proof rule, unresolved entries
/// carry bounded traceable evidence, and any shortfall is explicit unaccounted residue.
/// </summary>
public sealed class ProvenanceLedgerTests
{
    private static readonly MethodIdentity WidgetCompute = new(
        "Synthetic", "Widget", "ComputeValue", "ComputeValue(int)", "0x06000001", "0x1000", "0x1080");

    [Fact]
    public void LedgerSumsToTotalWithEveryDisposition()
    {
        var ledger = LedgerBuilder.Build(WidgetCompute, 40,
        [
            new LedgerEntry(LedgerDisposition.Reconstructed, 25),
            new LedgerEntry(LedgerDisposition.BoilerplateElided, 9,
                ProofRuleId: LedgerProofRules.PInvokeCacheProbe,
                Evidence: new LedgerEvidence(Target: "NativeLib!ComputeValue", SiteRva: "0x1010")),
            new LedgerEntry(LedgerDisposition.InlinedCallee, 1,
                Evidence: new LedgerEvidence(Target: "NativeLib!ComputeValue", SiteRva: "0x1050")),
            new LedgerEntry(LedgerDisposition.Unresolved, 1, LedgerReasonCodes.UnresolvedCall,
                Evidence: new LedgerEvidence(
                    Target: "Call to sub_2000 (no metadata method)",
                    TargetRva: "0x2000", SiteRva: "0x1060",
                    MissingProof: "call target identity was not proven",
                    Callers: ["Widget::ComputeValue"], Callees: ["NativeLib!ComputeValue"])),
            new LedgerEntry(LedgerDisposition.Unresolved, 2, LedgerReasonCodes.UnsupportedInstruction,
                Evidence: new LedgerEvidence(Target: "vpermb zmm0, zmm1, zmm2", SiteRva: "0x1070",
                    MissingProof: "no translation rule covers this instruction shape")),
        ]);

        Assert.True(ledger.IsBalanced);
        Assert.Equal(40, ledger.Accounted);
        Assert.Equal(2, ledger.Unaccounted);
        Assert.Equal(25, ledger.CountOf(LedgerDisposition.Reconstructed));
        Assert.Equal(9, ledger.CountOf(LedgerDisposition.BoilerplateElided));
        var probe = Assert.Single(ledger.Entries, e => e.ProofRuleId == LedgerProofRules.PInvokeCacheProbe);
        Assert.Equal("NativeLib!ComputeValue", probe.Evidence!.Target);
        var unresolved = Assert.Single(ledger.Entries, e => e.ReasonCode == LedgerReasonCodes.UnresolvedCall);
        Assert.Equal("0x2000", unresolved.Evidence!.TargetRva);
        Assert.Equal(["Widget::ComputeValue"], unresolved.Evidence.Callers);
        Assert.False(string.IsNullOrWhiteSpace(unresolved.Evidence.MissingProof));
        var unaccounted = Assert.Single(ledger.Entries, e => e.Disposition == LedgerDisposition.Unaccounted);
        Assert.Equal(LedgerReasonCodes.UnaccountedInstructions, unaccounted.ReasonCode);
    }

    [Fact]
    public void OverAccountingThrowsInsteadOfDoubleCounting()
    {
        Assert.Throws<ArgumentException>(() => LedgerBuilder.Build(WidgetCompute, 10,
            [new LedgerEntry(LedgerDisposition.Reconstructed, 11)]));
    }

    [Fact]
    public void BoilerplateWithoutProofRuleThrows()
    {
        Assert.Throws<ArgumentException>(() => LedgerBuilder.Build(WidgetCompute, 10,
            [new LedgerEntry(LedgerDisposition.BoilerplateElided, 3)]));
    }

    [Fact]
    public void UnresolvedWithoutReasonCodeThrows()
    {
        Assert.Throws<ArgumentException>(() => LedgerBuilder.Build(WidgetCompute, 10,
            [new LedgerEntry(LedgerDisposition.Unresolved, 3)]));
    }

    [Fact]
    public void EvidenceIsBounded()
    {
        var ledger = LedgerBuilder.Build(WidgetCompute, 1,
        [
            new LedgerEntry(LedgerDisposition.Unresolved, 1, LedgerReasonCodes.UnresolvedCall,
                Evidence: new LedgerEvidence(
                    Target: new string('x', 1000),
                    Callers: Enumerable.Range(0, 50).Select(i => $"Widget::Caller{i}").ToList(),
                    Callees: Enumerable.Range(0, 50).Select(i => $"Widget::Callee{i}").ToList())),
        ]);
        var evidence = Assert.Single(ledger.Entries).Evidence!;
        Assert.Equal(LedgerBuilder.MaxEvidenceTextLength, evidence.Target!.Length);
        Assert.Equal(LedgerBuilder.MaxEvidenceNeighbours, evidence.Callers!.Count);
        Assert.Equal(LedgerBuilder.MaxEvidenceNeighbours, evidence.Callees!.Count);
    }

    [Fact]
    public void FromCountsBalancesAndNamesResidue()
    {
        var ledger = LedgerBuilder.FromCounts(WidgetCompute, 100, unsupported: 3, unresolvedCalls: 2, elidedInstructions: 10);
        Assert.True(ledger.IsBalanced);
        Assert.Equal(85, ledger.CountOf(LedgerDisposition.Reconstructed));
        Assert.Equal(10, ledger.CountOf(LedgerDisposition.BoilerplateElided));
        Assert.Equal(5, ledger.CountOf(LedgerDisposition.Unresolved));
        Assert.Equal(0, ledger.Unaccounted);
    }

    [Fact]
    public void FromCountsWithOverlappingCountersNeverExceedsTotal()
    {
        // Guard-style counters can overlap the instruction total; the ledger must still balance
        // and must not claim more reconstructed instructions than exist.
        var ledger = LedgerBuilder.FromCounts(WidgetCompute, 10, unsupported: 4, unresolvedCalls: 4, elidedInstructions: 9);
        Assert.True(ledger.IsBalanced);
        Assert.Equal(10, ledger.Accounted);
        Assert.Equal(0, ledger.CountOf(LedgerDisposition.Reconstructed));
    }

    [Fact]
    public void UnliftedBooksEveryInstructionAsUnresolvedWithReason()
    {
        var ledger = LedgerBuilder.Unlifted(WidgetCompute, 17, LedgerReasonCodes.LiftFailed, "lifting threw");
        Assert.True(ledger.IsBalanced);
        Assert.Equal(17, ledger.CountOf(LedgerDisposition.Unresolved));
        Assert.Equal(LedgerReasonCodes.LiftFailed, Assert.Single(ledger.Entries).ReasonCode);
    }

    [Fact]
    public void TotalsAggregatePerDisposition()
    {
        var a = LedgerBuilder.FromCounts(WidgetCompute, 10, unsupported: 1, unresolvedCalls: 1, elidedInstructions: 2);
        var b = LedgerBuilder.Build(WidgetCompute, 5, [new LedgerEntry(LedgerDisposition.Reconstructed, 4)]);
        var totals = LedgerTotals.Sum([a, b]);
        Assert.Equal(2, totals.Methods);
        Assert.Equal(15, totals.TotalNativeInstructions);
        Assert.Equal(15, totals.Accounted);
        Assert.Equal(10, totals.Reconstructed);
        Assert.Equal(1, totals.Unaccounted);
    }

    [Fact]
    public void UnreadBytesAreRecordedAndSummed()
    {
        var build = LedgerBuilder.Build(WidgetCompute, 4,
            [new LedgerEntry(LedgerDisposition.Reconstructed, 4)], unreadBytes: 12);
        var counts = LedgerBuilder.FromCounts(WidgetCompute, 4, 0, 0, 0, unreadBytes: 5);
        var unlifted = LedgerBuilder.Unlifted(WidgetCompute, 2, LedgerReasonCodes.LiftFailed, "boom", unreadBytes: 7);
        Assert.Equal(12, build.UnreadBytes);
        Assert.Equal(5, counts.UnreadBytes);
        Assert.Equal(7, unlifted.UnreadBytes);
        Assert.Equal(24, LedgerTotals.Sum([build, counts, unlifted]).UnreadBytes);
        Assert.True(build.IsBalanced);
    }
}
