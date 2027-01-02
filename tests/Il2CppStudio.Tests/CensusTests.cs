using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Census taxonomy on synthetic generic methods: each category, the empty-silent headline,
/// intrinsic counts by kind, per-method reason codes, and deterministic aggregation.
/// </summary>
public sealed class CensusTests
{
    private static MethodIdentity Id(string method) =>
        new("Synthetic", "Widget", method, $"int {method}(int)", "0x06000001", "0x1000");

    private static CensusMethodInput Input(
        string method = "ComputeValue",
        int native = 40,
        int unresolved = 0,
        int unsupported = 0,
        int elided = 0,
        bool attempted = true,
        bool succeeded = true,
        string? error = null,
        bool hasBody = true,
        bool placeholder = false,
        bool trivial = false,
        int cil = 20,
        int nonMarker = 12,
        IReadOnlyDictionary<string, int>? intrinsics = null,
        bool declarationOnly = false,
        bool substituted = false,
        int unreadBytes = 0) =>
        new(Id(method),
            LedgerBuilder.FromCounts(null, native, unsupported, unresolved, elided, unreadBytes: unreadBytes),
            attempted, succeeded, error, hasBody, placeholder, trivial, cil, nonMarker,
            intrinsics ?? new Dictionary<string, int>(), declarationOnly, substituted);

    [Fact]
    public void RestoredWhenBodyIsRealAndResidueFree()
    {
        var method = CensusClassifier.Classify(Input(elided: 9));
        Assert.Equal(CensusCategory.Restored, method.Category);
        Assert.Empty(method.ReasonCodes);
    }

    [Fact]
    public void PartialAndNamedWhenDisassemblyWasTruncated()
    {
        var method = CensusClassifier.Classify(Input(native: 10, unreadBytes: 64));
        Assert.Equal(CensusCategory.Partial, method.Category);
        Assert.Contains(CensusReasonCodes.DisassemblyTruncated, method.ReasonCodes);
        Assert.Equal(64, method.Ledger.UnreadBytes);
    }

    [Fact]
    public void PartialWhenResidueRemainsInRealBody()
    {
        var method = CensusClassifier.Classify(Input(unresolved: 1,
            intrinsics: new Dictionary<string, int> { ["CallNative"] = 1, ["Reinterpret"] = 2 }));
        Assert.Equal(CensusCategory.Partial, method.Category);
        Assert.Equal(3, method.IntrinsicTotal);
        Assert.Contains(CensusReasonCodes.IntrinsicResidue, method.ReasonCodes);
        Assert.Contains(CensusReasonCodes.UnresolvedCall, method.ReasonCodes);
    }

    [Fact]
    public void MarkerOnlyWhenOnlyIntrinsicMarkersRemain()
    {
        var method = CensusClassifier.Classify(Input(nonMarker: 0, cil: 3,
            intrinsics: new Dictionary<string, int> { ["Asm"] = 1 }));
        Assert.Equal(CensusCategory.MarkerOnly, method.Category);
        Assert.Contains(CensusReasonCodes.MarkerOnlyBody, method.ReasonCodes);
    }

    [Fact]
    public void StubWhenPlaceholderWithRecordedReason()
    {
        var failed = CensusClassifier.Classify(Input(succeeded: false, error: "boom",
            placeholder: true, trivial: true, cil: 2, nonMarker: 0));
        Assert.Equal(CensusCategory.Stub, failed.Category);
        Assert.Contains(CensusReasonCodes.LiftFailed, failed.ReasonCodes);

        var notLifted = CensusClassifier.Classify(Input(attempted: false, succeeded: false,
            placeholder: true, trivial: true, cil: 2, nonMarker: 0));
        Assert.Equal(CensusCategory.Stub, notLifted.Category);
        Assert.Contains(CensusReasonCodes.NotLifted, notLifted.ReasonCodes);

        var noNative = CensusClassifier.Classify(Input(succeeded: false, error: "no native code",
            placeholder: true, trivial: true, cil: 2, nonMarker: 0));
        Assert.Equal(CensusCategory.Stub, noNative.Category);
        Assert.Contains(CensusReasonCodes.NoNativeCode, noNative.ReasonCodes);
    }

    [Fact]
    public void EmptySilentWhenTrivialBodyForRealNativeCode()
    {
        // The headline case: lifting "succeeded", the body is a bare return, the native body
        // was substantial, and no reason was recorded anywhere.
        var method = CensusClassifier.Classify(Input(native: 40, trivial: true, cil: 1, nonMarker: 0));
        Assert.Equal(CensusCategory.EmptySilent, method.Category);
        // Ledger balances but 40 reconstructed behind a bare return cannot be
        // represented by it: the over-bound sub-reason, not incomplete accounting.
        Assert.Contains(CensusReasonCodes.EmptyBodyReconstructedOverBound, method.ReasonCodes);
    }

    [Fact]
    public void LegitEmptyWhenTrivialBodyFullyAccountedByElidedBoilerplate()
    {
        // Empty/default-returning body whose native form is metadata/class-init
        // plumbing: 38 of 40 native instructions proven boilerplate, the rest
        // reconstructed into the trivial body. Not silent loss.
        var accounted = CensusClassifier.Classify(Input(native: 40, elided: 38,
            trivial: true, cil: 2, nonMarker: 0));
        Assert.Equal(CensusCategory.LegitEmpty, accounted.Category);
        Assert.Contains(CensusReasonCodes.TrivialNativeBody, accounted.ReasonCodes);

        // Bare return: 9 elided plumbing + 3 reconstructed (prologue/epilogue/
        // return) behind one CIL instruction is accounted, not silent.
        var bareReturn = CensusClassifier.Classify(Input(native: 12, elided: 9,
            trivial: true, cil: 1, nonMarker: 0));
        Assert.Equal(CensusCategory.LegitEmpty, bareReturn.Category);

        // Same trivial body but the ledger claims 40 reconstructed behind a
        // bare return: contradictory, stays empty-silent.
        var silent = CensusClassifier.Classify(Input(native: 40, elided: 0,
            trivial: true, cil: 1, nonMarker: 0));
        Assert.Equal(CensusCategory.EmptySilent, silent.Category);

        // Unresolved residue behind a trivial body stays empty-silent, with the
        // incomplete-accounting reason rather than the over-bound one.
        var unresolved = CensusClassifier.Classify(Input(native: 40, elided: 37,
            unresolved: 1, trivial: true, cil: 2, nonMarker: 0));
        Assert.Equal(CensusCategory.EmptySilent, unresolved.Category);
        Assert.Contains(CensusReasonCodes.EmptyBodyWithoutReason, unresolved.ReasonCodes);
        Assert.DoesNotContain(CensusReasonCodes.EmptyBodyReconstructedOverBound, unresolved.ReasonCodes);
    }

    [Fact]
    public void LegitEmptyForDeclarationsSubstitutedAndTrivialNative()
    {
        var declaration = CensusClassifier.Classify(Input(declarationOnly: true, hasBody: false,
            trivial: true, cil: 0, nonMarker: 0));
        Assert.Equal(CensusCategory.LegitEmpty, declaration.Category);
        Assert.Contains(CensusReasonCodes.DeclarationOnly, declaration.ReasonCodes);

        var substituted = CensusClassifier.Classify(Input(substituted: true, attempted: false,
            succeeded: false, hasBody: false, trivial: true, cil: 0, nonMarker: 0));
        Assert.Equal(CensusCategory.LegitEmpty, substituted.Category);
        Assert.Contains(CensusReasonCodes.SubstitutedAssembly, substituted.ReasonCodes);

        var trivialNative = CensusClassifier.Classify(Input(native: 1, trivial: true, cil: 1, nonMarker: 0));
        Assert.Equal(CensusCategory.LegitEmpty, trivialNative.Category);
        Assert.Contains(CensusReasonCodes.TrivialNativeBody, trivialNative.ReasonCodes);
    }

    [Fact]
    public void ReportAggregatesHeadlineCategoriesIntrinsicsAndLedger()
    {
        var methods = new[]
        {
            ("Synthetic", CensusClassifier.Classify(Input("ComputeValue", elided: 9))),
            ("Synthetic", CensusClassifier.Classify(Input("ComputePartial", unresolved: 1,
                intrinsics: new Dictionary<string, int> { ["CallNative"] = 1 }))),
            ("Synthetic", CensusClassifier.Classify(Input("ComputeSilent", trivial: true, cil: 1, nonMarker: 0))),
            ("Synthetic", CensusClassifier.Classify(Input("ComputeMarker", nonMarker: 0, cil: 3,
                intrinsics: new Dictionary<string, int> { ["Asm"] = 2 }))),
        };
        var report = CensusClassifier.BuildReport(methods);

        Assert.Equal(1, report.EmptySilent);
        Assert.Equal(4, report.Methods);
        Assert.Equal(1, report.CategoryCounts["restored"]);
        Assert.Equal(1, report.CategoryCounts["partial"]);
        Assert.Equal(1, report.CategoryCounts["empty-silent"]);
        Assert.Equal(1, report.CategoryCounts["marker-only"]);
        Assert.Equal(0, report.CategoryCounts["stub"]);
        Assert.Equal(1, report.IntrinsicCounts["CallNative"]);
        Assert.Equal(2, report.IntrinsicCounts["Asm"]);
        Assert.Equal(report.Ledger.TotalNativeInstructions, report.Ledger.Accounted);
        Assert.Equal(1, report.ReasonCounts[CensusReasonCodes.EmptyBodyReconstructedOverBound]);

        var summary = report.SummaryText();
        Assert.Contains("empty-silent (headline): 1", summary);
        Assert.Contains("intrinsic residue: 3", summary);
        Assert.Contains("unresolved", summary);
    }

    [Fact]
    public void NearFlipHistogramCountsExactlyOneIntrinsicPartials()
    {
        var report = CensusClassifier.BuildReport(
        [
            ("Synthetic", CensusClassifier.Classify(Input("OneIntrinsic",
                intrinsics: new Dictionary<string, int> { ["Asm"] = 1 }))),
            ("Synthetic", CensusClassifier.Classify(Input("TwoIntrinsics",
                intrinsics: new Dictionary<string, int> { ["Asm"] = 2 }))),
            ("Synthetic", CensusClassifier.Classify(Input("UnresolvedOnly", unresolved: 1))),
            ("Synthetic", CensusClassifier.Classify(Input("Restored", elided: 9))),
        ]);
        Assert.Equal(1, report.PartialExactlyOneIntrinsic);
        Assert.Equal(1, report.PartialByIntrinsicCount["0"]);
        Assert.Equal(1, report.PartialByIntrinsicCount["1"]);
        Assert.Equal(1, report.PartialByIntrinsicCount["2"]);
        Assert.Equal(2, report.PartialSoleReasonCounts[CensusReasonCodes.IntrinsicResidue]);
        Assert.Contains("exactly-one-intrinsic 1", report.SummaryText());
    }

    [Fact]
    public void ReportOrderingIsDeterministic()
    {
        CensusMethod M(string type, string method) => CensusClassifier.Classify(
            Input(method) with { Identity = new MethodIdentity("Synthetic", type, method, $"int {method}()") });
        var forward = CensusClassifier.BuildReport(
            [("B", M("Widget", "ComputeValue")), ("A", M("Gadget", "ComputeValue")), ("A", M("Widget", "ComputeValue"))]);
        var reverse = CensusClassifier.BuildReport(
            [("A", M("Widget", "ComputeValue")), ("A", M("Gadget", "ComputeValue")), ("B", M("Widget", "ComputeValue"))]);
        Assert.Equal(["A", "B"], forward.Assemblies.Select(a => a.Name));
        Assert.Equal(
            forward.Assemblies.SelectMany(a => a.Methods.Select(m => $"{a.Name}:{m.Identity.Type}::{m.Identity.Method}")),
            reverse.Assemblies.SelectMany(a => a.Methods.Select(m => $"{a.Name}:{m.Identity.Type}::{m.Identity.Method}")));
    }
}
