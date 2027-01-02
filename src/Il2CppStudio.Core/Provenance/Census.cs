using System.Reflection;
using System.Text;

namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// Queue taxonomy for reconstructed methods. Every method in a census lands in exactly one
/// category, checked in the order documented on <see cref="CensusClassifier"/>.
/// <see cref="EmptySilent"/> is the headline metric: a body that came out empty/trivial with
/// no recorded reason is silent data loss, unlike a visible <see cref="Stub"/>.
/// </summary>
public enum CensusCategory
{
    /// <summary>Real reconstructed body, no intrinsic residue, no unresolved/unsupported/unaccounted instructions.</summary>
    Restored,

    /// <summary>Real reconstructed body that still carries visible residue (intrinsics, unresolved sites, unaccounted instructions).</summary>
    Partial,

    /// <summary>Visible placeholder body (typed gap marker; legacy <c>throw null</c>) with a recorded reason: lift failure, no native code, or not lifted.</summary>
    Stub,

    /// <summary>Body contains only native-intrinsic marker calls and return plumbing; nothing was reconstructed.</summary>
    MarkerOnly,

    /// <summary>Empty/trivial body with no recorded reason although a real body was expected. Headline metric; target zero.</summary>
    EmptySilent,

    /// <summary>Empty/trivial body that is correct: abstract/extern/internal-call/P/Invoke declaration, substituted assembly, or a genuinely trivial native body.</summary>
    LegitEmpty,
}

/// <summary>Stable per-method census reason codes. A method may carry several; order is deterministic.</summary>
public static class CensusReasonCodes
{
    public const string IntrinsicResidue = "IntrinsicResidue";
    public const string UnresolvedCall = LedgerReasonCodes.UnresolvedCall;
    public const string UnresolvedVTableCall = LedgerReasonCodes.UnresolvedVTableCall;
    public const string UnsupportedInstruction = LedgerReasonCodes.UnsupportedInstruction;
    public const string ProbeNotElided = LedgerReasonCodes.ProbeNotElided;
    public const string UnaccountedInstructions = LedgerReasonCodes.UnaccountedInstructions;
    public const string LiftFailed = LedgerReasonCodes.LiftFailed;
    public const string LiftBudgetExceeded = LedgerReasonCodes.LiftBudgetExceeded;
    public const string DisassemblyTruncated = LedgerReasonCodes.DisassemblyTruncated;
    public const string NoNativeCode = LedgerReasonCodes.NoNativeCode;
    public const string NotLifted = LedgerReasonCodes.NotLifted;
    public const string PlaceholderBody = "PlaceholderBody";
    public const string MarkerOnlyBody = "MarkerOnlyBody";
    public const string EmptyBodyWithoutReason = "EmptyBodyWithoutReason";
    /// <summary>Trivial body, ledger fully accounted, but more native instructions are booked
    /// reconstructed than the trivial CIL can represent: frame-plumbing variance or dead
    /// computation booked as reconstructed instead of elided. Kept empty-silent and counted
    /// separately from incomplete-accounting cases so the two are never conflated.</summary>
    public const string EmptyBodyReconstructedOverBound = "EmptyBodyReconstructedOverBound";
    public const string DeclarationOnly = "DeclarationOnly";
    public const string SubstitutedAssembly = "SubstitutedAssembly";
    public const string TrivialNativeBody = "TrivialNativeBody";
    public const string HelperRoleAmbiguous = LedgerReasonCodes.HelperRoleAmbiguous;
    public const string HelperRoleInsufficientEvidence = LedgerReasonCodes.HelperRoleInsufficientEvidence;
    public const string HelperRoleIdentityOnly = LedgerReasonCodes.HelperRoleIdentityOnly;
    public const string HelperRoleArgumentNotRecovered = LedgerReasonCodes.HelperRoleArgumentNotRecovered;
}

/// <summary>
/// Everything the classifier needs about one method, gathered by the workspace census (or by
/// the synthetic corpus) from the lift result, the stub body and the declaration flags.
/// </summary>
public sealed record CensusMethodInput(
    MethodIdentity Identity,
    MethodLedger Ledger,
    bool LiftAttempted,
    bool LiftSucceeded,
    string? LiftError,
    bool HasBody,
    bool IsPlaceholderBody,
    bool IsTrivialBody,
    int CilInstructions,
    int NonMarkerInstructions,
    IReadOnlyDictionary<string, int> IntrinsicCounts,
    bool IsDeclarationOnly,
    bool IsSubstitutedAssembly,
    IReadOnlyList<string>? ExtraReasonCodes = null);

/// <summary>One method in the census bundle: category, reason codes, intrinsic counts and its ledger.</summary>
public sealed record CensusMethod(
    MethodIdentity Identity,
    CensusCategory Category,
    IReadOnlyList<string> ReasonCodes,
    IReadOnlyDictionary<string, int> IntrinsicCounts,
    int IntrinsicTotal,
    int CilInstructions,
    MethodLedger Ledger)
{
    /// <summary>
    /// Typed-promotion score for this method, percent: how much of the emitted IL
    /// is typed reconstruction rather than native-intrinsic residue. Restored and
    /// legit-empty are 100; partial is the non-intrinsic share of its IL
    /// instructions; marker-only, stub and empty-silent are 0. This measures the
    /// SSA-provenance → typed IL promotion outcome per method; it is not a claim
    /// that a shared SSA/HIR exists for every lifter.
    /// </summary>
    public double TypedPromotionPercent => Category switch
    {
        CensusCategory.Restored or CensusCategory.LegitEmpty => 100.0,
        CensusCategory.Partial when CilInstructions > 0 =>
            Math.Round(100.0 * Math.Max(0, CilInstructions - IntrinsicTotal) / CilInstructions, 1),
        _ => 0.0,
    };
}

/// <summary>Per-assembly census rollup with its methods (sorted deterministically).</summary>
public sealed record CensusAssembly(
    string Name,
    IReadOnlyDictionary<string, int> CategoryCounts,
    IReadOnlyDictionary<string, int> IntrinsicCounts,
    IReadOnlyDictionary<string, int> ReasonCounts,
    LedgerTotals Ledger,
    IReadOnlyList<CensusMethod> Methods);

/// <summary>
/// The census report bundle: headline empty-silent count, category/intrinsic/reason counts,
/// ledger totals, and per-assembly per-method detail. No timestamps or paths: the same input
/// produces byte-identical JSON, which is what the determinism gate compares.
/// </summary>
public sealed record CensusReport(
    int SchemaVersion,
    int EmptySilent,
    int Methods,
    IReadOnlyDictionary<string, int> CategoryCounts,
    IReadOnlyDictionary<string, int> IntrinsicCounts,
    IReadOnlyDictionary<string, int> ReasonCounts,
    LedgerTotals Ledger,
    IReadOnlyList<CensusAssembly> Assemblies)
{
    public const int CurrentSchemaVersion = 1;

    /// <summary>Registered environment switches at a non-default value when this census
    /// ran, names only. A bisected run is self-identifying; empty for a default run.</summary>
    public IReadOnlyList<string> NonDefaultSwitches { get; init; } = [];

    /// <summary>Build identity of the tool that produced this census
    /// (informational version, including the source revision when the
    /// build carries one). A census number without its head cannot be
    /// attributed or bisected; empty only for hand-built reports.</summary>
    public string BuildIdentity { get; init; } = "";

    /// <summary>Methods that needed promotion (everything except legit-empty).</summary>
    public int PromotionDenominator =>
        Methods - CategoryCounts.GetValueOrDefault("legit-empty");

    /// <summary>Percent of promotion-denominator methods fully promoted (restored).</summary>
    public double FullyPromotedPercent => PromotionDenominator == 0 ? 100.0
        : Math.Round(100.0 * CategoryCounts.GetValueOrDefault("restored") / PromotionDenominator, 1);

    /// <summary>Mean per-method typed-promotion score over the promotion denominator.</summary>
    public double MeanTypedPromotionPercent
    {
        get
        {
            var scored = Assemblies.SelectMany(a => a.Methods)
                .Where(m => m.Category != CensusCategory.LegitEmpty).ToList();
            return scored.Count == 0 ? 100.0
                : Math.Round(scored.Average(m => m.TypedPromotionPercent), 1);
        }
    }

    /// <summary>
    /// Partial methods carrying exactly one intrinsic call: the near-flip pool.
    /// Solving the last shape in each flips it to restored, so this count (not
    /// total intrinsic mass) sizes the next completeness point.
    /// </summary>
    public int PartialExactlyOneIntrinsic =>
        Assemblies.SelectMany(a => a.Methods)
            .Count(m => m.Category == CensusCategory.Partial && m.IntrinsicTotal == 1);

    /// <summary>Partial methods by intrinsic-count bucket (0, 1, 2, 3, 4-5, 6+): the near-flip histogram.</summary>
    public IReadOnlyDictionary<string, int> PartialByIntrinsicCount
    {
        get
        {
            var buckets = new SortedDictionary<string, int>(StringComparer.Ordinal)
            {
                ["0"] = 0, ["1"] = 0, ["2"] = 0, ["3"] = 0, ["4-5"] = 0, ["6+"] = 0,
            };
            foreach (var m in Assemblies.SelectMany(a => a.Methods))
            {
                if (m.Category != CensusCategory.Partial) continue;
                var key = m.IntrinsicTotal switch
                {
                    <= 0 => "0",
                    1 => "1",
                    2 => "2",
                    3 => "3",
                    <= 5 => "4-5",
                    _ => "6+",
                };
                buckets[key]++;
            }
            return buckets;
        }
    }

    /// <summary>
    /// Partial methods whose only recorded reason is one code, by that code:
    /// sole-cause pools are the only ones a single mechanism can flip.
    /// </summary>
    public IReadOnlyDictionary<string, int> PartialSoleReasonCounts =>
        CensusClassifier.SortedCounts(Assemblies.SelectMany(a => a.Methods)
            .Where(m => m.Category == CensusCategory.Partial && m.ReasonCodes.Count == 1)
            .GroupBy(m => m.ReasonCodes[0])
            .ToDictionary(g => g.Key, g => g.Count(), StringComparer.Ordinal));

    /// <summary>Human-readable summary. Residue is always shown, never folded away.</summary>
    public string SummaryText()
    {
        var sb = new StringBuilder();
        sb.AppendLine(FormattableString.Invariant($"Census: {Methods:N0} methods in {Assemblies.Count:N0} assemblies"));
        sb.AppendLine(FormattableString.Invariant($"  empty-silent (headline): {EmptySilent:N0}"));
        foreach (var category in Enum.GetValues<CensusCategory>())
            sb.AppendLine(FormattableString.Invariant(
                $"  {CategoryName(category),-14} {CategoryCounts.GetValueOrDefault(CategoryName(category)):N0}"));
        sb.AppendLine(FormattableString.Invariant(
            $"  typed promotion: {FullyPromotedPercent:F1}% fully promoted (restored / {PromotionDenominator:N0} needing promotion), mean per-method {MeanTypedPromotionPercent:F1}%"));
        var intrinsics = IntrinsicCounts.Values.Sum();
        sb.AppendLine(FormattableString.Invariant($"  intrinsic residue: {intrinsics:N0} call(s)") +
            (intrinsics > 0 ? $" ({string.Join(", ", IntrinsicCounts.Select(kv => $"{kv.Key} {kv.Value:N0}"))})" : ""));
        sb.AppendLine(FormattableString.Invariant(
            $"  ledger: {Ledger.TotalNativeInstructions:N0} native instructions = {Ledger.Reconstructed:N0} reconstructed + {Ledger.BoilerplateElided:N0} boilerplate-elided + {Ledger.InlinedCallee:N0} inlined-callee + {Ledger.Unresolved:N0} unresolved + {Ledger.Unaccounted:N0} unaccounted"));
        if (Ledger.UnreadBytes > 0)
            sb.AppendLine(FormattableString.Invariant(
                $"  ledger unread bytes: {Ledger.UnreadBytes:N0} (disassembly truncated)"));
        var nearFlipBuckets = string.Join(", ", PartialByIntrinsicCount.Select(kv => $"{kv.Key}:{kv.Value:N0}"));
        sb.AppendLine(FormattableString.Invariant(
            $"  partial near-flip: exactly-one-intrinsic {PartialExactlyOneIntrinsic:N0}; by intrinsic count {nearFlipBuckets}"));
        if (PartialSoleReasonCounts.Count > 0)
            sb.AppendLine("  partial sole-reason: " +
                string.Join(", ", PartialSoleReasonCounts.Select(kv => $"{kv.Key} {kv.Value:N0}")));
        if (ReasonCounts.Count > 0)
            sb.AppendLine(FormattableString.Invariant(
                $"  reasons: {string.Join(", ", ReasonCounts.Select(kv => $"{kv.Key} {kv.Value:N0}"))}"));
        if (BuildIdentity.Length > 0)
            sb.AppendLine($"  build: {BuildIdentity}");
        if (NonDefaultSwitches.Count > 0)
            sb.AppendLine(
                $"  non-default switches: {string.Join(", ", NonDefaultSwitches)} (output is not comparable to a default run)");
        return sb.ToString();
    }

    /// <summary>Stable kebab-case category name used in JSON keys, baselines and summaries.</summary>
    public static string CategoryName(CensusCategory category) => category switch
    {
        CensusCategory.Restored => "restored",
        CensusCategory.Partial => "partial",
        CensusCategory.Stub => "stub",
        CensusCategory.MarkerOnly => "marker-only",
        CensusCategory.EmptySilent => "empty-silent",
        CensusCategory.LegitEmpty => "legit-empty",
        _ => category.ToString(),
    };
}

/// <summary>Classifies methods into the census taxonomy and aggregates report bundles.</summary>
public static class CensusClassifier
{
    /// <summary>
    /// Classification order (first match wins):
    /// 1. declaration-only / substituted assembly with no real body → legit-empty;
    /// 2. placeholder body, failed lift, or never lifted → stub (visible, reason recorded);
    /// 3. empty/trivial body: legit-empty when the native body itself is trivial, otherwise
    ///    empty-silent (a real body was expected and none, and no reason, was produced);
    /// 4. intrinsic markers but no reconstructed instructions → marker-only;
    /// 5. any residue (intrinsics, unresolved, unaccounted) → partial;
    /// 6. otherwise restored.
    /// </summary>
    public static CensusMethod Classify(CensusMethodInput input)
    {
        var reasons = new SortedSet<string>(StringComparer.Ordinal);
        if (input.ExtraReasonCodes is not null)
            foreach (var reason in input.ExtraReasonCodes) reasons.Add(reason);
        var intrinsicTotal = input.IntrinsicCounts.Values.Sum();
        if (intrinsicTotal > 0) reasons.Add(CensusReasonCodes.IntrinsicResidue);
        foreach (var entry in input.Ledger.Entries)
            if (entry.Disposition == LedgerDisposition.Unresolved && entry.ReasonCode is { } code)
                reasons.Add(code);
        if (input.Ledger.Unaccounted > 0) reasons.Add(CensusReasonCodes.UnaccountedInstructions);
        if (input.Ledger.UnreadBytes > 0) reasons.Add(CensusReasonCodes.DisassemblyTruncated);

        var trivialNative = input.Ledger.TotalNativeInstructions <= 2;
        CensusCategory category;
        if ((input.IsDeclarationOnly || input.IsSubstitutedAssembly) && (input.IsTrivialBody || !input.HasBody))
        {
            category = CensusCategory.LegitEmpty;
            reasons.Add(input.IsSubstitutedAssembly && !input.IsDeclarationOnly
                ? CensusReasonCodes.SubstitutedAssembly : CensusReasonCodes.DeclarationOnly);
        }
        else if (input.IsPlaceholderBody || (input.LiftAttempted && !input.LiftSucceeded) || !input.LiftAttempted)
        {
            // A placeholder with a recorded reason is a visible stub. The one exception: a
            // placeholder for a genuinely trivial native body is legitimately empty.
            if (input.IsPlaceholderBody && trivialNative && input.LiftSucceeded)
            {
                category = CensusCategory.LegitEmpty;
                reasons.Add(CensusReasonCodes.TrivialNativeBody);
            }
            else
            {
                category = CensusCategory.Stub;
                reasons.Add(CensusReasonCodes.PlaceholderBody);
                reasons.Add(!input.LiftAttempted ? CensusReasonCodes.NotLifted
                    : input.LiftError is "no native code" or "no image" ? CensusReasonCodes.NoNativeCode
                    : CensusReasonCodes.LiftFailed);
            }
        }
        else if (!input.HasBody || input.IsTrivialBody)
        {
            // A trivial body is legitimately empty when the native body was
            // trivial, or when the whole native body is accounted for without
            // residue: every instruction was proven boilerplate (metadata /
            // class-init plumbing around an empty or default-returning body)
            // or reconstructed into the trivial body itself, whose CIL size
            // (plus prologue/epilogue/return) bounds how much native code it
            // can honestly represent. A large
            // "reconstructed" count behind a bare return, any unresolved or
            // unaccounted instruction, or any intrinsic stays empty-silent:
            // that is silent loss, not a trivial body.
            var accountedTrivial = input.HasBody && input.LiftSucceeded
                && intrinsicTotal == 0
                && input.Ledger.CountOf(LedgerDisposition.Unresolved) == 0
                && input.Ledger.Unaccounted == 0
                && input.Ledger.UnreadBytes == 0
                && input.Ledger.CountOf(LedgerDisposition.Reconstructed)
                    <= input.CilInstructions + 2;
            if (trivialNative || accountedTrivial)
            {
                category = CensusCategory.LegitEmpty;
                reasons.Add(CensusReasonCodes.TrivialNativeBody);
            }
            else
            {
                category = CensusCategory.EmptySilent;
                var fullyAccounted = input.HasBody && input.LiftSucceeded
                    && intrinsicTotal == 0
                    && input.Ledger.CountOf(LedgerDisposition.Unresolved) == 0
                    && input.Ledger.Unaccounted == 0
                    && input.Ledger.UnreadBytes == 0;
                reasons.Add(fullyAccounted
                    ? CensusReasonCodes.EmptyBodyReconstructedOverBound
                    : CensusReasonCodes.EmptyBodyWithoutReason);
            }
        }
        else if (intrinsicTotal > 0 && input.NonMarkerInstructions <= 0)
        {
            category = CensusCategory.MarkerOnly;
            reasons.Add(CensusReasonCodes.MarkerOnlyBody);
        }
        else if (intrinsicTotal > 0
                 || input.Ledger.CountOf(LedgerDisposition.Unresolved) > 0
                 || input.Ledger.Unaccounted > 0
                 || input.Ledger.UnreadBytes > 0)
        {
            category = CensusCategory.Partial;
        }
        else
        {
            category = CensusCategory.Restored;
        }

        return new CensusMethod(
            input.Identity,
            category,
            reasons.ToList(),
            SortedCounts(input.IntrinsicCounts),
            intrinsicTotal,
            input.CilInstructions,
            input.Ledger.WithIdentity(input.Identity));
    }

    /// <summary>Aggregates classified methods (grouped by assembly name) into a deterministic report.</summary>
    public static CensusReport BuildReport(IEnumerable<(string Assembly, CensusMethod Method)> methods)
    {
        var assemblies = methods
            .GroupBy(m => m.Assembly, StringComparer.Ordinal)
            .OrderBy(g => g.Key, StringComparer.Ordinal)
            .Select(g =>
            {
                var sorted = g.Select(m => m.Method)
                    .OrderBy(m => m.Identity.Type, StringComparer.Ordinal)
                    .ThenBy(m => m.Identity.Method, StringComparer.Ordinal)
                    .ThenBy(m => m.Identity.Signature, StringComparer.Ordinal)
                    .ThenBy(m => m.Identity.Rva, StringComparer.Ordinal)
                    .ToList();
                return new CensusAssembly(
                    g.Key,
                    CategoryCounts(sorted),
                    SumCounts(sorted.Select(m => m.IntrinsicCounts)),
                    ReasonCounts(sorted),
                    LedgerTotals.Sum(sorted.Select(m => m.Ledger)),
                    sorted);
            })
            .ToList();
        var all = assemblies.SelectMany(a => a.Methods).ToList();
        return new CensusReport(
            CensusReport.CurrentSchemaVersion,
            all.Count(m => m.Category == CensusCategory.EmptySilent),
            all.Count,
            CategoryCounts(all),
            SumCounts(all.Select(m => m.IntrinsicCounts)),
            ReasonCounts(all),
            LedgerTotals.Sum(all.Select(m => m.Ledger)),
            assemblies)
        {
            NonDefaultSwitches = EnvSwitches.NonDefaultNames(),
            BuildIdentity = typeof(CensusReport).Assembly
                .GetCustomAttribute<AssemblyInformationalVersionAttribute>()
                ?.InformationalVersion ?? "",
        };
    }

    private static IReadOnlyDictionary<string, int> CategoryCounts(IReadOnlyList<CensusMethod> methods)
    {
        var counts = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var category in Enum.GetValues<CensusCategory>())
            counts[CensusReport.CategoryName(category)] = methods.Count(m => m.Category == category);
        return counts;
    }

    private static IReadOnlyDictionary<string, int> ReasonCounts(IReadOnlyList<CensusMethod> methods) =>
        SortedCounts(methods.SelectMany(m => m.ReasonCodes)
            .GroupBy(r => r, StringComparer.Ordinal)
            .ToDictionary(g => g.Key, g => g.Count(), StringComparer.Ordinal));

    private static IReadOnlyDictionary<string, int> SumCounts(IEnumerable<IReadOnlyDictionary<string, int>> sources)
    {
        var sums = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var source in sources)
            foreach (var (key, value) in source)
                sums[key] = sums.GetValueOrDefault(key) + value;
        return SortedCounts(sums);
    }

    /// <summary>Ordinal-sorted copy so JSON serialization order is deterministic.</summary>
    public static IReadOnlyDictionary<string, int> SortedCounts(IReadOnlyDictionary<string, int> counts) =>
        counts.Where(kv => kv.Value != 0)
            .OrderBy(kv => kv.Key, StringComparer.Ordinal)
            .ToDictionary(kv => kv.Key, kv => kv.Value, StringComparer.Ordinal);
}
