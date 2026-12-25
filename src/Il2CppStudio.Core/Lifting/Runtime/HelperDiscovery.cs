using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>Outcome of role discovery for one non-metadata call target.</summary>
public enum HelperDiscoveryStatus
{
    /// <summary>A role met its proof obligations and cleared the ambiguity margin.</summary>
    Identified,
    /// <summary>Two or more roles scored within the ambiguity margin; identity declined.</summary>
    Ambiguous,
    /// <summary>No role reached the discriminating-signal threshold.</summary>
    InsufficientEvidence,
}

/// <summary>One scored role candidate with the signals that fired for it.</summary>
public sealed record HelperRoleCandidate(
    RuntimeHelperKind Role, double Score, bool Discriminating, IReadOnlyList<string> Signals);

/// <summary>
/// Discovery record for one call target: assigned role or decline reason, score and margin,
/// firing signals, and competing candidates. Every non-metadata target gets one, so residue
/// can be reason-coded instead of collapsing to an unnamed unresolved call.
/// </summary>
public sealed record HelperDiscovery(
    ulong Va,
    HelperDiscoveryStatus Status,
    RuntimeHelperKind Role,
    double Score,
    double Margin,
    int CallSites,
    IReadOnlyList<string> Signals,
    IReadOnlyList<HelperRoleCandidate> Candidates)
{
    /// <summary>Stable ledger/census reason code for a declined identity, or null when identified.</summary>
    public string? ReasonCode => Status switch
    {
        HelperDiscoveryStatus.Ambiguous => LedgerReasonCodes.HelperRoleAmbiguous,
        HelperDiscoveryStatus.InsufficientEvidence => LedgerReasonCodes.HelperRoleInsufficientEvidence,
        _ => null,
    };

    /// <summary>Human-readable evidence package summary, bounded and deterministic.</summary>
    public string Describe() => Status switch
    {
        HelperDiscoveryStatus.Identified =>
            $"{Role} score {Score:F0} margin {Margin:F0} [{string.Join("; ", Signals)}]",
        HelperDiscoveryStatus.Ambiguous =>
            $"ambiguous between {string.Join(" and ", Candidates.Take(2).Select(c => $"{c.Role} {c.Score:F0}"))} " +
            $"[{string.Join("; ", Signals)}]",
        _ => $"insufficient evidence (best {(Candidates.Count > 0 ? $"{Candidates[0].Role} {Candidates[0].Score:F0}" : "none")})",
    };
}

/// <summary>
/// Acceptance rules for direct use-pattern evidence. Identification is kind-first and
/// singleton: a pattern names a helper only when exactly one unknown target carries the
/// evidence at scale and several times the runner-up, so ambiguity declines instead of
/// guessing. The metadata initializer is the one multi-accept family (several variants
/// coexist), gated by purity instead of margin. Hard contradictions are vetoes applied
/// by the caller before a target enters the candidate list at all.
/// </summary>
public static class UsePatternRules
{
    /// <summary>
    /// The single winning candidate, or null when none clears
    /// <paramref name="minEvidence"/> evidence sites or the best does not have at least
    /// <paramref name="margin"/> times the runner-up's evidence.
    /// </summary>
    public static ulong? SingletonWinner(
        IReadOnlyList<(ulong Va, int Evidence)> candidates, int minEvidence, double margin)
    {
        var ordered = candidates.Where(c => c.Evidence > 0)
            .OrderByDescending(c => c.Evidence).ThenBy(c => c.Va).ToList();
        if (ordered.Count == 0 || ordered[0].Evidence < minEvidence) return null;
        if (ordered.Count > 1 && ordered[0].Evidence < margin * ordered[1].Evidence) return null;
        return ordered[0].Va;
    }

    /// <summary>Metadata-initializer acceptance: at least 10 slot-address sites and at
    /// least 90% of all calls to the target in that form.</summary>
    public static bool MetadataInitializerAccepted(int slotAddressSites, int sites) =>
        slotAddressSites >= 10 && sites > 0 && slotAddressSites >= 0.9 * sites;
}

/// <summary>Structural/adjacency facts about a target body that statistics alone cannot see.</summary>
public sealed record HelperBodyFacts(
    RuntimeHelperKind AnchorRole = RuntimeHelperKind.Unknown,
    string? AnchorApi = null,
    bool IsInstBody = false,
    bool ClassInitGate = false,
    bool NeverReturns = false,
    double NextCallRaiseRatio = 0);

/// <summary>
/// Scored role discovery over call-site statistics plus body facts.
/// Each role accumulates independent signals; contradictions subtract. A role is assigned only
/// when a discriminating signal fired, the score clears <see cref="IdentifyThreshold"/>, and it
/// beats every other candidate by <see cref="AmbiguityMargin"/>. Otherwise the target declines with
/// a reason code — guessing a role would fabricate semantics at every call site.
/// </summary>
public static class HelperDiscoveryScorer
{
    public const double IdentifyThreshold = 50;
    public const double AmbiguityFloor = 35;
    public const double AmbiguityMargin = 15;

    public static HelperDiscovery Score(ulong va, CallSiteStats s, HelperBodyFacts facts)
    {
        var candidates = new List<HelperRoleCandidate>();
        void Add(RuntimeHelperKind role, double score, bool discriminating, List<string> signals)
        {
            if (score > 0) candidates.Add(new HelperRoleCandidate(role, score, discriminating, signals));
        }
        double Ratio(int n) => s.Sites == 0 ? 0 : (double)n / s.Sites;
        // Statistical agreement mirrors RuntimeHelperMap.Agrees: majority at scale, 80% for small samples.
        bool Agrees(int n) => s.Sites >= 2 && Ratio(n) >= (s.Sites >= 10 ? 0.5 : 0.8);

        if (facts.AnchorRole != RuntimeHelperKind.Unknown)
            Add(facts.AnchorRole, 100, true, [$"anchor:{facts.AnchorApi ?? facts.AnchorRole.ToString()}"]);

        // Write barrier: store-then-lea shape, result ignored, never trap-followed.
        if (Agrees(s.WriteBarrierShape) && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.WriteBarrier, 40 + 40 * Ratio(s.WriteBarrierShape), true,
                [$"write-barrier-shape {s.WriteBarrierShape}/{s.Sites}"]);

        // Metadata init: lea of a usage global, result (mostly) ignored. The scanner window misses
        // the lea at some sites, so at scale a strong-but-not-majority lea ratio plus an ignored
        // result and no trap still discriminates; a used result contradicts it (assignability
        // checks also take a klass-shaped first argument but return a verdict).
        var lea = Ratio(s.RcxLeaUsage);
        if (s.FollowedByInt3 == 0 && Ratio(s.RaxUsedAfter) < 0.1
            && (Agrees(s.RcxLeaUsage) && lea >= 0.8
                || s.Sites >= 10 && lea >= 0.65
                || s.FollowedByInitFlagWrite >= 2 && Ratio(s.FollowedByInitFlagWrite) >= 0.8))
            Add(RuntimeHelperKind.MetadataInit, 35 + 45 * lea, true,
                [$"lea-usage {s.RcxLeaUsage}/{s.Sites}", $"result-ignored {s.Sites - s.RaxUsedAfter}/{s.Sites}"]);

        // Class init: exact gate body jumping to the anchored implementation, or a TypeInfo
        // argument whose result is ignored at scale.
        if (facts.ClassInitGate && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.ClassInit, 85, true, ["class-init-gate-body"]);
        else if (s.Sites >= 10 && Ratio(s.RcxFromTypeInfo) >= 0.8 && Ratio(s.RaxUsedAfter) < 0.1 && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.ClassInit, 30 + 40 * Ratio(s.RcxFromTypeInfo), false,
                [$"typeinfo-arg {s.RcxFromTypeInfo}/{s.Sites}", "result-ignored"]);

        // IsInst: structural body proof (returns object-or-null) is discriminating even when the
        // scanner only sees the TypeInfo argument at a minority of sites (the rest arrive via
        // rgctx/element-class loads outside its window). Cast has no such body proof here, so it
        // keeps the majority statistical bar — that asymmetry is what separates the pair.
        if (facts.IsInstBody && Ratio(s.RaxUsedAfter) >= 0.8 && s.FollowedByInt3 == 0
            && s.RdxFromTypeInfo >= 2 && Ratio(s.RdxFromTypeInfo) >= 0.2)
            Add(RuntimeHelperKind.IsInst, 60 + 30 * Ratio(s.RdxFromTypeInfo), true,
                ["isinst-body", $"typeinfo-arg {s.RdxFromTypeInfo}/{s.Sites}", $"result-used {s.RaxUsedAfter}/{s.Sites}"]);
        else if (Agrees(s.RdxFromTypeInfo) && Ratio(s.RaxUsedAfter) >= 0.8 && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.IsInst, 25 + 35 * Ratio(s.RdxFromTypeInfo), false,
                [$"typeinfo-arg {s.RdxFromTypeInfo}/{s.Sites}", "result-used"]);

        if (Agrees(s.RdxFromTypeInfo) && Ratio(s.RaxUsedAfter) >= 0.8 && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.Cast, 30 + 40 * Ratio(s.RdxFromTypeInfo), true,
                [$"typeinfo-arg {s.RdxFromTypeInfo}/{s.Sites}", $"result-used {s.RaxUsedAfter}/{s.Sites}"]);

        // Object allocation: sole TypeInfo argument, result used.
        if (Agrees(s.RcxFromTypeInfo) && Ratio(s.RaxUsedAfter) >= 0.8 && s.FollowedByInt3 == 0
            && Ratio(s.RdxFromTypeInfo) < 0.1)
            Add(RuntimeHelperKind.ObjectNew, 30 + 40 * Ratio(s.RcxFromTypeInfo), true,
                [$"typeinfo-arg {s.RcxFromTypeInfo}/{s.Sites}", "result-used"]);

        // String intern: string-literal-shaped argument, result used as a string.
        if (s.Sites >= 2 && Ratio(s.RcxFromStringLiteral) >= 0.5 && Ratio(s.RaxUsedAfter) >= 0.8
            && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.StringIntern, 30 + 40 * Ratio(s.RcxFromStringLiteral), true,
                [$"string-literal-arg {s.RcxFromStringLiteral}/{s.Sites}", "result-used"]);

        // Runtime-type descriptor argument: reflection Type object vs class descriptor cannot be
        // separated by argument shape alone, so both score and the margin rule declines unless a
        // discriminating signal separates them. That signal is result use at klass-descriptor
        // offsets (byval_arg lea, static_fields/rgctx/element_class loads) together with a
        // constant second argument (the initialise flag): a Type object result is consumed as
        // a managed object, never at descriptor offsets, and the type-object helper takes no
        // flag argument. All three obligations must agree at majority strength; any one
        // missing keeps the ambiguous decline.
        if (s.Sites >= 2 && s.FollowedByInt3 == 0
            && (Ratio(s.RaxUsedAfter) >= 0.8 || Ratio(s.ResultKlassUse) >= 0.5)
            && (Ratio(s.RcxFromIl2CppType) >= 0.5 || Ratio(s.ResultByvalUse) >= 0.5))
        {
            var klassUse = Ratio(s.ResultKlassUse);
            var constFlag = Ratio(s.RdxConst);
            if (klassUse >= 0.5 && constFlag >= 0.5)
                Add(RuntimeHelperKind.ClassFromType, 45 + 30 * klassUse + 15 * constFlag, true,
                    [$"runtime-type-arg {s.RcxFromIl2CppType}/{s.Sites}",
                     $"const-flag {s.RdxConst}/{s.Sites}",
                     $"result-klass-use {s.ResultKlassUse}/{s.Sites}", $"result-byval-use {s.ResultByvalUse}/{s.Sites}"]);
            Add(RuntimeHelperKind.TypeObject, 30 + 35 * Ratio(s.RcxFromIl2CppType), false,
                [$"runtime-type-arg {s.RcxFromIl2CppType}/{s.Sites}", "result-used"]);
            Add(RuntimeHelperKind.ClassFromType, 30 + 35 * Ratio(s.RcxFromIl2CppType), false,
                [$"runtime-type-arg {s.RcxFromIl2CppType}/{s.Sites}", "result-used"]);
        }

        // No-return helpers: trap-followed sites or a body with no return path.
        if (s.Sites >= 2 && Ratio(s.RaxUsedAfter) < 0.1
            && (Ratio(s.FollowedByTrap) >= 0.8 || facts.NeverReturns && s.Sites >= 10))
        {
            var raise = Ratio(s.RcxSetJustBefore) >= 0.5;
            Add(raise ? RuntimeHelperKind.Raise : RuntimeHelperKind.ThrowHelper,
                45 + 35 * Math.Max(Ratio(s.FollowedByTrap), facts.NeverReturns ? 0.8 : 0), true,
                [facts.NeverReturns ? "no-return-body" : $"trap-followed {s.FollowedByTrap}/{s.Sites}",
                 $"arg-set {s.RcxSetJustBefore}/{s.Sites}"]);
        }

        // Exception factory: result feeds a raise helper at most sites.
        if (s.Sites >= 2 && facts.NextCallRaiseRatio >= 0.8)
            Add(RuntimeHelperKind.ExceptionFactory, 40 + 40 * facts.NextCallRaiseRatio, true,
                [$"result-to-raise {facts.NextCallRaiseRatio:F2}"]);

        // Interface lookup: result is immediately called through.
        if (s.Sites >= 2 && Ratio(s.FollowedByIndirectCallAtRax) >= 0.5)
            Add(RuntimeHelperKind.InterfaceLookup, 35 + 40 * Ratio(s.FollowedByIndirectCallAtRax), true,
                [$"indirect-call-through-result {s.FollowedByIndirectCallAtRax}/{s.Sites}"]);

        // Memset-zero shape.
        if (Agrees(s.MemZeroShape) && s.FollowedByInt3 == 0)
            Add(RuntimeHelperKind.MemZero, 40 + 40 * Ratio(s.MemZeroShape), true,
                [$"memzero-shape {s.MemZeroShape}/{s.Sites}"]);

        candidates = candidates
            .GroupBy(c => c.Role)
            .Select(g => g.OrderByDescending(c => c.Score).First())
            .OrderByDescending(c => c.Score)
            .ThenBy(c => c.Role)
            .ToList();

        if (candidates.Count == 0)
            return new HelperDiscovery(va, HelperDiscoveryStatus.InsufficientEvidence,
                RuntimeHelperKind.Unknown, 0, 0, s.Sites, [], candidates);
        var top = candidates[0];
        var margin = candidates.Count > 1 ? top.Score - candidates[1].Score : top.Score;
        if (top.Discriminating && top.Score >= IdentifyThreshold && margin >= AmbiguityMargin)
            return new HelperDiscovery(va, HelperDiscoveryStatus.Identified, top.Role,
                top.Score, margin, s.Sites, top.Signals, candidates);
        if (top.Score >= AmbiguityFloor && margin < AmbiguityMargin && candidates.Count > 1)
            return new HelperDiscovery(va, HelperDiscoveryStatus.Ambiguous, RuntimeHelperKind.Unknown,
                top.Score, margin, s.Sites,
                candidates.Take(2).SelectMany(c => c.Signals.Select(sig => $"{c.Role}:{sig}")).ToList(),
                candidates);
        return new HelperDiscovery(va, HelperDiscoveryStatus.InsufficientEvidence,
            RuntimeHelperKind.Unknown, top.Score, margin, s.Sites, top.Signals, candidates);
    }
}
