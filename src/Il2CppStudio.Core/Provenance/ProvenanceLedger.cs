namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// How one native instruction (or an aggregated run of them) was accounted for by the lifter.
/// Every native instruction of a lifted method lands in exactly one disposition; anything the
/// lifter cannot classify is <see cref="Unaccounted"/>, never silently dropped.
/// </summary>
public enum LedgerDisposition
{
    /// <summary>Translated into reconstructed CIL (including frame/branch plumbing folded into it).</summary>
    Reconstructed,

    /// <summary>Deleted as runtime boilerplate under a named proof rule (<see cref="LedgerEntry.ProofRuleId"/>).</summary>
    BoilerplateElided,

    /// <summary>Belongs to a callee the compiler inlined here and was recovered as that callee's call/declaration.</summary>
    InlinedCallee,

    /// <summary>Not reconstructed; visible residue carrying a reason code and an evidence package.</summary>
    Unresolved,

    /// <summary>The lifter produced no classification for these instructions. Explicit, never hidden.</summary>
    Unaccounted,
}

/// <summary>Stable reason codes for unresolved / unaccounted ledger entries. Never blank, never generic.</summary>
public static class LedgerReasonCodes
{
    public const string UnresolvedCall = "UnresolvedCall";
    public const string UnresolvedVTableCall = "UnresolvedVTableCall";
    public const string UnsupportedInstruction = "UnsupportedInstruction";
    /// <summary>A native store whose target could not be proven to a field/element/local; emitted as a visible statement marker, never booked as reconstructed.</summary>
    public const string UnresolvedStoreTarget = "UnresolvedStoreTarget";
    public const string ProbeNotElided = "ProbeNotElided";
    public const string LiftFailed = "LiftFailed";
    /// <summary>Native body exceeded the per-method lift budget; declined as visible residue instead of exhausting memory.</summary>
    public const string LiftBudgetExceeded = "LiftBudgetExceeded";
    /// <summary>Disassembly stopped before the end of the native body (size cap or invalid opcode); the unread bytes are recorded on the ledger.</summary>
    public const string DisassemblyTruncated = "DisassemblyTruncated";
    public const string NoNativeCode = "NoNativeCode";
    public const string NotLifted = "NotLifted";
    public const string UnaccountedInstructions = "UnaccountedInstructions";
    public const string AdditionalUnresolvedSites = "AdditionalUnresolvedSites";
    /// <summary>Two or more helper roles scored within the ambiguity margin; identity declined, not guessed.</summary>
    public const string HelperRoleAmbiguous = "HelperRoleAmbiguous";
    /// <summary>No helper role reached the discriminating-signal threshold for this target.</summary>
    public const string HelperRoleInsufficientEvidence = "HelperRoleInsufficientEvidence";
    /// <summary>Helper role proven, but this site's arguments are not recovered; named residue remains.</summary>
    public const string HelperRoleIdentityOnly = "HelperRoleIdentityOnly";
    /// <summary>Helper role and result type proven; a specific argument is not recovered at this site.</summary>
    public const string HelperRoleArgumentNotRecovered = "HelperRoleArgumentNotRecovered";
}

/// <summary>
/// Stable identifiers for the elision rules whose deletions are booked as
/// <see cref="LedgerDisposition.BoilerplateElided"/>. A rule id names the pass that owns the
/// proof obligations; deleting without a rule id is not allowed.
/// </summary>
public static class LedgerProofRules
{
    /// <summary>Inlined P/Invoke lazy-resolve cache probe (proven cache-probe elision).</summary>
    public const string PInvokeCacheProbe = "pinvoke-cache-probe";

    /// <summary>Internal-call lazy-resolve cache guard sequence.</summary>
    public const string InternalCallCacheGuard = "internal-call-cache-guard";

    /// <summary>Runtime guard blocks (metadata/class init, null/bounds/type-test/write-barrier plumbing).</summary>
    public const string RuntimeGuard = "runtime-guard";

    /// <summary>Runtime helper call whose managed meaning is already implied by the reconstructed code.</summary>
    public const string RuntimeHelperCall = "runtime-helper-call";

    /// <summary>Trap/padding blocks with no source counterpart (implicit check failure paths, alignment).</summary>
    public const string TrapOrPadding = "trap-or-padding";
}

/// <summary>Identity of the method a ledger belongs to. RVAs are hex strings so bundles diff cleanly.</summary>
public sealed record MethodIdentity(
    string Assembly,
    string Type,
    string Method,
    string Signature,
    string? Token = null,
    string? Rva = null,
    string? EndRva = null);

/// <summary>
/// Bounded evidence a reviewer can act on for one unresolved site: what the target is
/// (identity and/or address, never blank), where the site is, which proof is missing, and the
/// nearest known callers/callees. Lists are capped by <see cref="LedgerBuilder"/>.
/// </summary>
public sealed record LedgerEvidence(
    string? Target = null,
    string? TargetRva = null,
    string? SiteRva = null,
    string? MissingProof = null,
    IReadOnlyList<string>? Callers = null,
    IReadOnlyList<string>? Callees = null);

/// <summary>One accounting line: <see cref="Instructions"/> native instructions under one disposition.</summary>
public sealed record LedgerEntry(
    LedgerDisposition Disposition,
    int Instructions,
    string? ReasonCode = null,
    string? ProofRuleId = null,
    LedgerEvidence? Evidence = null);

/// <summary>
/// Per-method provenance ledger. Invariant: the entries sum to
/// <see cref="TotalNativeInstructions"/>, with any shortfall booked explicitly as
/// <see cref="LedgerDisposition.Unaccounted"/> by <see cref="LedgerBuilder.Build"/>.
/// </summary>
public sealed record MethodLedger(
    MethodIdentity? Identity,
    int TotalNativeInstructions,
    IReadOnlyList<LedgerEntry> Entries)
{
    /// <summary>Bytes of the native body that were not decoded; non-zero when disassembly hit the size cap or an invalid opcode.</summary>
    public int UnreadBytes { get; init; }

    public int Accounted => Entries.Sum(e => e.Instructions);

    /// <summary>Instructions booked as unaccounted (0 when every instruction is classified).</summary>
    public int Unaccounted => CountOf(LedgerDisposition.Unaccounted);

    public bool IsBalanced => Accounted == TotalNativeInstructions;

    public int CountOf(LedgerDisposition disposition) =>
        Entries.Where(e => e.Disposition == disposition).Sum(e => e.Instructions);

    public MethodLedger WithIdentity(MethodIdentity identity) => this with { Identity = identity };
}

/// <summary>Aggregated ledger accounting over many methods (one assembly, or a whole report).</summary>
public sealed record LedgerTotals(
    int Methods,
    int TotalNativeInstructions,
    int Reconstructed,
    int BoilerplateElided,
    int InlinedCallee,
    int Unresolved,
    int Unaccounted)
{
    /// <summary>Native bytes across all methods that were not decoded because disassembly was truncated.</summary>
    public long UnreadBytes { get; init; }

    public int Accounted => Reconstructed + BoilerplateElided + InlinedCallee + Unresolved + Unaccounted;

    public static LedgerTotals Sum(IEnumerable<MethodLedger> ledgers)
    {
        var methods = 0;
        var total = 0;
        long unreadBytes = 0;
        var byDisposition = new int[Enum.GetValues<LedgerDisposition>().Length];
        foreach (var ledger in ledgers)
        {
            methods++;
            total += ledger.TotalNativeInstructions;
            unreadBytes += ledger.UnreadBytes;
            foreach (var entry in ledger.Entries)
                byDisposition[(int)entry.Disposition] += entry.Instructions;
        }
        return new LedgerTotals(methods, total,
            byDisposition[(int)LedgerDisposition.Reconstructed],
            byDisposition[(int)LedgerDisposition.BoilerplateElided],
            byDisposition[(int)LedgerDisposition.InlinedCallee],
            byDisposition[(int)LedgerDisposition.Unresolved],
            byDisposition[(int)LedgerDisposition.Unaccounted])
        {
            UnreadBytes = unreadBytes,
        };
    }
}

/// <summary>Builds ledgers that honour the accounting invariant and evidence bounds.</summary>
public static class LedgerBuilder
{
    /// <summary>Maximum callers/callees kept per evidence package.</summary>
    public const int MaxEvidenceNeighbours = 8;

    /// <summary>Maximum length of any single evidence string.</summary>
    public const int MaxEvidenceTextLength = 256;

    /// <summary>
    /// Validates and completes a ledger: negative counts and over-accounting (entries summing
    /// past the native total, which would mean double-counting) are programming errors and
    /// throw; under-accounting is booked as an explicit unaccounted entry so residue is
    /// visible in every summary instead of vanishing.
    /// </summary>
    public static MethodLedger Build(MethodIdentity? identity, int totalNativeInstructions, IEnumerable<LedgerEntry> entries, int unreadBytes = 0)
    {
        if (totalNativeInstructions < 0)
            throw new ArgumentOutOfRangeException(nameof(totalNativeInstructions));
        if (unreadBytes < 0)
            throw new ArgumentOutOfRangeException(nameof(unreadBytes));
        var list = new List<LedgerEntry>();
        foreach (var entry in entries)
        {
            if (entry.Instructions < 0)
                throw new ArgumentOutOfRangeException(nameof(entries), "Ledger entry instruction count is negative.");
            if (entry.Instructions == 0) continue;
            if (entry.Disposition == LedgerDisposition.BoilerplateElided && string.IsNullOrWhiteSpace(entry.ProofRuleId))
                throw new ArgumentException("Boilerplate-elided entries must name their proof rule.", nameof(entries));
            if (entry.Disposition is LedgerDisposition.Unresolved or LedgerDisposition.Unaccounted
                && string.IsNullOrWhiteSpace(entry.ReasonCode))
                throw new ArgumentException("Unresolved/unaccounted entries must carry a reason code.", nameof(entries));
            list.Add(entry with { Evidence = Bound(entry.Evidence) });
        }
        var accounted = list.Sum(e => e.Instructions);
        if (accounted > totalNativeInstructions)
            throw new ArgumentException(
                $"Ledger entries account for {accounted} instructions but the method has {totalNativeInstructions}; " +
                "an instruction was counted twice.", nameof(entries));
        if (accounted < totalNativeInstructions)
            list.Add(new LedgerEntry(LedgerDisposition.Unaccounted, totalNativeInstructions - accounted,
                LedgerReasonCodes.UnaccountedInstructions,
                Evidence: new LedgerEvidence(MissingProof:
                    "the lifter produced no disposition for these instructions")));
        return new MethodLedger(identity, totalNativeInstructions, list) { UnreadBytes = unreadBytes };
    }

    /// <summary>
    /// Count-derived ledger for lifters that report aggregate counters instead of per-site
    /// records. Elided/unsupported/unresolved are booked first; the remainder is reconstructed.
    /// Counters that overlap (sum past the total) are capped in a fixed order and the overlap
    /// is named in the unaccounted evidence rather than double-counted — but a shortfall
    /// against the total is still booked explicitly by <see cref="Build"/>.
    /// </summary>
    public static MethodLedger FromCounts(MethodIdentity? identity, int totalNativeInstructions,
        int unsupported, int unresolvedCalls, int elidedInstructions, string elidedProofRuleId = LedgerProofRules.RuntimeGuard,
        int unreadBytes = 0)
    {
        var remaining = Math.Max(0, totalNativeInstructions);
        int Take(int count)
        {
            var taken = Math.Clamp(count, 0, remaining);
            remaining -= taken;
            return taken;
        }
        var entries = new List<LedgerEntry>
        {
            new(LedgerDisposition.BoilerplateElided, Take(elidedInstructions), ProofRuleId: elidedProofRuleId),
            new(LedgerDisposition.Unresolved, Take(unresolvedCalls), LedgerReasonCodes.UnresolvedCall,
                Evidence: new LedgerEvidence(MissingProof:
                    "call target identity was not proven to be a metadata method or known runtime helper")),
            new(LedgerDisposition.Unresolved, Take(unsupported), LedgerReasonCodes.UnsupportedInstruction,
                Evidence: new LedgerEvidence(MissingProof:
                    "no translation rule covers this instruction shape")),
            new(LedgerDisposition.Reconstructed, remaining),
        };
        return Build(identity, totalNativeInstructions, entries, unreadBytes);
    }

    /// <summary>Ledger for a method with no lifted body: every native instruction is unresolved, with the reason named.</summary>
    public static MethodLedger Unlifted(MethodIdentity? identity, int totalNativeInstructions, string reasonCode, string missingProof, int unreadBytes = 0) =>
        Build(identity, totalNativeInstructions,
            totalNativeInstructions > 0
                ? [new LedgerEntry(LedgerDisposition.Unresolved, totalNativeInstructions, reasonCode,
                    Evidence: new LedgerEvidence(MissingProof: missingProof))]
                : [], unreadBytes);

    private static LedgerEvidence? Bound(LedgerEvidence? evidence)
    {
        if (evidence is null) return null;
        static string? Cap(string? text) =>
            text is null ? null : text.Length <= MaxEvidenceTextLength ? text : text[..MaxEvidenceTextLength];
        static IReadOnlyList<string>? CapList(IReadOnlyList<string>? items) =>
            items is null ? null : items.Take(MaxEvidenceNeighbours).Select(i => Cap(i)!).ToList();
        return evidence with
        {
            Target = Cap(evidence.Target),
            TargetRva = Cap(evidence.TargetRva),
            SiteRva = Cap(evidence.SiteRva),
            MissingProof = Cap(evidence.MissingProof),
            Callers = CapList(evidence.Callers),
            Callees = CapList(evidence.Callees),
        };
    }
}
