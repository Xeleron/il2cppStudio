using System.Security.Cryptography;
using System.Text;

namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// One bounded, self-contained evidence card for a method that still carries residue:
/// identity, category, reason codes, intrinsic total, ledger accounting and the first
/// unresolved evidence packages (capped). Cards are the unit a reviewer works
/// from — everything needed to judge the residue without opening the whole census bundle.
/// </summary>
public sealed record EvidenceCard(
    string Id,
    string Assembly,
    string Type,
    string Method,
    string Signature,
    string? Token,
    string? Rva,
    string Category,
    IReadOnlyList<string> ReasonCodes,
    int IntrinsicTotal,
    int NativeInstructions,
    int UnresolvedInstructions,
    int UnaccountedInstructions,
    IReadOnlyList<LedgerEvidence> Unresolved);

/// <summary>Extracts evidence cards from a census bundle. Deterministic and bounded.</summary>
public static class EvidenceCards
{
    /// <summary>Hard cap on cards per extraction, whatever the caller asks for.</summary>
    public const int MaxCards = 500;

    /// <summary>Hard cap on unresolved evidence packages per card.</summary>
    public const int MaxUnresolvedPerCard = 8;

    /// <summary>
    /// Cards for methods in the given categories (default: partial, marker-only, stub,
    /// empty-silent — the residue-bearing ones), in census order, capped at
    /// <paramref name="limit"/> (itself capped at <see cref="MaxCards"/>).
    /// </summary>
    public static IReadOnlyList<EvidenceCard> FromCensus(
        CensusReport census, int limit = 100, IReadOnlyCollection<CensusCategory>? categories = null)
    {
        ArgumentNullException.ThrowIfNull(census);
        var wanted = categories is { Count: > 0 }
            ? new HashSet<CensusCategory>(categories)
            : [CensusCategory.Partial, CensusCategory.MarkerOnly, CensusCategory.Stub, CensusCategory.EmptySilent];
        var cap = Math.Clamp(limit, 0, MaxCards);
        var cards = new List<EvidenceCard>();
        foreach (var asm in census.Assemblies)
        {
            foreach (var method in asm.Methods)
            {
                if (cards.Count >= cap) return cards;
                if (!wanted.Contains(method.Category)) continue;
                cards.Add(FromMethod(asm.Name, method));
            }
        }
        return cards;
    }

    public static EvidenceCard FromMethod(string assembly, CensusMethod method)
    {
        var unresolved = method.Ledger.Entries
            .Where(e => e.Disposition == LedgerDisposition.Unresolved && e.Evidence is not null)
            .Select(e => e.Evidence!)
            .Take(MaxUnresolvedPerCard)
            .ToList();
        return new EvidenceCard(
            CardId(assembly, method),
            assembly,
            method.Identity.Type,
            method.Identity.Method,
            method.Identity.Signature,
            method.Identity.Token,
            method.Identity.Rva,
            CensusReport.CategoryName(method.Category),
            method.ReasonCodes,
            method.IntrinsicTotal,
            method.Ledger.TotalNativeInstructions,
            method.Ledger.CountOf(LedgerDisposition.Unresolved),
            method.Ledger.Unaccounted,
            unresolved);
    }

    /// <summary>Stable card id: first 16 hex chars of SHA-256 over the method identity.</summary>
    public static string CardId(string assembly, CensusMethod method)
    {
        var key = string.Join("|", assembly, method.Identity.Type, method.Identity.Signature,
            method.Identity.Token ?? "", method.Identity.Rva ?? "");
        return Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(key)))[..16].ToLowerInvariant();
    }

    /// <summary>Bounded Markdown rendering of a card set (one section per card).</summary>
    public static string ToMarkdown(IReadOnlyList<EvidenceCard> cards)
    {
        var sb = new StringBuilder();
        sb.AppendLine(FormattableString.Invariant($"# Evidence cards ({cards.Count})"));
        foreach (var card in cards)
        {
            sb.AppendLine();
            sb.AppendLine($"## {card.Id} — {card.Category} — {card.Type}::{card.Signature}");
            sb.AppendLine(FormattableString.Invariant(
                $"- assembly: {card.Assembly}; token: {card.Token ?? "-"}; RVA: {card.Rva ?? "-"}"));
            sb.AppendLine($"- reasons: {(card.ReasonCodes.Count == 0 ? "-" : string.Join(", ", card.ReasonCodes))}");
            sb.AppendLine(FormattableString.Invariant(
                $"- intrinsics: {card.IntrinsicTotal}; native instructions: {card.NativeInstructions} (unresolved {card.UnresolvedInstructions}, unaccounted {card.UnaccountedInstructions})"));
            foreach (var evidence in card.Unresolved)
            {
                sb.AppendLine($"- unresolved: target {evidence.Target ?? "-"} at {evidence.SiteRva ?? "-"}; " +
                              $"missing proof: {evidence.MissingProof ?? "-"}");
                if (evidence.Callers is { Count: > 0 })
                    sb.AppendLine($"  - callers: {string.Join(", ", evidence.Callers)}");
                if (evidence.Callees is { Count: > 0 })
                    sb.AppendLine($"  - callees: {string.Join(", ", evidence.Callees)}");
            }
        }
        return sb.ToString();
    }
}
