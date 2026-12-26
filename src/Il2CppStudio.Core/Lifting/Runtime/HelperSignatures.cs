using System.Text;
using System.Text.Json;
using System.Text.Json.Nodes;
using Iced.Intel;
using Il2CppStudio.Core.Disassembly;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>One helper signature: a normalized instruction-token pattern for one role.</summary>
public sealed record HelperSignatureEntry(
    RuntimeHelperKind Role,
    string UnityVersion,
    string Architecture,
    string Pattern,
    string Source)
{
    /// <summary>
    /// Relaxed pattern (register identity and internal branch offsets dropped)
    /// for the second matching tier; null in v1 libraries. The relaxed tier
    /// only identifies when exactly one role matches it, and external-branch
    /// evidence tokens (proven callee role / callee fingerprint) stay exact.
    /// </summary>
    public string? RelaxedPattern { get; init; }
}

/// <summary>Outcome of matching a body against a signature library.</summary>
public enum HelperSignatureMatchStatus
{
    /// <summary>Exactly one role matched.</summary>
    Matched,
    /// <summary>Two or more distinct roles matched; identity declined.</summary>
    Ambiguous,
    /// <summary>No entry matched.</summary>
    NoMatch,
}

public sealed record HelperSignatureMatch(
    HelperSignatureMatchStatus Status,
    RuntimeHelperKind Role,
    IReadOnlyList<RuntimeHelperKind> Candidates);

/// <summary>
/// Result of generating a signature library from helpers whose identity was already
/// proven by role discovery / export anchors / metadata in the user's own binary.
/// Held-out targets (deterministic split by target address) are excluded from the
/// entries and used only to validate: how many of them the library re-identifies
/// correctly, declines as ambiguous, misses, or (the failure that must stay zero)
/// identifies as the wrong role.
/// </summary>
public sealed record HelperSignatureGeneration(
    HelperSignatureLibrary Library,
    int ProvenTargets,
    int Entries,
    int HeldOutTargets,
    int HeldOutMatchedCorrect,
    int HeldOutAmbiguous,
    int HeldOutNoMatch,
    int HeldOutWrongRole,
    int SkippedEmptyOrTruncated,
    IReadOnlyList<string> HeldOutWrongRolePairs);

/// <summary>How a loaded library keys against the binary being analysed.</summary>
public sealed record HelperSignatureLibraryStatus(
    int Entries,
    IReadOnlyList<string> UnityVersions,
    IReadOnlyList<string> Architectures,
    string? RequestedUnityVersion,
    string? RequestedArchitecture,
    int ExactKeyEntries,
    string? ClosestUnityVersion,
    bool UsingClosestFallback)
{
    public string Describe() =>
        Entries == 0
            ? "signature library: empty (no entries); role discovery only"
            : $"signature library: {Entries} entr{(Entries == 1 ? "y" : "ies")} " +
              $"for Unity [{string.Join(", ", UnityVersions)}] arch [{string.Join(", ", Architectures)}]; " +
              (ExactKeyEntries > 0
                  ? $"{ExactKeyEntries} match this binary's Unity {RequestedUnityVersion ?? "?"} / {RequestedArchitecture ?? "?"} exactly"
                  : $"none match this binary's Unity {RequestedUnityVersion ?? "?"} / {RequestedArchitecture ?? "?"} exactly" +
                    (ClosestUnityVersion is not null
                        ? $"; closest library version is {ClosestUnityVersion} and is NOT applied silently " +
                          "(pass --signatures-closest to use it as an explicit fallback)"
                        : "; no closest version available")) +
              (UsingClosestFallback ? "; closest-version fallback explicitly enabled" : "");
}

/// <summary>
/// Own-format runtime-helper signature library.
///
/// A signature is the normalized instruction-token sequence of a helper body:
/// instruction codes and operand kinds/registers are exact, while addresses
/// that legitimately differ between builds (external branch targets,
/// RIP-relative data, address-sized immediates) are wildcards. Internal branch
/// offsets stay exact, so control-flow shape is part of the identity. An external
/// branch to a target whose role is already proven encodes that role, so two
/// helpers that differ only in which proven helper they call do not collide.
/// Trap/alignment padding (<c>int3</c>/<c>nop</c>) is not body identity.
///
/// Signatures are generated only from bodies whose identity is already proven
/// (<see cref="GenerateFromProven"/>: role discovery, export anchors, metadata —
/// the user's own analysis of a binary they supplied); no third-party signature
/// data is bundled, imported, or converted, and generated files are the user's
/// local data, keyed by Unity version and architecture. Matching declines on
/// ambiguity: two distinct roles matching one body is a decline, never a guess,
/// mirroring helper-discovery margins.
/// </summary>
public sealed class HelperSignatureLibrary(IReadOnlyList<HelperSignatureEntry> entries)
{
    public const string FormatName = "il2cppstudio-helper-signatures";
    public const int FormatVersion = 2;

    /// <summary>
    /// Minimum pattern specificity: bodies shorter than this with no external
    /// evidence token (proven callee role or callee fingerprint) are generic
    /// stubs (`ret`, bare tail jump) that many roles share, so they decline
    /// instead of identifying. The relaxed tier needs a longer body still.
    /// </summary>
    internal const int MinExactInstructions = 3;
    internal const int MinRelaxedInstructions = 8;

    /// <summary>Provenance stamped on entries generated from role-proven helpers.</summary>
    public const string ProvenSource = "proven-by-role-discovery";

    public IReadOnlyList<HelperSignatureEntry> Entries => entries;

    /// <summary>Normalize a decoded body into the signature token pattern.</summary>
    public static string NormalizePattern(IReadOnlyList<Instruction> instructions) =>
        NormalizePattern(instructions, null);

    /// <summary>
    /// Normalize with a callee-role resolver: an external branch/call to a target
    /// whose role is proven encodes <c>C&lt;Role&gt;</c> instead of the address
    /// wildcard, discriminating helpers that differ only in their proven callee.
    /// </summary>
    public static string NormalizePattern(
        IReadOnlyList<Instruction> instructions,
        Func<ulong, RuntimeHelperKind>? calleeRole) =>
        NormalizePattern(instructions, calleeRole, null, relaxed: false);

    /// <summary>
    /// Normalize with callee evidence: a proven callee role encodes
    /// <c>C&lt;Role&gt;</c>; otherwise a callee body fingerprint (see
    /// <see cref="CalleeFingerprint"/>) encodes <c>F&lt;hash&gt;</c>, so two
    /// helpers whose bodies are identical except for which function they tail
    /// into do not collide on the address wildcard. Without either, the
    /// wildcard <c>X</c> stays and such a pattern simply does not discriminate.
    /// The relaxed form drops register identity and internal branch offsets
    /// (allocation/encoding differences between builds) while keeping opcode,
    /// operand kinds, immediates, memory shape and external evidence exact.
    /// </summary>
    public static string NormalizePattern(
        IReadOnlyList<Instruction> instructions,
        Func<ulong, RuntimeHelperKind>? calleeRole,
        Func<ulong, string?>? calleeFingerprint,
        bool relaxed = false)
    {
        if (instructions.Count == 0) return "";
        var start = instructions[0].IP;
        // Effective end excludes trailing trap/alignment padding, so a branch
        // past the last real instruction classifies the same whether or not
        // the decoder included the padding that follows the body.
        var end = start;
        foreach (var ins in instructions)
            if (ins.Mnemonic is not (Mnemonic.Int3 or Mnemonic.Nop))
                end = ins.IP + (ulong)ins.Length;
        var sb = new StringBuilder(instructions.Count * 16);
        foreach (var ins in instructions)
        {
            if (ins.Mnemonic is Mnemonic.Int3 or Mnemonic.Nop) continue;   // padding is not body identity
            sb.Append((int)ins.Code).Append(':');
            for (var op = 0; op < ins.OpCount; op++)
            {
                switch (ins.GetOpKind(op))
                {
                    case OpKind.Register:
                        if (relaxed) sb.Append('r');
                        else sb.Append('r').Append((int)ins.GetOpRegister(op));
                        break;
                    case OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64:
                        var target = ins.NearBranchTarget;
                        if (target >= start && target < end)
                            sb.Append(relaxed ? "L" : $"L{target - start:X}");
                        else if (calleeRole?.Invoke(target) is { } role && role != RuntimeHelperKind.Unknown)
                            sb.Append('C').Append(role);
                        else if (calleeFingerprint?.Invoke(target) is { Length: > 0 } fingerprint)
                            sb.Append('F').Append(fingerprint);
                        else
                            sb.Append('X');
                        break;
                    case OpKind.Memory when ins.IsIPRelativeMemoryOperand:
                        sb.Append("Mrip");
                        break;
                    case OpKind.Memory:
                        if (relaxed)
                            sb.Append($"m{ins.MemoryIndexScale},")
                              .Append(ins.MemoryDisplacement64 > 0x10000 ? "X" : ins.MemoryDisplacement64.ToString("X"))
                              .Append($",{(int)ins.MemorySize}");
                        else
                            sb.Append($"m{(int)ins.MemoryBase},{(int)ins.MemoryIndex},{ins.MemoryIndexScale},")
                              .Append(ins.MemoryDisplacement64 > 0x10000 ? "X" : ins.MemoryDisplacement64.ToString("X"))
                              .Append($",{(int)ins.MemorySize}");
                        break;
                    case OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32 or OpKind.Immediate64
                        or OpKind.Immediate8_2nd or OpKind.Immediate8to16 or OpKind.Immediate8to32
                        or OpKind.Immediate8to64 or OpKind.Immediate32to64:
                        var imm = ins.GetImmediate(op);
                        sb.Append(imm > 0x10000 ? "iX" : $"i{imm:X}");
                        break;
                    default:
                        sb.Append('k').Append((int)ins.GetOpKind(op));
                        break;
                }
                sb.Append(',');
            }
            sb.Append(';');
        }
        return sb.ToString();
    }

    /// <summary>
    /// Fingerprint of a callee body: truncated SHA-256 of its normalized
    /// pattern (external branches inside the callee stay wildcards — one level
    /// only, no recursion). Null when the callee does not decode cleanly, in
    /// which case the wildcard stays and the pattern does not discriminate.
    /// </summary>
    public static string? CalleeFingerprint(X64Disassembler disassembler, ulong va)
    {
        var fn = disassembler.Disassemble(va, 0x4000);
        if (fn.StartVa != va || fn.Truncated || fn.Instructions.Count == 0) return null;
        var pattern = NormalizePattern(fn.Instructions, null);
        if (pattern.Length == 0) return null;
        var hash = System.Security.Cryptography.SHA256.HashData(Encoding.UTF8.GetBytes(pattern));
        return Convert.ToHexString(hash.AsSpan(0, 8)).ToLowerInvariant();
    }

    /// <summary>Cached callee-fingerprint resolver over a disassembler.</summary>
    public static Func<ulong, string?> FingerprintResolver(X64Disassembler disassembler)
    {
        var cache = new Dictionary<ulong, string?>();
        return va =>
        {
            if (!cache.TryGetValue(va, out var fingerprint))
                cache[va] = fingerprint = CalleeFingerprint(disassembler, va);
            return fingerprint;
        };
    }

    /// <summary>
    /// Generate one entry from a body of a build the user owns. The caller names
    /// the role from their own build knowledge; generation never infers identity
    /// from a target binary.
    /// </summary>
    public static HelperSignatureEntry Generate(
        RuntimeHelperKind role, IReadOnlyList<Instruction> body,
        string unityVersion, string architecture, string source) =>
        new(role, unityVersion, architecture, NormalizePattern(body), source)
        {
            RelaxedPattern = NormalizePattern(body, null, null, relaxed: true),
        };

    /// <summary>
    /// Generate a version/architecture-keyed library from every target in
    /// <paramref name="map"/> whose identity role discovery already proved.
    /// With <paramref name="holdoutModulus"/> &gt; 1, a deterministic split by
    /// target address (splitmix64 of the VA modulo the modulus) holds out one
    /// residue class from generation and validates the library against it, so
    /// the reported recall is measured on targets the library never saw.
    /// Duplicate (role, pattern) entries collapse; ambiguous patterns (the same
    /// pattern proven for two roles) are kept, so matching declines on them
    /// instead of the generator silently picking a winner. Bodies that decode
    /// empty or truncated are skipped and counted, never signed partially.
    /// </summary>
    public static HelperSignatureGeneration GenerateFromProven(
        RuntimeHelperMap map,
        X64Disassembler disassembler,
        string unityVersion,
        string architecture,
        int holdoutModulus = 0)
    {
        var proven = map.Helpers
            .Where(h => h.Kind != RuntimeHelperKind.Unknown)
            .OrderBy(h => h.Va)
            .ToList();
        var entries = new List<HelperSignatureEntry>();
        var seen = new HashSet<(RuntimeHelperKind, string)>();
        var heldOut = new List<(ulong Va, RuntimeHelperKind Role, IReadOnlyList<Instruction> Body)>();
        var fingerprints = FingerprintResolver(disassembler);
        var skipped = 0;
        foreach (var helper in proven)
        {
            var fn = disassembler.Disassemble(helper.Va, 0x4000);
            if (fn.StartVa != helper.Va || fn.Truncated || fn.Instructions.Count == 0)
            {
                skipped++;
                continue;
            }
            if (holdoutModulus > 1 && IsHeldOut(helper.Va, holdoutModulus))
            {
                heldOut.Add((helper.Va, helper.Kind, fn.Instructions));
                continue;
            }
            var pattern = NormalizePattern(fn.Instructions, map.KindOf, fingerprints);
            if (pattern.Length == 0)
            {
                skipped++;
                continue;
            }
            if (seen.Add((helper.Kind, pattern)))
                entries.Add(new HelperSignatureEntry(
                    helper.Kind, unityVersion, architecture, pattern, ProvenSource)
                {
                    RelaxedPattern = NormalizePattern(
                        fn.Instructions, map.KindOf, fingerprints, relaxed: true),
                });
        }
        entries.Sort(static (a, b) =>
        {
            var byRole = ((int)a.Role).CompareTo((int)b.Role);
            return byRole != 0 ? byRole : string.CompareOrdinal(a.Pattern, b.Pattern);
        });
        var library = new HelperSignatureLibrary(entries);
        var correct = 0;
        var ambiguous = 0;
        var noMatch = 0;
        var wrong = 0;
        var wrongPairs = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var (_, role, body) in heldOut)
        {
            var match = library.Match(body, unityVersion, architecture, map.KindOf, fingerprints);
            switch (match.Status)
            {
                case HelperSignatureMatchStatus.Matched when match.Role == role: correct++; break;
                case HelperSignatureMatchStatus.Matched:
                    wrong++;
                    var pair = $"{role}->{match.Role}";
                    wrongPairs[pair] = wrongPairs.GetValueOrDefault(pair) + 1;
                    break;
                case HelperSignatureMatchStatus.Ambiguous: ambiguous++; break;
                default: noMatch++; break;
            }
        }
        return new HelperSignatureGeneration(
            library, proven.Count, entries.Count, heldOut.Count,
            correct, ambiguous, noMatch, wrong, skipped,
            wrongPairs.OrderByDescending(kv => kv.Value).ThenBy(kv => kv.Key, StringComparer.Ordinal)
                .Select(kv => $"{kv.Key} x{kv.Value}").ToList());
    }

    /// <summary>Deterministic holdout split by target: splitmix64(VA) mod modulus == 0.</summary>
    public static bool IsHeldOut(ulong va, int holdoutModulus)
    {
        if (holdoutModulus <= 1) return false;
        var z = va + 0x9E3779B97F4A7C15UL;
        z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
        z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
        z ^= z >> 31;
        return z % (ulong)holdoutModulus == 0;
    }

    /// <summary>Match a body; ambiguity across distinct roles declines.</summary>
    public HelperSignatureMatch Match(IReadOnlyList<Instruction> body, string? unityVersion = null, string? architecture = null) =>
        Match(body, unityVersion, architecture, null);

    /// <summary>Match with callee-role encoding, mirroring generation.</summary>
    public HelperSignatureMatch Match(
        IReadOnlyList<Instruction> body,
        string? unityVersion,
        string? architecture,
        Func<ulong, RuntimeHelperKind>? calleeRole) =>
        Match(body, unityVersion, architecture, calleeRole, null);

    /// <summary>
    /// Match with callee evidence, mirroring generation. Two tiers: the exact
    /// pattern first; if it matches nothing, the relaxed pattern (register
    /// identity / internal branch offsets dropped) may identify only when
    /// exactly one role matches it. Ambiguity at either tier declines.
    /// Patterns below the specificity floor decline at both tiers: a generic
    /// stub shape is not identity evidence.
    /// </summary>
    public HelperSignatureMatch Match(
        IReadOnlyList<Instruction> body,
        string? unityVersion,
        string? architecture,
        Func<ulong, RuntimeHelperKind>? calleeRole,
        Func<ulong, string?>? calleeFingerprint)
    {
        var pattern = NormalizePattern(body, calleeRole, calleeFingerprint);
        if (pattern.Length == 0)
            return NoMatch();
        var instructions = pattern.Count(c => c == ';');
        // Evidence tokens start an operand (after ':' or ','); a bare 'C'/'F'
        // elsewhere is hex in an immediate/displacement, not evidence.
        var hasEvidence = HasOperandToken(pattern, "C") || HasOperandToken(pattern, "F");
        if (instructions < MinExactInstructions && !hasEvidence)
            return NoMatch();
        var exact = RolesMatching(e => e.Pattern == pattern, unityVersion, architecture);
        if (exact.Count > 0) return Verdict(exact);
        if (instructions < MinRelaxedInstructions)
            return NoMatch();
        var relaxed = NormalizePattern(body, calleeRole, calleeFingerprint, relaxed: true);
        var relaxedRoles = RolesMatching(
            e => e.RelaxedPattern is not null && e.RelaxedPattern == relaxed,
            unityVersion, architecture);
        return Verdict(relaxedRoles);

        HelperSignatureMatch NoMatch() => new(
            HelperSignatureMatchStatus.NoMatch, RuntimeHelperKind.Unknown, []);
        HelperSignatureMatch Verdict(List<RuntimeHelperKind> roles)
        {
            // ThrowHelper and IfaceSlotTailCall bodies can be shape-identical
            // (same normalized pattern, no distinguishing direct-call evidence):
            // held-out validation produced exactly that wrong-role match.
            // Without a proven-callee token naming the role itself, decline as
            // ambiguous rather than guess between the confusable pair. A callee
            // fingerprint does not discriminate here: both roles can tail into
            // the same callee, and held-out validation produced exactly that
            // wrong-role match with fingerprint evidence present.
            if (roles.Count == 1
                && roles[0] is RuntimeHelperKind.ThrowHelper or RuntimeHelperKind.IfaceSlotTailCall
                && !HasOperandToken(pattern, $"C{roles[0]}"))
            {
                return new HelperSignatureMatch(
                    HelperSignatureMatchStatus.Ambiguous, RuntimeHelperKind.Unknown,
                    [RuntimeHelperKind.ThrowHelper, RuntimeHelperKind.IfaceSlotTailCall]);
            }
            return roles.Count switch
            {
                0 => new HelperSignatureMatch(HelperSignatureMatchStatus.NoMatch, RuntimeHelperKind.Unknown, roles),
                1 => new HelperSignatureMatch(HelperSignatureMatchStatus.Matched, roles[0], roles),
                _ => new HelperSignatureMatch(HelperSignatureMatchStatus.Ambiguous, RuntimeHelperKind.Unknown, roles),
            };
        }
    }

    /// <summary>True when an operand token in a normalized pattern starts with <paramref name="token"/>.</summary>
    private static bool HasOperandToken(string pattern, string token) =>
        pattern.Contains($":{token}", StringComparison.Ordinal)
        || pattern.Contains($",{token}", StringComparison.Ordinal);

    private List<RuntimeHelperKind> RolesMatching(
        Func<HelperSignatureEntry, bool> patternMatches,
        string? unityVersion, string? architecture) =>
        entries
            .Where(e => patternMatches(e)
                && (unityVersion is null || e.UnityVersion == unityVersion)
                && (architecture is null || e.Architecture == architecture))
            .Select(e => e.Role)
            .Distinct()
            .OrderBy(r => (int)r)
            .ToList();

    /// <summary>
    /// Keying status against a binary: exact Unity/architecture entries, and the
    /// closest library Unity version when none match exactly. The closest
    /// version is reported, never applied silently; callers opt in explicitly.
    /// </summary>
    public HelperSignatureLibraryStatus StatusFor(
        string? unityVersion, string? architecture, bool usingClosestFallback = false)
    {
        var versions = entries.Select(e => e.UnityVersion)
            .Distinct(StringComparer.Ordinal).OrderBy(v => v, StringComparer.Ordinal).ToList();
        var architectures = entries.Select(e => e.Architecture)
            .Distinct(StringComparer.Ordinal).OrderBy(a => a, StringComparer.Ordinal).ToList();
        var exact = entries.Count(e =>
            (unityVersion is null || e.UnityVersion == unityVersion)
            && (architecture is null || e.Architecture == architecture));
        string? closest = null;
        if (exact == 0 && unityVersion is not null && versions.Count > 0)
            closest = versions
                .OrderBy(v => VersionDistance(v, unityVersion))
                .ThenBy(v => v, StringComparer.Ordinal)
                .First();
        return new HelperSignatureLibraryStatus(
            entries.Count, versions, architectures, unityVersion, architecture,
            exact, closest, usingClosestFallback);
    }

    /// <summary>
    /// Numeric distance between Unity version strings ("6000.0.58f2"): component-wise
    /// absolute difference, major components weighted most. Unparseable versions
    /// sort last (distance <see cref="long.MaxValue"/>), never crash the report.
    /// </summary>
    public static long VersionDistance(string a, string b)
    {
        var pa = ParseVersionParts(a);
        var pb = ParseVersionParts(b);
        if (pa is null || pb is null) return long.MaxValue;
        long distance = 0;
        for (var i = 0; i < Math.Max(pa.Length, pb.Length); i++)
        {
            var da = i < pa.Length ? pa[i] : 0;
            var db = i < pb.Length ? pb[i] : 0;
            distance += Math.Abs((long)da - db) << (8 * Math.Max(0, 3 - i));
        }
        return distance;
    }

    private static int[]? ParseVersionParts(string version)
    {
        var parts = new List<int>();
        var current = -1;
        foreach (var ch in version)
        {
            if (char.IsAsciiDigit(ch))
                current = (current < 0 ? 0 : current * 10) + (ch - '0');
            else if (current >= 0)
            {
                parts.Add(current);
                current = -1;
            }
        }
        if (current >= 0) parts.Add(current);
        return parts.Count == 0 ? null : [.. parts];
    }

    public string Serialize()
    {
        var payload = new JsonObject
        {
            ["format"] = FormatName,
            ["version"] = FormatVersion,
            ["entries"] = new JsonArray(entries.Select(e => (JsonNode)new JsonObject
            {
                ["role"] = e.Role.ToString(),
                ["unityVersion"] = e.UnityVersion,
                ["architecture"] = e.Architecture,
                ["pattern"] = e.Pattern,
                ["relaxedPattern"] = e.RelaxedPattern,
                ["source"] = e.Source,
            }).ToArray()),
        };
        return payload.ToJsonString(new JsonSerializerOptions { WriteIndented = true });
    }

    /// <summary>Parse a library; malformed or foreign-format input declines to null.</summary>
    public static HelperSignatureLibrary? Parse(string json)
    {
        try
        {
            using var doc = JsonDocument.Parse(json);
            var root = doc.RootElement;
            if (root.GetProperty("format").GetString() != FormatName
                || root.GetProperty("version").GetInt32() is not (1 or FormatVersion))
                return null;
            var entries = new List<HelperSignatureEntry>();
            foreach (var e in root.GetProperty("entries").EnumerateArray())
            {
                if (!Enum.TryParse<RuntimeHelperKind>(e.GetProperty("role").GetString(), out var role)
                    || role == RuntimeHelperKind.Unknown)
                    return null;
                entries.Add(new HelperSignatureEntry(
                    role,
                    e.GetProperty("unityVersion").GetString() ?? "",
                    e.GetProperty("architecture").GetString() ?? "",
                    e.GetProperty("pattern").GetString() ?? "",
                    e.GetProperty("source").GetString() ?? "")
                {
                    RelaxedPattern = e.TryGetProperty("relaxedPattern", out var relaxed)
                        ? relaxed.GetString()
                        : null,
                });
            }
            return new HelperSignatureLibrary(entries);
        }
        catch
        {
            return null;
        }
    }
}
