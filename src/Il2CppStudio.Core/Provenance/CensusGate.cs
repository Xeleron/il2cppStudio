using System.Security.Cryptography;
using System.Text;
using System.Text.Json;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Provenance;

/// <summary>
/// Checked-in ratchet baseline for the synthetic corpus census: counts by category, intrinsic
/// kind, reason code and ledger disposition. The gate fails when any count exceeds the
/// baseline; counts may only move down without a deliberate baseline update.
/// </summary>
public sealed record CensusBaseline(
    int SchemaVersion,
    IReadOnlyDictionary<string, int> CategoryCounts,
    IReadOnlyDictionary<string, int> IntrinsicCounts,
    IReadOnlyDictionary<string, int> ReasonCounts,
    IReadOnlyDictionary<string, int> LedgerCounts)
{
    public const int CurrentSchemaVersion = 1;

    public static CensusBaseline FromReport(CensusReport report) => new(
        CurrentSchemaVersion,
        CensusClassifier.SortedCounts(report.CategoryCounts),
        CensusClassifier.SortedCounts(report.IntrinsicCounts),
        CensusClassifier.SortedCounts(report.ReasonCounts),
        LedgerCountsOf(report));

    public static IReadOnlyDictionary<string, int> LedgerCountsOf(CensusReport report) =>
        CensusClassifier.SortedCounts(new Dictionary<string, int>(StringComparer.Ordinal)
        {
            ["reconstructed"] = report.Ledger.Reconstructed,
            ["boilerplate-elided"] = report.Ledger.BoilerplateElided,
            ["inlined-callee"] = report.Ledger.InlinedCallee,
            ["unresolved"] = report.Ledger.Unresolved,
            ["unaccounted"] = report.Ledger.Unaccounted,
        });
}

/// <summary>Outcome of one gate run: census ratchet, compile check and determinism double-run.</summary>
public sealed record CensusGateResult(
    bool Passed,
    IReadOnlyList<string> Violations,
    CensusReport Report,
    CompileGateResult Compile,
    bool Deterministic,
    string BundleSha256)
{
    /// <summary>Fallback methods (stub + marker-only + empty-silent): strict accounting, reported not hidden.</summary>
    public int FallbackMethods =>
        Report.CategoryCounts.GetValueOrDefault("stub")
        + Report.CategoryCounts.GetValueOrDefault("marker-only")
        + Report.CategoryCounts.GetValueOrDefault("empty-silent");

    public string SummaryText()
    {
        var sb = new StringBuilder();
        sb.Append(Report.SummaryText());
        sb.AppendLine(FormattableString.Invariant(
            $"Compile gate: {(Compile.CompilerAvailable ? $"{Compile.SyntaxErrors} syntax error(s), {Compile.BindingErrors} binding error(s)" : "compiler unavailable")}"));
        sb.AppendLine(FormattableString.Invariant(
            $"Strict accounting: {FallbackMethods} fallback method(s), {Report.IntrinsicCounts.Values.Sum()} intrinsic call(s), {Report.Ledger.Unresolved} unresolved + {Report.Ledger.Unaccounted} unaccounted instruction(s)"));
        sb.AppendLine(FormattableString.Invariant(
            $"Determinism: {(Deterministic ? "double-run byte-identical" : "DRIFT")} (bundle sha256 {BundleSha256})"));
        sb.AppendLine(Passed ? "Census gate: PASS" : "Census gate: FAIL");
        foreach (var violation in Violations)
            sb.AppendLine($"  violation: {violation}");
        foreach (var diagnostic in Compile.Diagnostics)
            sb.AppendLine($"  compile: {diagnostic}");
        if (Compile.Note is not null)
            sb.AppendLine($"  compile note: {Compile.Note}");
        return sb.ToString();
    }
}

/// <summary>
/// The gate over the synthetic corpus: census ratchet against the checked-in
/// baseline, compile check with syntax/binding separation, and a determinism double-run
/// (corpus generation twice, byte-compare of the census bundle).
/// </summary>
public static class CensusGate
{
    /// <summary>Ratchet comparison only: every count must be at or below baseline.</summary>
    public static IReadOnlyList<string> Compare(CensusReport report, CensusBaseline baseline)
    {
        var violations = new List<string>();
        void Ratchet(string section, IReadOnlyDictionary<string, int> actual, IReadOnlyDictionary<string, int> allowed)
        {
            foreach (var (key, value) in actual.OrderBy(kv => kv.Key, StringComparer.Ordinal))
            {
                var limit = allowed.GetValueOrDefault(key);
                if (value > limit)
                    violations.Add($"{section}.{key} = {value} exceeds baseline {limit}");
            }
        }
        Ratchet("category", report.CategoryCounts, baseline.CategoryCounts);
        Ratchet("intrinsic", report.IntrinsicCounts, baseline.IntrinsicCounts);
        Ratchet("reason", report.ReasonCounts, baseline.ReasonCounts);
        Ratchet("ledger", CensusBaseline.LedgerCountsOf(report), baseline.LedgerCounts);
        return violations;
    }

    /// <summary>
    /// Serializes the determinism bundle: the census content with process-environment
    /// provenance (<see cref="CensusReport.NonDefaultSwitches"/> and
    /// <see cref="CensusReport.BuildIdentity"/>) excluded. The switches
    /// describe the process that ran the census, not the corpus, so they must not drift
    /// the double-run bytes or the bundle hash when a switch is toggled between the two
    /// generations. They stay on the report itself: the summary names them, and the
    /// exported census.json (serialized from the report directly) keeps them.
    /// </summary>
    public static string BundleJson(CensusReport report) =>
        JsonSerializer.Serialize(
            report with { NonDefaultSwitches = [], BuildIdentity = "" },
            WorkspaceSerializer.JsonContext.CensusReport);

    /// <summary>Runs the full gate over the synthetic corpus.</summary>
    public static CensusGateResult Run(CensusBaseline baseline)
    {
        var report = SyntheticCorpus.BuildReport();
        var first = BundleJson(report);
        var second = BundleJson(SyntheticCorpus.BuildReport());
        var deterministic = string.Equals(first, second, StringComparison.Ordinal);
        var hash = Convert.ToHexString(SHA256.HashData(Encoding.UTF8.GetBytes(first))).ToLowerInvariant();

        var violations = Compare(report, baseline).ToList();
        if (!deterministic)
            violations.Add("determinism: census bundle differs between two corpus generations");
        var compile = CompileGate.Check(SyntheticCorpus.Sources);
        if (!compile.CompilerAvailable)
            violations.Add($"compile: {compile.Note}");
        else
        {
            if (compile.SyntaxErrors > 0)
                violations.Add($"compile: {compile.SyntaxErrors} syntax error(s) in corpus output");
            if (compile.BindingErrors > 0)
                violations.Add($"compile: {compile.BindingErrors} binding error(s) in corpus output");
        }
        return new CensusGateResult(violations.Count == 0, violations, report, compile, deterministic, hash);
    }

    /// <summary>Reads a baseline file (JSON, as written by <see cref="WriteBaseline"/>).</summary>
    public static CensusBaseline ReadBaseline(string path) =>
        JsonSerializer.Deserialize(File.ReadAllText(path), WorkspaceSerializer.JsonContext.CensusBaseline)
        ?? throw new InvalidOperationException($"baseline file '{path}' did not contain a census baseline");

    /// <summary>Writes a baseline file deterministically (sorted keys, trailing newline).</summary>
    public static void WriteBaseline(string path, CensusBaseline baseline)
    {
        var json = JsonSerializer.Serialize(baseline, WorkspaceSerializer.JsonContext.CensusBaseline);
        File.WriteAllText(path, json + "\n");
    }
}
