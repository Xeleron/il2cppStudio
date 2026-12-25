using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Accuracy;

/// <summary>
/// Per-method comparison. <see cref="OpcodeSequence"/> is opcode-shape similarity only (operands ignored);
/// <see cref="OperandSequence"/> also compares call/field targets, constants, string literals and branch
/// targets; <see cref="Score"/> is the headline operand- and intrinsic-aware score (see
/// <see cref="CilAccuracyScorer"/>). <see cref="IntrinsicDensity"/> is intrinsic calls as a percentage of
/// lifted instructions. All rates are percentages.
/// </summary>
public sealed record MethodAccuracy(
    string Method, bool Lifted, int GroundTruthInstructions, int LiftedInstructions,
    double OpcodeSequence, double StackDelta, double ControlFlow, int GroundTruthMaxStack, int LiftedMaxStack,
    double OperandSequence = 0, double Score = 0, int IntrinsicCount = 0, double IntrinsicDensity = 0,
    bool ComparisonTruncated = false);

/// <summary>
/// Per-assembly comparison. <see cref="Measured"/> is false when no usable ground truth exists for the
/// assembly: it is then reported as unmeasured, its lifted method bodies
/// (<see cref="UnmeasuredMethods"/>) score 0 in the strict rates, and it is never silently dropped.
/// Intrinsic counts cover every lifted body in the assembly, matched or not.
/// </summary>
public sealed record AssemblyAccuracy(
    string Assembly, int GroundTruthMethods, int MatchedMethods, int LiftedMethods,
    double OpcodeSequenceMatchRate, double StackEvaluationAccuracy, double ControlFlowMatchRate,
    double StrictOpcodeSequenceMatchRate, double StrictStackEvaluationAccuracy, double StrictControlFlowMatchRate,
    bool Measured = true, double OperandSequenceMatchRate = 0, double StrictOperandSequenceMatchRate = 0,
    double Score = 0, double StrictScore = 0, int IntrinsicCount = 0, double IntrinsicDensity = 0,
    int MethodKeyCollisions = 0, int UnmeasuredMethods = 0);

/// <summary>
/// Report of the IL-level differential comparison. Non-strict rates average over methods that were
/// actually lifted; strict rates count every ground-truth method with a body plus every lifted method
/// body of an unmeasured assembly, scoring unlifted/unmeasured ones as 0, so coverage gaps and missing
/// ground truth cannot inflate the result. Averages are unweighted per method except
/// <see cref="InstructionWeightedScore"/>/<see cref="StrictInstructionWeightedScore"/>, which weight by
/// ground-truth instruction count (unmeasured bodies by their lifted instruction count, scoring 0).
/// Intrinsic counts cover every lifted body in the compared assemblies, matched or not.
/// </summary>
public sealed record AccuracyReport(
    DateTimeOffset Timestamp, string GroundTruthDirectory, string Target, string Mode,
    double OpcodeSequenceMatchRate, double StackEvaluationAccuracy, double ControlFlowMatchRate,
    double StrictOpcodeSequenceMatchRate, double StrictStackEvaluationAccuracy, double StrictControlFlowMatchRate,
    double LiftCoverage, IReadOnlyList<AssemblyAccuracy> Assemblies, IReadOnlyList<MethodAccuracy> Methods,
    double OperandSequenceMatchRate = 0, double StrictOperandSequenceMatchRate = 0,
    double Score = 0, double StrictScore = 0,
    double InstructionWeightedScore = 0, double StrictInstructionWeightedScore = 0,
    int IntrinsicCount = 0, double IntrinsicDensity = 0,
    IReadOnlyDictionary<string, int>? IntrinsicKinds = null,
    int UnmeasuredAssemblies = 0, int UnmeasuredMethods = 0,
    IReadOnlyList<string>? UnmeasuredAssemblyNames = null,
    int MethodKeyCollisions = 0, int TruncatedComparisons = 0);

/// <summary>
/// Compares ground-truth CIL against lifted CIL:
/// <list type="bullet">
/// <item><b>Score</b> (headline) — operand-sequence similarity capped by intrinsic residue:
/// <c>min(OperandSequence, 100 · (1 − intrinsicCalls / liftedInstructions))</c>. A body containing
/// native-intrinsic calls therefore cannot score as fully accurate, however well its shape matches;
/// the cap is exactly the share of lifted instructions that are not intrinsic calls.</item>
/// <item><b>Operand Sequence Match Rate</b> — Dice/LCS similarity of opcode+operand tokens (call/field
/// targets by declaring type, name, arity and signature; constants and string literals by value;
/// branch targets by relative position). A wrong target/constant/string/branch scores below perfect
/// even when the opcode shape is identical.</item>
/// <item><b>Opcode Sequence Match Rate</b> — Dice/LCS similarity of normalized opcode mnemonics only.
/// This is a shape component, not accuracy: operands and intrinsics are invisible to it.</item>
/// <item><b>Stack Delta / Stack Evaluation Accuracy</b> — mean of LCS similarity of per-instruction stack deltas and the max-stack ratio.</item>
/// <item><b>Branch &amp; CFG Match Rate</b> — similarity of basic blocks, edges, conditional branches, back edges (loops), exits, switches, exception-handler count and the out-degree distribution; components absent on both sides earn no credit.</item>
/// </list>
/// Methods are matched by declaring type, name, generic arity, parameter types and return type;
/// ambiguous keys (collisions) are reported and declined rather than resolved first-wins. Placeholder
/// bodies (see <see cref="CilFeatures.IsPlaceholderBody"/>) are treated as "not lifted" unless they are
/// token-identical to the ground truth. Assemblies without usable ground truth are reported as
/// unmeasured and score 0 in strict rates instead of being excluded. Sequence comparisons longer than
/// <see cref="CilFeatures.LcsCap"/> are truncated lower bounds and flagged per method.
/// </summary>
public static class CilAccuracyScorer
{
    public static AccuracyReport Compare(string groundTruthDir, IReadOnlyDictionary<string, byte[]> liftedImages, string target, string mode,
        IDiagnosticSink sink, Func<string, bool>? assemblyFilter = null)
    {
        var methods = new List<MethodAccuracy>();
        var assemblies = new List<AssemblyAccuracy>();
        var unmeasuredNames = new List<string>();
        var intrinsicKinds = new Dictionary<string, int>(StringComparer.Ordinal);
        long liftedInstructionTotal = 0, unmeasuredInstructionTotal = 0, groundTruthInstructionTotal = 0;
        var unmeasuredMethods = 0;

        void AddIntrinsics(ModuleDefinition lifted, out int count, out long instructions)
        {
            count = 0;
            instructions = 0;
            foreach (var t in lifted.GetAllTypes())
                foreach (var m in t.Methods)
                {
                    if (m.CilMethodBody is not { } body) continue;
                    var significant = CilFeatures.Significant(body);
                    instructions += significant.Count;
                    foreach (var (kind, n) in CilFeatures.IntrinsicCounts(significant))
                    {
                        intrinsicKinds[kind] = intrinsicKinds.GetValueOrDefault(kind) + n;
                        count += n;
                    }
                }
            liftedInstructionTotal += instructions;
        }

        AssemblyAccuracy Unmeasured(string name, int bodies, int intrinsics, long instructions)
        {
            unmeasuredNames.Add(name);
            unmeasuredMethods += bodies;
            unmeasuredInstructionTotal += instructions;
            return new AssemblyAccuracy(name, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                Measured: false, IntrinsicCount: intrinsics,
                IntrinsicDensity: Density(intrinsics, instructions), UnmeasuredMethods: bodies);
        }

        foreach (var (name, bytes) in liftedImages.OrderBy(k => k.Key, StringComparer.OrdinalIgnoreCase))
        {
            if (assemblyFilter is not null && !assemblyFilter(name)) continue;
            var gtPath = Path.Combine(groundTruthDir, name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) ? name : name + ".dll");

            ModuleDefinition lifted;
            try { lifted = ModuleDefinition.FromBytes(bytes); }
            catch (Exception ex)
            {
                sink.Error(DiagnosticCategory.Accuracy, DiagnosticCodes.GroundTruthMissing,
                    $"Cannot read lifted image {name}; counted as unmeasured: {ex.Message}", new() { File = gtPath }, ex);
                assemblies.Add(Unmeasured(name, 0, 0, 0));
                continue;
            }
            AddIntrinsics(lifted, out var asmIntrinsics, out var asmInstructions);
            var liftedBodies = lifted.GetAllTypes().SelectMany(t => t.Methods).Count(m => m.CilMethodBody is not null);

            if (!File.Exists(gtPath))
            {
                sink.Warn(DiagnosticCategory.Accuracy, DiagnosticCodes.GroundTruthMissing,
                    $"No ground truth for {name} in '{groundTruthDir}'; counted as unmeasured ({liftedBodies} lifted method bodies score 0 in strict rates).",
                    new() { File = gtPath });
                assemblies.Add(Unmeasured(name, liftedBodies, asmIntrinsics, asmInstructions));
                continue;
            }

            ModuleDefinition gt;
            try { gt = ModuleDefinition.FromFile(gtPath); }
            catch (Exception ex)
            {
                sink.Error(DiagnosticCategory.Accuracy, DiagnosticCodes.GroundTruthMissing,
                    $"Cannot read ground truth for {name}; counted as unmeasured: {ex.Message}", new() { File = gtPath }, ex);
                assemblies.Add(Unmeasured(name, liftedBodies, asmIntrinsics, asmInstructions));
                continue;
            }

            var collisions = 0;
            var liftedByKey = new Dictionary<string, MethodDefinition>(StringComparer.Ordinal);
            var ambiguous = new HashSet<string>(StringComparer.Ordinal);
            foreach (var t in lifted.GetAllTypes())
                foreach (var m in t.Methods)
                {
                    var key = CilFeatures.MethodKey(m);
                    if (!liftedByKey.TryAdd(key, m))
                    {
                        collisions++;
                        ambiguous.Add(key);
                        sink.Warn(DiagnosticCategory.Accuracy, DiagnosticCodes.AccuracyMethodKeyCollision,
                            $"Ambiguous lifted method key {key} in {name}; declining to match it instead of picking a winner.");
                    }
                }
            foreach (var key in ambiguous) liftedByKey.Remove(key);

            var asmMethods = new List<MethodAccuracy>();
            var gtSeen = new HashSet<string>(StringComparer.Ordinal);
            var gtCount = 0;
            foreach (var t in gt.GetAllTypes())
            {
                foreach (var m in t.Methods)
                {
                    if (m.CilMethodBody is not { } gtBody) continue;
                    gtCount++;
                    groundTruthInstructionTotal += CilFeatures.Significant(gtBody).Count;
                    var key = CilFeatures.MethodKey(m);
                    if (!gtSeen.Add(key))
                    {
                        collisions++;
                        sink.Warn(DiagnosticCategory.Accuracy, DiagnosticCodes.AccuracyMethodKeyCollision,
                            $"Duplicate ground-truth method key {key} in {name}; counted in strict rates as unlifted.");
                        continue;
                    }
                    if (!liftedByKey.TryGetValue(key, out var lm) || lm.CilMethodBody is not { } lBody) continue;
                    asmMethods.Add(Score(key, gtBody, lBody));
                }
            }
            methods.AddRange(asmMethods);

            var liftedOnly = asmMethods.Where(a => a.Lifted).ToList();
            assemblies.Add(new AssemblyAccuracy(name, gtCount, asmMethods.Count, liftedOnly.Count,
                Avg(liftedOnly, a => a.OpcodeSequence), Avg(liftedOnly, a => a.StackDelta), Avg(liftedOnly, a => a.ControlFlow),
                StrictAvg(liftedOnly, gtCount, a => a.OpcodeSequence), StrictAvg(liftedOnly, gtCount, a => a.StackDelta), StrictAvg(liftedOnly, gtCount, a => a.ControlFlow),
                Measured: true,
                OperandSequenceMatchRate: Avg(liftedOnly, a => a.OperandSequence),
                StrictOperandSequenceMatchRate: StrictAvg(liftedOnly, gtCount, a => a.OperandSequence),
                Score: Avg(liftedOnly, a => a.Score), StrictScore: StrictAvg(liftedOnly, gtCount, a => a.Score),
                IntrinsicCount: asmIntrinsics, IntrinsicDensity: Density(asmIntrinsics, asmInstructions),
                MethodKeyCollisions: collisions));
        }

        var all = methods.Where(m => m.Lifted).ToList();
        var totalGt = assemblies.Sum(a => a.GroundTruthMethods);
        var strictTotal = totalGt + unmeasuredMethods;
        var intrinsicTotal = intrinsicKinds.Values.Sum();
        var weightedDenominator = all.Sum(m => (long)m.GroundTruthInstructions);
        var strictWeightedDenominator = groundTruthInstructionTotal + unmeasuredInstructionTotal;
        var report = new AccuracyReport(DateTimeOffset.Now, groundTruthDir, target, mode,
            Avg(all, a => a.OpcodeSequence), Avg(all, a => a.StackDelta), Avg(all, a => a.ControlFlow),
            StrictAvg(all, strictTotal, a => a.OpcodeSequence), StrictAvg(all, strictTotal, a => a.StackDelta), StrictAvg(all, strictTotal, a => a.ControlFlow),
            strictTotal == 0 ? 0 : Math.Round(100.0 * all.Count / strictTotal, 2), assemblies, methods,
            OperandSequenceMatchRate: Avg(all, a => a.OperandSequence),
            StrictOperandSequenceMatchRate: StrictAvg(all, strictTotal, a => a.OperandSequence),
            Score: Avg(all, a => a.Score), StrictScore: StrictAvg(all, strictTotal, a => a.Score),
            InstructionWeightedScore: weightedDenominator == 0 ? 0
                : Math.Round(all.Sum(m => m.Score * m.GroundTruthInstructions) / weightedDenominator, 2),
            StrictInstructionWeightedScore: strictWeightedDenominator == 0 ? 0
                : Math.Round(all.Sum(m => m.Score * m.GroundTruthInstructions) / strictWeightedDenominator, 2),
            IntrinsicCount: intrinsicTotal, IntrinsicDensity: Density(intrinsicTotal, liftedInstructionTotal),
            IntrinsicKinds: intrinsicKinds.OrderBy(k => k.Key, StringComparer.Ordinal).ToDictionary(k => k.Key, k => k.Value),
            UnmeasuredAssemblies: unmeasuredNames.Count, UnmeasuredMethods: unmeasuredMethods,
            UnmeasuredAssemblyNames: unmeasuredNames,
            MethodKeyCollisions: assemblies.Sum(a => a.MethodKeyCollisions),
            TruncatedComparisons: methods.Count(m => m.ComparisonTruncated));

        sink.Info(DiagnosticCategory.Accuracy, DiagnosticCodes.AccuracyComputed,
            $"Accuracy over {all.Count:N0} lifted / {totalGt:N0} ground-truth methods" +
            (unmeasuredNames.Count > 0 ? $" plus {unmeasuredMethods:N0} unmeasured lifted methods in {unmeasuredNames.Count} assembl{(unmeasuredNames.Count == 1 ? "y" : "ies")} without ground truth" : "") +
            $": score (operand/intrinsic-aware) {report.Score:F2}% (strict {report.StrictScore:F2}%), " +
            $"operand sequence {report.OperandSequenceMatchRate:F2}%, opcode-shape similarity {report.OpcodeSequenceMatchRate:F2}%, " +
            $"stack {report.StackEvaluationAccuracy:F2}%, CFG {report.ControlFlowMatchRate:F2}%, " +
            $"native intrinsics {report.IntrinsicCount:N0} ({report.IntrinsicDensity:F2}% of lifted instructions), " +
            $"method-key collisions {report.MethodKeyCollisions}, truncated comparisons {report.TruncatedComparisons}, coverage {report.LiftCoverage:F2}%.");
        return report;
    }

    public static MethodAccuracy Score(string key, CilMethodBody gt, CilMethodBody lifted)
    {
        var g = CilFeatures.Significant(gt);
        var l = CilFeatures.Significant(lifted);
        var gTokens = CilFeatures.OperandSequence(gt, g);
        var lTokens = CilFeatures.OperandSequence(lifted, l);
        var intrinsics = CilFeatures.IntrinsicCount(l);
        var density = Density(intrinsics, l.Count);
        var truncated = CilFeatures.LcsTruncated(gTokens, lTokens);
        if (CilFeatures.IsPlaceholderBody(l) && !gTokens.SequenceEqual(lTokens))
            return new MethodAccuracy(key, false, g.Count, l.Count, 0, 0, 0, CilFeatures.MaxStack(gt, g), 0,
                OperandSequence: 0, Score: 0, IntrinsicCount: intrinsics, IntrinsicDensity: density, ComparisonTruncated: truncated);

        var opcode = CilFeatures.LcsSimilarity(CilFeatures.OpcodeSequence(g), CilFeatures.OpcodeSequence(l)) * 100;
        var operand = CilFeatures.LcsSimilarity(gTokens, lTokens) * 100;
        // Intrinsic residue caps the headline score at the non-intrinsic share of the lifted body.
        var score = Math.Min(operand, l.Count == 0 ? (g.Count == 0 ? 100 : 0) : 100.0 * (l.Count - intrinsics) / l.Count);
        var deltas = CilFeatures.LcsSimilarity(CilFeatures.StackDeltas(gt, g), CilFeatures.StackDeltas(lifted, l));
        var gMax = CilFeatures.MaxStack(gt, g);
        var lMax = CilFeatures.MaxStack(lifted, l);
        var stack = (deltas + CilFeatures.Ratio(gMax, lMax)) / 2 * 100;
        var cfg = CilFeatures.CfgSimilarity(CilFeatures.Cfg(gt), CilFeatures.Cfg(lifted)) * 100;
        return new MethodAccuracy(key, true, g.Count, l.Count,
            Math.Round(opcode, 2), Math.Round(stack, 2), Math.Round(cfg, 2), gMax, lMax,
            OperandSequence: Math.Round(operand, 2), Score: Math.Round(score, 2),
            IntrinsicCount: intrinsics, IntrinsicDensity: density, ComparisonTruncated: truncated);
    }

    private static double Density(int intrinsics, long instructions) =>
        instructions == 0 ? 0 : Math.Round(100.0 * intrinsics / instructions, 2);

    private static double Avg(IReadOnlyCollection<MethodAccuracy> xs, Func<MethodAccuracy, double> f) =>
        xs.Count == 0 ? 0 : Math.Round(xs.Average(f), 2);

    private static double StrictAvg(IReadOnlyCollection<MethodAccuracy> lifted, int total, Func<MethodAccuracy, double> f) =>
        total == 0 ? 0 : Math.Round(lifted.Sum(f) / total, 2);
}
