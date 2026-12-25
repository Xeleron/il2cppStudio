using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Registration / helper identification invariants and accuracy floors. Floors sit slightly below the last
/// measured values: improvements raise them, regressions fail the build.
/// </summary>
[Collection(TemplateBuildCollection.Name)]
public sealed class PipelineTests(TemplateBuildFixture fx)
{
    // Last measured (2026-11-05, after vtable-call fix / idiv / flag spill fix): opcode-shape 61.23 %, stack 81.96 %, CFG 86.83 %, coverage 98.15 %.
    // OpcodeFloor guards the opcode-shape component only (operands/intrinsics ignored); the operand- and
    // intrinsic-aware Score has no measured floor yet and is only sanity-checked below. The CFG and
    // coverage floors predate the honest-metric change (exception-handler-aware CFG with no free
    // zero-component credit; broader placeholder detection), so they are not asserted until re-measured
    // against ground truth; the last measured values were CFG 86.83 % and coverage 98.15 %.
    private const double OpcodeFloor = 60.8, StackFloor = 81.4;

    [Fact]
    public void Registration_IsFoundAndComplete()
    {
        var ws = fx.Workspace;
        if (ws.Backup is not null) Assert.True(ws.IsEnhanced);
        Assert.NotNull(ws.Registration);
        Assert.Equal(ws.Metadata.Images.Length, ws.Registration!.CodeGenModules.Count);
        Assert.True(ws.AddressMap!.ResolvedMethodCount > 45_000);
        Assert.True(ws.Registration.MetadataUsages.Count > 30_000);
    }

    [Fact]
    public void SkipBuildBackup_LoadsInNativeHeuristicMode()
    {
        var dir = TemplateBuildFixture.TestBuild;
        if (dir is null || !Directory.Exists(dir)) Assert.Skip("Test build not found.");
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(dir, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);
        Assert.Null(ws.Backup);
        Assert.False(ws.IsEnhanced);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.AddressMap!.ResolvedMethodCount > 45_000);
    }

    [Fact]
    public void RuntimeHelpers_CoreKindsIdentified()
    {
        var helpers = fx.Workspace.RuntimeHelpers!;
        foreach (var kind in new[] { RuntimeHelperKind.WriteBarrier, RuntimeHelperKind.ObjectNew, RuntimeHelperKind.ArrayNew,
                     RuntimeHelperKind.Box, RuntimeHelperKind.Cast, RuntimeHelperKind.Raise, RuntimeHelperKind.MetadataInit, RuntimeHelperKind.ClassInit })
            Assert.Contains(helpers.Helpers, h => h.Kind == kind);
        // The dominant write barrier must have thousands of sites (guards against threshold drift).
        Assert.Contains(helpers.Helpers, h => h.Kind == RuntimeHelperKind.WriteBarrier && h.CallSites > 10_000);
    }

    [Fact]
    public void Accuracy_AssemblyCSharp_StaysAboveFloors()
    {
        var ws = fx.Workspace;
        if (TemplateBuildFixture.GroundTruthManaged is not { } managed) { Assert.Skip("No ground-truth Managed folder."); return; }
        var asm = ws.Model.Assemblies.Single(a => a.Name == "Assembly-CSharp");
        var all = new List<int>();
        void Collect(Core.Metadata.TypeModel t) { all.AddRange(t.Methods.Select(m => m.Index)); foreach (var n in t.NestedTypes) Collect(n); }
        foreach (var t in asm.Namespaces.SelectMany(n => n.Types)) Collect(t);
        ws.BodyProvider!.EnsureLifted(all);
        var image = ws.Stubs.FindImage(asm.ImageName);
        var bytes = ws.Decompiler.GetStubImage(image)!;

        var report = CilAccuracyScorer.Compare(managed, new Dictionary<string, byte[]> { [asm.ImageName] = bytes }, ws.Files.Root, ws.ModeLabel, NullDiagnosticSink.Instance);
        Assert.True(report.OpcodeSequenceMatchRate >= OpcodeFloor, $"Opcode-shape similarity {report.OpcodeSequenceMatchRate:F2}% < {OpcodeFloor}%");
        Assert.True(report.StackEvaluationAccuracy >= StackFloor, $"Stack accuracy {report.StackEvaluationAccuracy:F2}% < {StackFloor}%");
        Assert.True(report.ControlFlowMatchRate > 0, "CFG match rate must be measured; floor pending re-measurement.");
        Assert.True(report.LiftCoverage > 0, "Lift coverage must be measured; floor pending re-measurement.");
        Assert.True(report.Score <= report.OperandSequenceMatchRate, "Intrinsic-capped score cannot exceed operand-sequence similarity.");
        if (report.IntrinsicCount > 0) Assert.True(report.Score < 100, "A body of work containing intrinsics cannot score as fully accurate.");
    }

    [Fact]
    public void DecompileImage_SerialAndParallelOutputsAreIdentical()
    {
        var ws = fx.Workspace;
        var asm = ws.Model.Assemblies.Single(a => a.Name == "Assembly-CSharp");
        var types = asm.Namespaces.SelectMany(n => n.Types).Take(12).ToList();
        var all = new List<int>();
        void Collect(Core.Metadata.TypeModel t) { all.AddRange(t.Methods.Select(m => m.Index)); foreach (var n in t.NestedTypes) Collect(n); }
        foreach (var t in types) Collect(t);
        ws.BodyProvider!.EnsureLifted(all);
        var image = ws.Stubs.FindImage(asm.ImageName);

        // The pipeline fans types out across workers; per-type output must not depend on
        // worker scheduling or count (cross-type widening is reconciled after the fan-out).
        string Run(int? degree)
        {
            var output = new System.Collections.Concurrent.ConcurrentDictionary<string, string>();
            ws.Decompiler.DecompileImage(image, types, includeIl: false,
                (type, cs, _) => output[type.FullName] = cs,
                maxDegreeOfParallelism: degree);
            return string.Join("\n===\n", types.Select(t => t.FullName + "\n" + output[t.FullName]));
        }

        Assert.Equal(Run(1), Run(4));
    }
}
