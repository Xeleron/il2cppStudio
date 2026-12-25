using Il2CppStudio.Core.Workspace;
using Xunit;

namespace Il2CppStudio.Tests;

public sealed class ExportCleanlinessTests
{
    [Fact]
    public void AnalyzeSource_PureClass_CountsOnlyConcreteBodiesAndExcludesStubs()
    {
        const string source = """
            namespace Game.Scripts
            {
                public abstract class Sample
                {
                    public int Field = 1;
                    public int AutoProp { get; set; } = 2;
                    public event System.Action? OnDone;
                    public abstract void AbstractMethod();
                    public extern void ExternMethod();
                    public Sample() { }
                    public void Concrete() { throw new System.InvalidOperationException("boom"); }
                    public void Rethrow() { try { } catch { throw; } }
                    public void ThrowLocal(System.Exception ex) { throw ex; }
                    public int ExprProp => AutoProp + 1;
                    public int ExplicitProp
                    {
                        get { return Field; }
                        set { Field = value; }
                    }
                    public void StringsOnly()
                    {
                        var a = "NativeIntrinsics.Asm(\"x\")";
                        var b = "throw null;";
                        var c = "CoroutineNotReconstructed";
                        var d = $"ok {AutoProp}";
                        _ = a + b + c + d;
                    }
                }
            }
            """;

        var result = ExportCleanlinessAnalyzer.AnalyzeSource(source);

        Assert.Equal(8, result.TotalMethods); // ctor, Concrete, Rethrow, ThrowLocal, ExprProp, get, set, StringsOnly
        Assert.Equal(8, result.CleanMethods);
        Assert.Equal(8, result.PureMethods);
        Assert.Equal(0, result.BlockingEscapes);
        Assert.True(result.IsClean);
        Assert.True(result.IsPure);
    }

    [Theory]
    [InlineData("NativeIntrinsics.Reinterpret<int>(x)")]
    [InlineData("NativeIntrinsics.AsRef<int>(x)")]
    [InlineData("NativeIntrinsics.AsPointer<int>(x)")]
    [InlineData("global::Il2CppStudio.Native.NativeIntrinsics.Reinterpret<int>(x)")]
    public void AnalyzeSource_NonBlockingNativeShim_IsCleanButNotPure(string expr)
    {
        var source = $$"""
            public class Holder
            {
                public int Read(object x) { return {{expr}}; }
                public int Pure() { return 42; }
            }
            """;

        var result = ExportCleanlinessAnalyzer.AnalyzeSource(source);

        Assert.Equal(2, result.TotalMethods);
        Assert.Equal(2, result.CleanMethods);
        Assert.Equal(1, result.PureMethods);
        Assert.Equal(0, result.BlockingEscapes);
        Assert.True(result.IsClean);
        Assert.False(result.IsPure);
    }

    [Theory]
    [InlineData("NativeIntrinsics.Asm(\"mov eax, ebx\");")]
    [InlineData("NativeIntrinsics.CallNative(\"memzero\", x);")]
    [InlineData("NativeIntrinsics.Stmt(\"nop\");")]
    [InlineData("throw null;")]
    [InlineData("throw   null ;")]
    public void AnalyzeSource_BlockingEscape_MarksMethodAndFileDirty(string stmt)
    {
        var source = $$"""
            public class Dirty
            {
                public void CleanMethod() { }
                public void BadMethod(object x) { {{stmt}} }
            }
            """;

        var result = ExportCleanlinessAnalyzer.AnalyzeSource(source);

        Assert.Equal(2, result.TotalMethods);
        Assert.Equal(1, result.CleanMethods);
        Assert.Equal(1, result.PureMethods);
        Assert.Equal(1, result.BlockingEscapes);
        Assert.False(result.IsClean);
        Assert.False(result.IsPure);
    }

    [Fact]
    public void AnalyzeSource_CoroutineMarkerAndStateMachine_AreBlocking()
    {
        const string markerSource = """
            public class WithMarker
            {
                // [CoroutineNotReconstructed]
                public void Routine() { }
            }
            """;
        var markerResult = ExportCleanlinessAnalyzer.AnalyzeSource(markerSource);
        Assert.False(markerResult.IsClean);
        Assert.False(markerResult.IsPure);
        Assert.Equal(1, markerResult.BlockingEscapes);
        Assert.Equal(0, markerResult.CleanMethods);

        const string smSource = """
            using System.Collections;
            public class Owner
            {
                private sealed class _BootAnimation_d__19 : IEnumerator<object>, IEnumerator
                {
                    public bool MoveNext() { return false; }
                }
                public void Ok() { }
            }
            """;
        var smResult = ExportCleanlinessAnalyzer.AnalyzeSource(smSource);
        Assert.False(smResult.IsClean);
        Assert.False(smResult.IsPure);
        Assert.Equal(2, smResult.TotalMethods);
        Assert.Equal(1, smResult.CleanMethods);
        Assert.Equal(1, smResult.PureMethods);
        Assert.Equal(1, smResult.BlockingEscapes);
    }

    [Fact]
    public void AnalyzeSource_InterpolatedStringCodeAndGenericConstraints_HandledAccurately()
    {
        const string source = """
            public class Generic<T> where T : class
            {
                public string Bad() => $"v={NativeIntrinsics.Asm("rdx")}";
                public int Ok<U>() where U : class { return 1; }
            }
            """;

        var result = ExportCleanlinessAnalyzer.AnalyzeSource(source);

        Assert.Equal(2, result.TotalMethods);
        Assert.Equal(1, result.CleanMethods);
        Assert.Equal(1, result.PureMethods);
        Assert.Equal(1, result.BlockingEscapes);
        Assert.False(result.IsClean);
    }

    [Fact]
    public void Accumulator_TracksUnityScriptsTop5RankingAndSkipsInfrastructureFiles()
    {
        var acc = new ExportCleanlinessAccumulator();
        acc.Record("Assembly-CSharp/Il2CppStudio.Native.cs", "public static class NativeIntrinsics { public static void Asm(string s) {} }", false);
        acc.Record("Assembly-CSharp/AssemblyInfo.cs", "public class Ignored { public void A() { throw null; } }", false);

        acc.Record("Assembly-CSharp/-/PureScript.cs", "public class PureScript { public void Update() {} }", isUnityScript: true);
        acc.Record("Assembly-CSharp/-/ReintScript.cs", "public class ReintScript { public int F(object x) => NativeIntrinsics.Reinterpret<int>(x); }", isUnityScript: true);

        for (var i = 1; i <= 7; i++)
        {
            var escapes = string.Join(" ", Enumerable.Repeat("NativeIntrinsics.Asm(\"x\");", i));
            acc.Record($"Assembly-CSharp/-/Dirty{i}.cs", $"public class Dirty{i} {{ public void Run() {{ {escapes} }} }}", isUnityScript: i == 7);
        }

        var report = acc.Build(topCount: 5);
        Assert.Equal(9, report.TotalFiles);
        Assert.Equal(2, report.CleanFiles);
        Assert.Equal(1, report.PureFiles);
        Assert.Equal(3, report.TotalUnityScripts);
        Assert.Equal(2, report.CleanUnityScripts);
        Assert.Equal(1, report.PureUnityScripts);

        Assert.Equal(5, report.TopDirtyFiles.Count);
        Assert.Equal("Assembly-CSharp/-/Dirty7.cs", report.TopDirtyFiles[0].RelativePath);
        Assert.Equal(7, report.TopDirtyFiles[0].BlockingEscapes);
        Assert.True(report.TopDirtyFiles[0].IsUnityScript);
        Assert.Equal("Assembly-CSharp/-/Dirty3.cs", report.TopDirtyFiles[4].RelativePath);

        var lines = report.FormatSummaryLines();
        Assert.Contains("Cleanliness: Methods 2/9 (22.2%), Pure 1/9 (11.1%)", lines[0]);
        Assert.Contains("Unity Scripts 2/3 (66.7%), Pure 1/3 (33.3%)", lines[0]);
        Assert.Contains("Top files needing cleanup:", lines[1]);
        Assert.Contains("[UnityScript]", lines[2]);

        var cleanAcc = new ExportCleanlinessAccumulator();
        cleanAcc.Record("A/-/Ok.cs", "public class Ok { public void Run() {} }", isUnityScript: false);
        var cleanReport = cleanAcc.Build();
        Assert.Empty(cleanReport.TopDirtyFiles);
        Assert.Single(cleanReport.FormatSummaryLines());
    }

    [Fact]
    public void Accumulator_OverwritesRetriedFilesWithoutDuplicateCountingOrOrderDrift()
    {
        var acc1 = new ExportCleanlinessAccumulator();
        acc1.Record("Assembly-CSharp/-/Retried.cs", "public class Retried { public void A() { NativeIntrinsics.Asm(\"x\"); } }", isUnityScript: true);
        acc1.Record("Assembly-CSharp/-/Other.cs", "public class Other { public void B() { NativeIntrinsics.Asm(\"y\"); } }", isUnityScript: false);
        // Simulate RetryStaleAccessDecls re-emitting Retried.cs with updated content (still dirty, 2 methods)
        acc1.Record("Assembly-CSharp\\-\\Retried.cs", "public class Retried { public void A() { NativeIntrinsics.Asm(\"x\"); } public void C() {} }", isUnityScript: true);

        var r1 = acc1.Build(topCount: 5);
        Assert.Equal(2, r1.TotalFiles);
        Assert.Equal(1, r1.TotalUnityScripts);
        Assert.Equal(3, r1.TotalMethods);
        Assert.Equal(1, r1.CleanMethods);
        Assert.Equal(2, r1.TopDirtyFiles.Count);
        Assert.Single(r1.TopDirtyFiles, f => f.RelativePath == "Assembly-CSharp/-/Retried.cs");

        // Dirty -> clean on retry
        acc1.Record("Assembly-CSharp/-/Retried.cs", "public class Retried { public void A() {} public void C() {} }", isUnityScript: true);
        var r2 = acc1.Build(topCount: 5);
        Assert.Equal(2, r2.TotalFiles);
        Assert.Equal(1, r2.CleanFiles);
        Assert.Equal(1, r2.CleanUnityScripts);
        Assert.Equal(3, r2.TotalMethods);
        Assert.Equal(2, r2.CleanMethods);
        Assert.Single(r2.TopDirtyFiles);
        Assert.Equal("Assembly-CSharp/-/Other.cs", r2.TopDirtyFiles[0].RelativePath);

        // Order independence
        var accA = new ExportCleanlinessAccumulator();
        accA.Record("A/-/One.cs", "public class One { public void M() { NativeIntrinsics.Asm(\"1\"); } }", false);
        accA.Record("A/-/Two.cs", "public class Two { public void M() { NativeIntrinsics.Asm(\"2\"); } }", true);
        var accB = new ExportCleanlinessAccumulator();
        accB.Record("A/-/Two.cs", "public class Two { public void M() { NativeIntrinsics.Asm(\"2\"); } }", true);
        accB.Record("A/-/One.cs", "public class One { public void M() { NativeIntrinsics.Asm(\"1\"); } }", false);

        var ra = accA.Build();
        var rb = accB.Build();
        Assert.Equal(ra.TotalFiles, rb.TotalFiles);
        Assert.Equal(ra.TotalMethods, rb.TotalMethods);
        Assert.Equal(ra.TotalUnityScripts, rb.TotalUnityScripts);
        Assert.Equal(ra.TopDirtyFiles.Select(f => f.RelativePath), rb.TopDirtyFiles.Select(f => f.RelativePath));
    }
}
