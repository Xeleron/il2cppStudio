using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

[Collection(EnvironmentSwitchCollection.Name)]
public sealed class CrossReferenceCoverageTests
{
    [Theory]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, CrossReferenceStatus.Indexed)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeArm64, CrossReferenceStatus.UnsupportedArchitecture)]
    public void CoverageDoesNotForceAnIndexAndDistinguishesUnsupportedFromNoMatch(
        SyntheticWorkspaceFixture.BinaryKind kind, CrossReferenceStatus expected)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(kind, new MetadataVersion(31));
        using var ws = Load(build.Root);
        Assert.Equal(CrossReferenceStatus.NotBuilt, ws.CrossReferenceCoverage.Status);
        Assert.False(ws.HasCrossReferenceIndex);
        var index = ws.CrossReferences;
        Assert.Same(index.Coverage, ws.CrossReferenceCoverage);
        Assert.Equal(expected, index.Coverage.Status);
        Assert.Empty(index.FindCallers("Missing", "Missing"));
        if (expected == CrossReferenceStatus.Indexed)
        {
            Assert.Equal(2, index.Coverage.DecodedBodies);
            Assert.Equal(1, index.TotalCallEdges);
            Assert.Null(index.Coverage.Limitation());
        }
        else
        {
            Assert.Equal(0, index.IndexedMethodCount);
            Assert.Contains("architecture", index.Coverage.Limitation());
        }
    }

    [Fact]
    public void MissingIndirectSitesDoNotBecomeInferredEdges()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31));
        var bytes = File.ReadAllBytes(build.BinaryPath);
        // Preserve the direct call, then call rax, call [rcx], jmp rax.
        new byte[] { 0xff, 0xd0, 0xff, 0x11, 0xff, 0xe0 }.CopyTo(bytes, SyntheticWorkspaceFixture.CallRunRva + 13);
        File.WriteAllBytes(build.BinaryPath, bytes);
        using var ws = Load(build.Root);
        static long Count(string key) => ShapeCounters.Snapshot().FirstOrDefault(p => p.Key == key).Value;
        var calls = Count("xref:indirect-call:missing");
        var branches = Count("xref:indirect-branch:missing");
        var index = ws.CrossReferences;
        Assert.Equal(1, index.TotalCallEdges);
        Assert.Equal(new CrossReferenceCoverage(CrossReferenceStatus.Indexed, 2, 0, 2, 2, 1, 1), index.Coverage);
        Assert.Contains("2 unresolved indirect calls", index.Coverage.Limitation());
        Assert.Null(index.Coverage.Limitation(includeCalls: false));
        Assert.Same(index, ws.CrossReferences);
        Assert.Equal(calls + (ShapeCounters.Enabled ? 2 : 0), Count("xref:indirect-call:missing"));
        Assert.Equal(branches + (ShapeCounters.Enabled ? 1 : 0), Count("xref:indirect-branch:missing"));
    }

    private static Il2CppWorkspace Load(string root)
    {
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        var ws = Il2CppWorkspace.Load(root, sink, new WorkspaceOptions { SubstituteBcl = true, UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);
        return ws;
    }
}
