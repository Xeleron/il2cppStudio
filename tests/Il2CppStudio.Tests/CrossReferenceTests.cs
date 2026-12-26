using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.ViewModels;

namespace Il2CppStudio.Tests;

[Collection(TemplateBuildCollection.Name)]
public sealed class CrossReferenceTests(TemplateBuildFixture fx)
{
    private static string Win64Path =>
        TemplateBuildFixture.RepositoryRoot is { } root
            ? Path.Combine(root, "testdata", "template il2cpp 6000.3 win64")
            : "";

    [Fact]
    public void CrossReferences_AreNotBuiltOnLoad_AndPopulateLazilyOnFirstQuery()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31));
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(build.Root, sink, new WorkspaceOptions { SubstituteBcl = true, UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);

        Assert.False(ws.HasCrossReferenceIndex);

        var xrefs = ws.CrossReferences;
        Assert.True(ws.HasCrossReferenceIndex);
        Assert.Equal(2, xrefs.IndexedMethodCount);
        Assert.Equal(1, xrefs.TotalCallEdges);
        Assert.Equal(1, xrefs.TotalStringRefs);
        Assert.Equal(2, xrefs.TotalFieldRefs);
        Assert.Same(xrefs, ws.CrossReferences);

        var callers = xrefs.FindCallers("Game.Player", "Run");
        var caller = Assert.Single(callers);
        Assert.Equal("Game.Player", caller.CallerType);
        Assert.Equal("CallRun", caller.CallerMethod);
        Assert.Equal((ulong)SyntheticWorkspaceFixture.CallRunRva, caller.CallerRva);

        var hpRefs = xrefs.FindFieldRefs("Game.Player", "hp");
        var hpRef = Assert.Single(hpRefs);
        Assert.Equal("Run", hpRef.MethodName);
        Assert.Equal(CrossRefKind.FieldRead, hpRef.Kind);
        var laneRefs = xrefs.FindFieldRefs("Game.Player", "lane");
        var laneRef = Assert.Single(laneRefs);
        Assert.Equal("Run", laneRef.MethodName);
        Assert.Equal(CrossRefKind.FieldWrite, laneRef.Kind);

        var stringRefs = xrefs.FindStringRefs(SyntheticWorkspaceFixture.Literal);
        var stringRef = Assert.Single(stringRefs);
        Assert.Equal(SyntheticWorkspaceFixture.Literal, stringRef.Value);
        Assert.Equal("Game.Player", stringRef.DeclaringType);
        Assert.Equal("Run", stringRef.MethodName);
    }

    [Fact]
    public void FindCallers_FindFieldRefs_And_FindStringRefs_ReturnExpectedMethods()
    {
        var ws = fx.Workspace;
        var xrefs = ws.CrossReferences;

        // 1. FindCallers by type + method (and by RVA)
        var quitCallers = xrefs.FindCallers("UnityEngine.Application", "Quit");
        Assert.NotEmpty(quitCallers);
        Assert.Contains(quitCallers, c => c.CallerType == "YouWonScript" && c.CallerMethod == "Update");

        var appType = Assert.Single(ws.FindTypes("UnityEngine.Application"));
        var quitMethod = appType.Methods.First(m => m.Name == "Quit" && m.ParameterNames.Count == 0);
        var quitRva = ws.GetMethodRva(quitMethod);
        Assert.NotEqual(0UL, quitRva);
        var quitByRva = xrefs.FindCallersByRva(quitRva);
        Assert.Contains(quitByRva, c => c.CallerType == "YouWonScript" && c.CallerMethod == "Update");

        // 2. FindFieldRefs on YouWonScript::delay
        var fieldRefs = xrefs.FindFieldRefs("YouWonScript", "delay");
        Assert.NotEmpty(fieldRefs);
        Assert.Contains(fieldRefs, r => r.DeclaringType == "YouWonScript" && r.MethodName == "Update");

        // 3. FindStringRefs
        var strRefs = xrefs.FindStringRefs("story");
        Assert.NotEmpty(strRefs);
        Assert.Contains(strRefs, r => r.DeclaringType is "GameControllerScript" or "StartButton");
    }

    [Fact]
    public async Task MainViewModel_FindUsagesAsync_PopulatesUsagesAndNavigatesToCaller()
    {
        var path = Directory.Exists(Win64Path) ? Win64Path : TemplateBuildFixture.TestBuild;
        if (path is null || !Directory.Exists(path))
            Assert.Skip("Test build not available.");

        using var vm = new MainViewModel();
        await vm.LoadFolderAsync(path, null, null);

        vm.SearchText = "delay";
        await vm.CurrentSearchTask;

        // Look up YouWonScript::delay in the loaded assembly tree
        var acsRoot = Assert.Single(vm.Roots, r => r.Assembly?.Name == "Assembly-CSharp");
        acsRoot.IsExpanded = true;
        var nsNode = Assert.Single(acsRoot.Children, n => n.Text == "-");
        nsNode.IsExpanded = true;
        var ywNode = Assert.Single(nsNode.Children, t => t.Type?.Name == "YouWonScript");
        ywNode.IsExpanded = true;

        var delayFieldNode = Assert.Single(ywNode.Children, f => f.Kind == NodeKind.Field && f.Field?.Name == "delay");
        Assert.True(delayFieldNode.CanFindUsages);

        await vm.FindUsagesAsync(delayFieldNode);

        Assert.Equal(3, vm.SelectedBottomTabIndex);
        Assert.NotEmpty(vm.Usages);
        Assert.Contains(vm.Usages, u => u.KindLabel == "FieldRead" && u.TargetMethod?.Name == "Update");
        Assert.Contains(vm.Usages, u => u.KindLabel == "FieldWrite" && u.TargetMethod?.Name == "Update");
        var updateUsage = vm.Usages.First(u => u.TargetType?.Name == "YouWonScript" && u.TargetMethod?.Name == "Update");

        vm.SelectedUsage = updateUsage;
        Assert.NotNull(vm.SelectedNode);
        Assert.Equal("YouWonScript", vm.SelectedNode.Type?.Name);
        Assert.Equal("Update", vm.SelectedNode.Method?.Name);
    }
}
