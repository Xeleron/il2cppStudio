using System.Diagnostics;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.ViewModels;

namespace Il2CppStudio.Tests;

public sealed class DiagnosticsAndStabilityTests
{
    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    private static string Target(params string[] relativeParts)
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine([root, "testdata", .. relativeParts]);
        if (path is null || (!Directory.Exists(path) && !File.Exists(path)))
            Assert.Skip($"Test target '{Path.Combine(relativeParts)}' not found.");
        return path!;
    }

    [Fact]
    public void DecompilerSettings_KeepBackingFieldsExplicit()
    {
        // Auto-property syntax hides the backing fields; lifted field references to them then
        // render as unbound generic casts. Emit explicit fields and property bodies instead.
        var settings = Il2CppStudio.Core.Decompilation.DecompilerService.CreateSettings();
        Assert.False(settings.AutomaticProperties);
        Assert.False(settings.GetterOnlyAutomaticProperties);
    }

    [Fact]
    public void PerformanceMonitorService_SamplesCsvAndCompactsLoh()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cpp-perf-test-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            using var log = new RuntimeDiagnosticsLog(logDirectory: tmp);
            using var perf = new PerformanceMonitorService(log, tmp);

            perf.IntervalSeconds = 120; // should clamp to 60
            Assert.Equal(60, perf.IntervalSeconds);
            perf.IntervalSeconds = 0; // should clamp to 1
            Assert.Equal(1, perf.IntervalSeconds);

            perf.SetActivity("Decompiling");
            perf.StartCsvLogging();
            Assert.True(perf.IsCsvLogging);

            var s = perf.SampleNow();
            Assert.True(s.ThisProcessMb > 0);
            Assert.True(s.PeakProcessMb >= s.ThisProcessMb);
            Assert.True(s.ManagedHeapMb > 0);
            Assert.True(s.Threads > 0);
            Assert.Equal("Decompiling", s.Activity);

            var (beforeMb, afterMb, freedMb) = perf.ForceGcCompactLoh();
            Assert.True(beforeMb > 0);
            Assert.True(afterMb > 0);
            Assert.True(freedMb >= 0);

            var snap = PerformanceMonitorService.FormatSnapshotText(s);
            Assert.Contains("Activity: Decompiling", snap, StringComparison.Ordinal);

            perf.Dispose();

            var csvFiles = Directory.GetFiles(tmp, "perf-*.csv");
            Assert.Single(csvFiles);
            var lines = File.ReadAllLines(csvFiles[0]);
            Assert.True(lines.Length >= 2);
            Assert.Equal(PerformanceMonitorService.CsvHeader, lines[0]);
            Assert.Equal(21, lines[0].Split(',').Length);
            Assert.Equal(21, lines[1].Split(',').Length);
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    [Fact]
    public void RuntimeDiagnosticsLog_DeduplicatesFirstChance_CapsBuffer_AndFlushesLog()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cpp-diag-test-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            using var log = new RuntimeDiagnosticsLog(capacity: 500, logDirectory: tmp);
            log.InstallGlobalHooks();
            log.StartFileLogging();
            log.CaptureFirstChanceExceptions = true;

            for (var i = 0; i < 6; i++)
            {
                try { ThrowRepeatedTestException(i); }
                catch { }
            }

            Assert.True(log.FirstChanceExceptionCount >= 6);
            var fc = log.Snapshot(RuntimeLogFilter.FirstChance);
            var repeated = fc.FirstOrDefault(e => e.ExceptionType == typeof(InvalidOperationException).FullName
                                                  && e.Message.StartsWith("repeat-", StringComparison.Ordinal));
            Assert.NotNull(repeated);
            Assert.Equal(6, repeated.HitCount);

            // Push > 500 unique warnings to verify ring buffer cap.
            for (var i = 0; i < 600; i++)
                log.RecordWarning("TestSource", $"warning-{i}");

            Assert.Equal(600, log.WarningCount);
            Assert.True(log.Snapshot(RuntimeLogFilter.All).Count <= 500);
            Assert.True(log.Snapshot(RuntimeLogFilter.Warnings).Count <= 500);

            log.RecordError("TestErrorSource", "fatal-problem", new ArgumentException("bad"));
            Assert.Single(log.Snapshot(RuntimeLogFilter.Errors));

            var text = log.FormatText(RuntimeLogFilter.Errors);
            Assert.Contains("fatal-problem", text, StringComparison.Ordinal);

            log.Dispose();
            var diagFiles = Directory.GetFiles(tmp, "diag-*.log");
            Assert.Single(diagFiles);
            Assert.Contains("fatal-problem", File.ReadAllText(diagFiles[0]), StringComparison.Ordinal);
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    private static void ThrowRepeatedTestException(int i) =>
        throw new InvalidOperationException($"repeat-{i}");

    [Fact]
    public async Task RapidConcurrentTypeSwitching_ZeroCrashesAndZeroObjectDisposedExceptions()
    {
        var apk = Target("Template il2cpp android", "Baldi's Basics Classic.arm64-v8a.apk");
        var sink = Sink();
        using var log = new RuntimeDiagnosticsLog();
        log.CaptureFirstChanceExceptions = true;
        sink.DiagnosticReported += log.RecordFromDiagnostic;

        using var ws = Il2CppWorkspace.Load(apk, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var types = ws.Model.Types
            .Where(t => t.DeclaringType is null && t.Methods.Count > 0 && t.ImageName == "Assembly-CSharp.dll")
            .Take(55)
            .ToList();
        Assert.True(types.Count >= 50);

        CancellationTokenSource? activeCts = null;
        var tasks = new List<Task>(types.Count);
        var errors = new System.Collections.Concurrent.ConcurrentBag<Exception>();

        for (var i = 0; i < types.Count; i++)
        {
            var t = types[i];
            var view = (CodeView)(i % 3);
            var cts = new CancellationTokenSource();
            var prev = Interlocked.Exchange(ref activeCts, cts);
            if (prev is not null)
            {
                try { prev.Cancel(); }
                catch (ObjectDisposedException ex) { errors.Add(ex); }
            }

            tasks.Add(Task.Run(() =>
            {
                try
                {
                    _ = ws.Render(t, null, view, cts.Token);
                }
                catch (OperationCanceledException)
                {
                }
                catch (Exception ex)
                {
                    errors.Add(ex);
                }
                finally
                {
                    Interlocked.CompareExchange(ref activeCts, null, cts);
                    cts.Dispose();
                }
            }));
        }

        await Task.WhenAll(tasks);
        Assert.Empty(errors);
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));

        // Also stress-test MainViewModel debounced navigation across 50+ rapid selection changes.
        using var vm = new MainViewModel { Ui = new HeadlessUiServices() };
        await vm.LoadFolderAsync(apk);
        vm.SelectedCodeTabIndex = 2; // C#
        var acsRoot = vm.Roots.First(r => r.Assembly?.Name == "Assembly-CSharp");
        acsRoot.IsExpanded = true;
        foreach (var ns in acsRoot.Children)
            ns.IsExpanded = true;
        var typeNodes = acsRoot.Children.SelectMany(ns => ns.Children).Where(n => n.Type is not null).Take(55).ToList();
        Assert.True(typeNodes.Count >= 50);

        foreach (var node in typeNodes)
            vm.SelectedNode = node;

        var finalNode = typeNodes[^1];
        var sw = Stopwatch.StartNew();
        while (sw.Elapsed < TimeSpan.FromSeconds(10))
        {
            if (!vm.IsBusy && vm.CSharpText.Contains(finalNode.Type!.Name, StringComparison.Ordinal))
                break;
            await Task.Delay(50);
        }

        Assert.Contains(finalNode.Type!.Name, vm.CSharpText, StringComparison.Ordinal);
        Assert.Equal(0, vm.RuntimeLog.ErrorCount);
    }

    [Fact]
    public void Unity6000_6_EmitsEnumsCleanly_WithoutClassInheritingInt()
    {
        var paths = new[]
        {
            Target("template il2cpp 6000.6 win64"),
            Target("template il2cpp 6000.6 android", "android baldi build.apk"),
        };

        foreach (var path in paths)
        {
            var sink = Sink();
            using var ws = Il2CppWorkspace.Load(path, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
            WorkspaceSetup.Attach(ws);

            var actionType = Assert.Single(ws.FindTypes("InputAction"));
            var actionCs = ws.Render(actionType, null, CodeView.CSharp);
            Assert.Contains("public enum InputAction", actionCs, StringComparison.Ordinal);
            Assert.DoesNotContain("public sealed class InputAction : int", actionCs, StringComparison.Ordinal);

            var bindingType = Assert.Single(ws.FindTypes("InputBinding"));
            var bindingCs = ws.Render(bindingType, null, CodeView.CSharp);
            Assert.Contains("KeyCode secondary = KeyCode.None", bindingCs, StringComparison.Ordinal);

            var mgrType = Assert.Single(ws.FindTypes("InputManager"));
            var mgrCs = ws.Render(mgrType, null, CodeView.CSharp);
            Assert.DoesNotContain("using Unity.IL2CPP.Metadata;", mgrCs, StringComparison.Ordinal);
            Assert.DoesNotContain("__Il2Cpp", mgrCs, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void DuplicateNonMultipleAttributesAndOptionalParameters_AreNormalized()
    {
        var ps4Dir = Target("Unity Game Ps4 template");
        var ps4Sink = Sink();
        using (var ps4 = Il2CppWorkspace.Load(ps4Dir, ps4Sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true }))
        {
            WorkspaceSetup.Attach(ps4);
            var chest = Assert.Single(ps4.FindTypes("TreasureChestController"));
            var chestCs = ps4.Render(chest, null, CodeView.CSharp);
            Assert.DoesNotContain("[Space]\r\n\t[Space]", chestCs, StringComparison.Ordinal);
            Assert.DoesNotContain("[Space]\n\t[Space]", chestCs, StringComparison.Ordinal);
        }

        var switchDir = Target("2019 game il2cpp switch");
        var swSink = Sink();
        using (var sw = Il2CppWorkspace.Load(switchDir, swSink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true }))
        {
            WorkspaceSetup.Attach(sw);
            var opc = Assert.Single(sw.FindTypes("OpcManager"));
            var opcCs = sw.Render(opc, null, CodeView.CSharp);
            Assert.DoesNotContain("[Space]\r\n\t[Space]", opcCs, StringComparison.Ordinal);
            Assert.DoesNotContain("[Space]\n\t[Space]", opcCs, StringComparison.Ordinal);

            var encount = Assert.Single(sw.FindTypes("Dpr.EncountTools"));
            var setupMethod = Assert.Single(encount.Methods, m => m.Name == "SetupBattleComm");
            var setupCs = sw.Render(encount, setupMethod, CodeView.CSharp);
            Assert.DoesNotContain("int stationIndex2 = -1", setupCs, StringComparison.Ordinal);
            Assert.DoesNotContain("[Optional][DefaultParameterValue(null)][In] ref", setupCs, StringComparison.Ordinal);
        }
    }

    [Fact]
    public void OpeningApkDirectly_ProducesZeroIS1006Warnings()
    {
        var apk = Target("Template il2cpp android", "Baldi's Basics Classic.arm64-v8a.apk");
        var sink = Sink();
        using var log = new RuntimeDiagnosticsLog();
        log.CaptureFirstChanceExceptions = true;
        sink.DiagnosticReported += log.RecordFromDiagnostic;

        using var ws = Il2CppWorkspace.Load(apk, sink, new WorkspaceOptions { UseBuildBackup = true, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var fileAccessWarnings = sink.Query(DiagnosticSeverity.Warning)
            .Where(d => d.Code == DiagnosticCodes.FileAccessFailed)
            .ToList();
        Assert.Empty(fileAccessWarnings);
        Assert.DoesNotContain(log.Snapshot(RuntimeLogFilter.FirstChance),
            e => e.ExceptionType == typeof(IOException).FullName);
    }

    [Fact]
    public void RevisitingPreviouslyDecompiledType_HitsRenderCacheWithMinimalAllocations()
    {
        var apk = Target("Template il2cpp android", "Baldi's Basics Classic.arm64-v8a.apk");
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(apk, sink, new WorkspaceOptions { UseBuildBackup = true, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var gcType = Assert.Single(ws.FindTypes("GameControllerScript"));
        var first = ws.Render(gcType, null, CodeView.CSharp);
        Assert.Contains("class GameControllerScript", first, StringComparison.Ordinal);

        // Measure allocations across 20 revisits (bounded LRU cache hit path).
        var allocBefore = GC.GetAllocatedBytesForCurrentThread();
        for (var i = 0; i < 20; i++)
        {
            var revisited = ws.Render(gcType, null, CodeView.CSharp);
            Assert.Same(first, revisited);
        }
        var allocDelta = GC.GetAllocatedBytesForCurrentThread() - allocBefore;
        Assert.True(allocDelta < 16 * 1024, $"Expected < 16 KB allocations for 20 cached revisits, got {allocDelta:N0} bytes.");
    }

    [Fact]
    public void MainViewModel_BuffersPreAttachDiagnosticsAndSyncsOnAttach()
    {
        using var vm = new MainViewModel();
        Assert.Null(vm.Ui);

        // Fire background-like notifications while Ui is null (cold launch before view attach).
        vm.ReportUiDiagnostic(DiagnosticSeverity.Warning, "Cold-launch pre-attach warning");
        vm.RuntimeLog.RecordWarning("ColdLaunchTest", "Pre-attach runtime warning");
        var sample = vm.PerfMonitor.SampleNow(writeCsvIfEnabled: false);
        Assert.NotNull(sample);

        // Observable collections bound to UI controls should not be populated prematurely off-UI-thread.
        Assert.Empty(vm.Diagnostics);
        Assert.Empty(vm.RuntimeLogs);

        vm.Ui = new HeadlessUiServices();
        vm.SyncUiState();

        Assert.Contains(vm.Diagnostics, d => d.Message == "Cold-launch pre-attach warning");
        Assert.Contains(vm.RuntimeLogs, entry => entry.Message == "Pre-attach runtime warning");
        Assert.Contains("CPU:", vm.CpuSummary, StringComparison.Ordinal);
        Assert.Contains("RAM:", vm.RamSummary, StringComparison.Ordinal);
    }

    [Fact]
    public async Task MainViewModel_SearchText_FiltersExpandedTreeByTypeAndMethod_WithAsyncPost()
    {
        var dir = Target("template il2cpp 6000.3 win64");
        var ui = new AsyncHeadlessUiServices();
        using var vm = new MainViewModel { Ui = ui };
        await vm.LoadFolderAsync(dir);
        Assert.NotEmpty(vm.Roots);
        Assert.Contains(vm.Roots, r => r.Assembly?.Name == "Assembly-CSharp");

        // 1. Type-name search (dispatched asynchronously like Avalonia's UI thread)
        vm.SearchText = "CameraScript";
        await vm.CurrentSearchTask;
        await ui.DrainAsync();

        Assert.True(vm.IsSearching);
        var acsTypeRoot = Assert.Single(vm.FilteredRoots, r => r.Assembly?.Name == "Assembly-CSharp");
        Assert.True(acsTypeRoot.IsExpanded);
        var nsTypeNode = Assert.Single(acsTypeRoot.Children);
        Assert.True(nsTypeNode.IsExpanded);
        var camNode = Assert.Single(nsTypeNode.Children, n => n.Kind == NodeKind.Type && n.Type?.Name == "CameraScript");
        Assert.Equal("CameraScript", camNode.Type?.Name);

        // 2. Method-name search
        vm.SearchText = "GetActionKey";
        await vm.CurrentSearchTask;
        await ui.DrainAsync();

        Assert.True(vm.IsSearching);
        var acsMethodRoot = Assert.Single(vm.FilteredRoots, r => r.Assembly?.Name == "Assembly-CSharp");
        Assert.True(acsMethodRoot.IsExpanded);
        var nsMethodNode = Assert.Single(acsMethodRoot.Children);
        Assert.True(nsMethodNode.IsExpanded);
        var inputMgrNode = Assert.Single(nsMethodNode.Children, n => n.Kind == NodeKind.Type && n.Type?.Name == "InputManager");
        Assert.True(inputMgrNode.IsExpanded);
        Assert.Contains(inputMgrNode.Children, m => m.Kind == NodeKind.Method && m.Method?.Name == "GetActionKey");

        // 3. Clearing search restores full assembly tree
        vm.SearchText = "";
        await ui.DrainAsync();
        Assert.False(vm.IsSearching);
        Assert.Empty(vm.FilteredRoots);
        Assert.Contains(vm.Roots, r => r.Assembly?.Name == "Assembly-CSharp");
    }

    [Fact]
    public async Task CompanionFilePicker_ProbesStandaloneInputsAndCancelsCleanly()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cpp-companion-test-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var metaOnly = Path.Combine(tmp, "global-metadata.dat");
            File.WriteAllBytes(metaOnly, [0xAF, 0x1B, 0xB1, 0xFA, 0x1D, 0, 0, 0]);
            Assert.Equal(CompanionFileRequirement.NeedsBinary, GameFolderLocator.ProbeStandaloneFile(metaOnly));

            var binSub = Path.Combine(tmp, "binonly");
            Directory.CreateDirectory(binSub);
            var dllOnly = Path.Combine(binSub, "GameAssembly.dll");
            File.WriteAllBytes(dllOnly, [0x4D, 0x5A, 0x90, 0x00]);
            Assert.Equal(CompanionFileRequirement.NeedsMetadata, GameFolderLocator.ProbeStandaloneFile(dllOnly));

            // When both live together in a folder, no second prompt is needed.
            var pairedDir = Path.Combine(tmp, "paired");
            Directory.CreateDirectory(pairedDir);
            var pairedDll = Path.Combine(pairedDir, "GameAssembly.dll");
            var pairedMeta = Path.Combine(pairedDir, "global-metadata.dat");
            File.WriteAllBytes(pairedDll, [0x4D, 0x5A, 0x90, 0x00]);
            File.WriteAllBytes(pairedMeta, [0xAF, 0x1B, 0xB1, 0xFA, 0x1D, 0, 0, 0]);
            Assert.Equal(CompanionFileRequirement.None, GameFolderLocator.ProbeStandaloneFile(pairedDll));
            Assert.Equal(CompanionFileRequirement.None, GameFolderLocator.ProbeStandaloneFile(pairedMeta));

            // Cancelling the companion dialog aborts cleanly without mutating the loaded workspace state.
            var ui = new TrackingCompanionUiServices();
            using var vm = new MainViewModel { Ui = ui };
            await vm.LoadPathAsync(metaOnly);
            Assert.Equal(1, ui.BinaryPrompts);
            Assert.Equal(0, ui.MetadataPrompts);
            Assert.Equal("No folder loaded", vm.ModeLabel);
            Assert.Contains("cancelled", vm.Status, StringComparison.OrdinalIgnoreCase);

            await vm.LoadPathAsync(dllOnly);
            Assert.Equal(1, ui.BinaryPrompts);
            Assert.Equal(1, ui.MetadataPrompts);
            Assert.Equal("No folder loaded", vm.ModeLabel);
            Assert.Contains("cancelled", vm.Status, StringComparison.OrdinalIgnoreCase);
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, true);
        }
    }

    [Fact]
    public async Task UiServices_DefaultAndroidBridgeMethods_AreNoOps_AndDesktopSolutionExcludesAndroid()
    {
        IUiServices ui = new HeadlessUiServices();
        Assert.Null(await ui.SaveZipFromDirectoryAsync("Export", "out.zip", Path.GetTempPath()));
        ui.CleanupStagedFiles();

        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) return;
        var desktopSlnx = File.ReadAllText(Path.Combine(root, "Il2CppStudio.slnx"));
        var androidSlnx = File.ReadAllText(Path.Combine(root, "Il2CppStudio.Android.slnx"));
        Assert.DoesNotContain("Il2CppStudio.Android.csproj", desktopSlnx, StringComparison.Ordinal);
        Assert.Contains("Il2CppStudio.Android.csproj", androidSlnx, StringComparison.Ordinal);
    }

    private sealed class TrackingCompanionUiServices : IUiServices
    {
        public int BinaryPrompts { get; private set; }
        public int MetadataPrompts { get; private set; }

        public Task<string?> PickFolderAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickBinaryFileAsync(string title) { BinaryPrompts++; return Task.FromResult<string?>(null); }
        public Task<string?> PickMetadataFileAsync(string title) { MetadataPrompts++; return Task.FromResult<string?>(null); }
        public Task<string?> PickKeysetFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<InstalledAndroidApp?> PickInstalledAppAsync() => Task.FromResult<InstalledAndroidApp?>(null);
        public Task<string?> PromptTextAsync(string title, string message, string watermark, bool maskInput = false) => Task.FromResult<string?>(null);
        public Task<string?> SaveFileAsync(string title, string suggestedName, string extension) => Task.FromResult<string?>(null);
        public Task<string?> SaveTextFileAsync(string title, string suggestedName, string extension, string content) => Task.FromResult<string?>(null);
        public Task SetClipboardAsync(string text) => Task.CompletedTask;
        public Task ShowBootConfigDialogAsync(BootConfigViewModel vm) => Task.CompletedTask;
        public void Post(Action action) => action();
    }

    private sealed class AsyncHeadlessUiServices : IUiServices
    {
        private readonly Lock _gate = new();
        private Task _tail = Task.CompletedTask;

        public Task<string?> PickFolderAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickBinaryFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickMetadataFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickKeysetFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<InstalledAndroidApp?> PickInstalledAppAsync() => Task.FromResult<InstalledAndroidApp?>(null);
        public Task<string?> PromptTextAsync(string title, string message, string watermark, bool maskInput = false) => Task.FromResult<string?>(null);
        public Task<string?> SaveFileAsync(string title, string suggestedName, string extension) => Task.FromResult<string?>(null);
        public Task<string?> SaveTextFileAsync(string title, string suggestedName, string extension, string content) => Task.FromResult<string?>(null);
        public Task SetClipboardAsync(string text) => Task.CompletedTask;
        public Task ShowBootConfigDialogAsync(BootConfigViewModel vm) => Task.CompletedTask;

        public void Post(Action action)
        {
            lock (_gate)
                _tail = _tail.ContinueWith(_ => action(), CancellationToken.None, TaskContinuationOptions.None, TaskScheduler.Default);
        }

        public async Task DrainAsync()
        {
            while (true)
            {
                Task snapshot;
                lock (_gate) snapshot = _tail;
                await snapshot;
                lock (_gate)
                {
                    if (ReferenceEquals(_tail, snapshot)) return;
                }
            }
        }
    }

    private sealed class HeadlessUiServices : IUiServices
    {
        public Task<string?> PickFolderAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickBinaryFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickMetadataFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<string?> PickKeysetFileAsync(string title) => Task.FromResult<string?>(null);
        public Task<InstalledAndroidApp?> PickInstalledAppAsync() => Task.FromResult<InstalledAndroidApp?>(null);
        public Task<string?> PromptTextAsync(string title, string message, string watermark, bool maskInput = false) => Task.FromResult<string?>(null);
        public Task<string?> SaveFileAsync(string title, string suggestedName, string extension) => Task.FromResult<string?>(null);
        public Task<string?> SaveTextFileAsync(string title, string suggestedName, string extension, string content) => Task.FromResult<string?>(null);
        public Task SetClipboardAsync(string text) => Task.CompletedTask;
        public Task ShowBootConfigDialogAsync(BootConfigViewModel vm) => Task.CompletedTask;
        public void Post(Action action) => action();
    }
}
