using System.Collections.ObjectModel;
using System.Diagnostics;
using System.Globalization;
using System.Text;
using CommunityToolkit.Mvvm.ComponentModel;
using CommunityToolkit.Mvvm.Input;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.Services;

namespace Il2CppStudio.Gui.ViewModels;

/// <summary>
/// Main window state. All analysis goes through <see cref="Il2CppWorkspace"/> + <see cref="WorkspaceSetup"/>
/// exactly like the CLI; work runs on a background thread serialized by a semaphore (the workspace is single-threaded).
/// </summary>
public sealed partial class MainViewModel : ObservableObject, IDisposable
{
    private const int SearchDebounceMs = 200;
    private const int SelectionDebounceMs = 140;
    private const int MaxSearchResults = 500;

    private readonly SemaphoreSlim _gate = new(1, 1);
    private readonly Serilog.Core.Logger _logger;
    private readonly DiagnosticCollector _sink;
    private readonly RuntimeDiagnosticsLog _runtimeLog;
    private readonly PerformanceMonitorService _perfMonitor;
    private Il2CppWorkspace? _ws;
    private WorkspaceSearchIndex? _searchIndex;
    private CancellationTokenSource? _renderCts;
    private CancellationTokenSource? _searchCts;
    private long _searchGeneration;
    private long _selectionVersion;
    private (long Version, string? Cpp, string? Il, string? Cs) _renderedTabs;
    private int _pendingRuntimeLogRefresh;
    private readonly Lock _pendingDiagnosticsGate = new();
    private readonly List<Diagnostic> _pendingUiDiagnostics = [];
    private volatile bool _disposed;

    public IUiServices? Ui { get; set; }

    public ObservableCollection<TreeNodeViewModel> Roots { get; } = [];
    public ObservableCollection<Diagnostic> Diagnostics { get; } = [];
    public ObservableCollection<string> ExportedResources { get; } = [];
    public ObservableCollection<UsageItemViewModel> Usages { get; } = [];
    public ObservableCollection<RuntimeLogEntry> RuntimeLogs { get; } = [];
    public IReadOnlyList<RuntimeLogFilter> LogFilters { get; } = Enum.GetValues<RuntimeLogFilter>();
    public IReadOnlyList<int> IntervalChoices { get; } = [1, 2, 5, 10, 15, 30, 60];
    public IReadOnlyList<CSharpLanguageVersionOption> CSharpLanguageVersions { get; } = Core.Decompilation.CSharpLanguageVersions.All;

    internal bool PersistUserSettings { get; set; } = true;

    internal RuntimeDiagnosticsLog RuntimeLog => _runtimeLog;
    internal PerformanceMonitorService PerfMonitor => _perfMonitor;
    internal Task CurrentSearchTask { get; private set; } = Task.CompletedTask;

    [ObservableProperty] private string _title = "Il2CppStudio";
    [ObservableProperty] private string _modeLabel = "No folder loaded";
    [ObservableProperty] private string _status = OperatingSystem.IsAndroid()
        ? "Tap File → Load File to open an APK/XAPK/APKS/APKM, iOS IPA/Mach-O, PS4 PKG/PRX, Switch NSP/main, IL2CPP binary, WebGL build, or global-metadata.dat"
        : "Drop or open a game folder, APK/XAPK/APKS/APKM, IPA/Mach-O, PKG/PRX, NSP/main, GameAssembly.dll/.so, WebGL .wasm/asm.js, or global-metadata.dat";
    [ObservableProperty] private string _searchText = "";

    public bool IsAndroid => OperatingSystem.IsAndroid();
    public bool IsDesktop => !OperatingSystem.IsAndroid();
    [ObservableProperty] private bool _isSearching;
    [ObservableProperty] private string _searchSummary = "";
    [ObservableProperty] private IReadOnlyList<TreeNodeViewModel> _searchResults = Array.Empty<TreeNodeViewModel>();
    [ObservableProperty] private IReadOnlyList<TreeNodeViewModel> _filteredRoots = Array.Empty<TreeNodeViewModel>();
    [ObservableProperty] private bool _isBusy;
    [ObservableProperty] private bool _substituteBcl = true;
    [ObservableProperty] private bool _skipBuildBackup;
    [ObservableProperty] private bool _includeAnnotationScripts;
    [ObservableProperty] private bool _sanitizeExportNames = UserSettings.Load().SanitizeExportNames;
    [ObservableProperty] private CSharpLanguageVersionOption _selectedCSharpLanguageVersion = ResolveInitialCSharpVersion();
    [ObservableProperty] private string? _metadataXorKey = UserSettings.Load().MetadataXorKey;
    [ObservableProperty, NotifyPropertyChangedFor(nameof(IsCSharpTabSelected))] private int _selectedCodeTabIndex;

    public bool IsCSharpTabSelected => SelectedCodeTabIndex == 2;

    private static CSharpLanguageVersionOption ResolveInitialCSharpVersion()
    {
        var saved = UserSettings.Load().CSharpLanguageVersion;
        if (!string.IsNullOrWhiteSpace(saved)
            && Core.Decompilation.CSharpLanguageVersions.TryParse(saved, out var parsed))
            return Core.Decompilation.CSharpLanguageVersions.GetOption(parsed);
        return Core.Decompilation.CSharpLanguageVersions.GetOption(
            Core.Decompilation.CSharpLanguageVersions.Default);
    }
    [ObservableProperty] private int _selectedBottomTabIndex;
    [ObservableProperty] private string _usagesSummary = "Right-click a type, method, field, or string literal and choose Find Usages.";
    [ObservableProperty] private UsageItemViewModel? _selectedUsage;
    [ObservableProperty] private TreeNodeViewModel? _selectedNode;
    [ObservableProperty] private TreeNodeViewModel? _selectedTreeNode;
    [ObservableProperty] private TreeNodeViewModel? _selectedSearchNode;
    [ObservableProperty, NotifyPropertyChangedFor(nameof(ContextHasMenu), nameof(ContextHasCode), nameof(ContextIsMethod), nameof(ContextIsAssembly), nameof(ContextCanFindUsages))]
    private TreeNodeViewModel? _contextNode;
    [ObservableProperty] private string _cppText = "";
    [ObservableProperty] private string _ilText = "";
    [ObservableProperty] private string _cSharpText = "";
    [ObservableProperty] private string _inspectionText = "";
    [ObservableProperty] private DiagnosticSeverity _minimumSeverity = DiagnosticSeverity.Information;

    // Debug & Performance Monitor panel properties
    [ObservableProperty] private bool _isDebugPanelOpen;
    [ObservableProperty] private string _cpuSummary = "CPU: 0.0% sys | 0.0% proc";
    [ObservableProperty] private string _ramSummary = "RAM: 0 / 0 MB (0%) | Proc: 0 MB";
    [ObservableProperty] private string _diskSummary = "Disk: 0.0% busy | R 0.00 / W 0.00 MB/s";
    [ObservableProperty] private string _gcSummary = "GC: Gen0 0 | Gen1 0 | Gen2 0 | Threads 0";
    [ObservableProperty] private string _runtimeSummary = "Activity: Idle | Warn 0 | Err 0 | 1stChance 0";
    [ObservableProperty] private string _perfLogFolder = "";
    [ObservableProperty] private bool _isCsvLogging;
    [ObservableProperty] private string _csvLogButtonText = "Start CSV Log";
    [ObservableProperty] private int _perfIntervalSeconds = 5;
    [ObservableProperty] private string _lastGcResultText = "";
    [ObservableProperty] private RuntimeLogFilter _selectedLogFilter = RuntimeLogFilter.All;
    [ObservableProperty] private bool _captureFirstChanceExceptions;

    /// <summary>
    /// Features the GUI does not implement, each with the exact CLI command that performs it
    /// (current game folder substituted when one is loaded). Shown in the UI instead of a
    /// dead end; see <see cref="CliCommandCatalog"/>.
    /// </summary>
    public IReadOnlyList<string> CliOnlyFeatureCommands =>
        CliCommandCatalog.MissingFromGui.Select(e =>
            $"{e.Title}: {CliCommandCatalog.Format(e, CliPlaceholders())}").ToList();

    private Dictionary<string, string> CliPlaceholders() => new()
    {
        ["game"] = _ws?.Files.Root ?? "<game-folder>",
        ["out"] = "<output-dir>",
        ["export"] = "<export-dir>",
        ["census"] = "<export-dir>/census.json",
        ["assembly"] = "<assembly>",
        ["type"] = ContextTarget?.Text ?? "<type>",
        ["method"] = "<method>",
    };

    /// <summary>Shows the exact CLI command for a feature the GUI does not implement.</summary>
    [RelayCommand]
    private void ShowCliCommand(string featureId)
    {
        var entry = CliCommandCatalog.Find(featureId);
        if (entry is null) return;
        var command = CliCommandCatalog.Format(entry, CliPlaceholders());
        Status = $"{entry.Title} is not in the GUI yet. Run: {command}";
        InspectionText = $"{entry.Title}\n\nExact CLI command:\n{command}\n";
    }

    private TreeNodeViewModel? ContextTarget => ContextNode ?? SelectedNode;
    public bool ContextHasMenu => ContextTarget?.HasMenu ?? false;
    public bool ContextHasCode => ContextTarget?.HasCode ?? false;
    public bool ContextIsMethod => ContextTarget?.IsMethod ?? false;
    public bool ContextIsAssembly => ContextTarget?.IsAssembly ?? false;
    public bool ContextCanFindUsages => ContextTarget?.CanFindUsages ?? false;

    public MainViewModel()
    {
        _logger = LoggingSetup.CreateLogger(new LoggingOptions { EnableConsole = false });
        _sink = new DiagnosticCollector(_logger);
        _runtimeLog = new RuntimeDiagnosticsLog();
        _runtimeLog.InstallGlobalHooks();
        if (EnvSwitches.IsOn(EnvSwitches.PerfLog))
            _runtimeLog.StartFileLogging();
        _perfMonitor = new PerformanceMonitorService(_runtimeLog);
        _perfLogFolder = _perfMonitor.LogDirectory;
        _isCsvLogging = _perfMonitor.IsCsvLogging;
        _csvLogButtonText = _isCsvLogging ? "Stop CSV Log" : "Start CSV Log";
        _captureFirstChanceExceptions = _runtimeLog.CaptureFirstChanceExceptions;

        _sink.DiagnosticReported += OnDiagnosticReported;
        _runtimeLog.Changed += OnRuntimeLogChanged;
        _perfMonitor.Sampled += OnPerformanceSampled;
        _perfMonitor.Start();
    }

    private void OnDiagnosticReported(Diagnostic d)
    {
        _runtimeLog.RecordFromDiagnostic(d);
        if (d.Severity < MinimumSeverity) return;
        if (Ui is { } ui)
        {
            ui.Post(() => AddDiagnostic(d));
        }
        else
        {
            lock (_pendingDiagnosticsGate)
            {
                if (_pendingUiDiagnostics.Count >= 20_000)
                    _pendingUiDiagnostics.RemoveAt(0);
                _pendingUiDiagnostics.Add(d);
            }
        }
    }

    public void RecordUnhandledUiException(Exception ex)
    {
        _runtimeLog.RecordError("Dispatcher.UIThread.UnhandledException", ex.Message, ex);
        _sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.StageFailed, ex.Message, null, ex);
    }

    public void SyncUiState()
    {
        if (_disposed) return;

        Diagnostic[]? pending = null;
        lock (_pendingDiagnosticsGate)
        {
            if (_pendingUiDiagnostics.Count > 0)
            {
                pending = [.. _pendingUiDiagnostics];
                _pendingUiDiagnostics.Clear();
            }
        }
        if (pending is not null)
        {
            foreach (var d in pending)
                AddDiagnostic(d);
        }

        if (_perfMonitor.LatestSample is { } latest)
            ApplyPerformanceSample(latest);

        Interlocked.Exchange(ref _pendingRuntimeLogRefresh, 0);
        RefreshRuntimeLogs();
    }

    private void OnRuntimeLogChanged()
    {
        if (_disposed) return;
        if (Interlocked.CompareExchange(ref _pendingRuntimeLogRefresh, 1, 0) != 0) return;
        void Apply()
        {
            Interlocked.Exchange(ref _pendingRuntimeLogRefresh, 0);
            if (!_disposed) RefreshRuntimeLogs();
        }
        if (Ui is { } ui)
            ui.Post(Apply);
        else
            Interlocked.Exchange(ref _pendingRuntimeLogRefresh, 0);
    }

    private void RefreshRuntimeLogs()
    {
        var items = _runtimeLog.Snapshot(SelectedLogFilter);
        RuntimeLogs.Clear();
        for (var i = items.Count - 1; i >= 0; i--)
            RuntimeLogs.Add(items[i]);
    }

    private void OnPerformanceSampled(PerformanceSample s)
    {
        if (_disposed) return;
        if (Ui is { } ui)
            ui.Post(() => ApplyPerformanceSample(s));
    }

    private void ApplyPerformanceSample(PerformanceSample s)
    {
        if (_disposed) return;
        CpuSummary = string.Format(CultureInfo.InvariantCulture,
            "CPU: {0:F1}% sys | {1:F1}% proc | Threads: {2}", s.CpuPercent, s.ProcessCpuPercent, s.Threads);
        RamSummary = string.Format(CultureInfo.InvariantCulture,
            "RAM: {0:F0}/{1:F0} MB ({2:F1}%) | Proc {3:F1} MB (Peak {4:F1}, Heap {5:F1})",
            s.RamUsedMb, s.RamTotalMb, s.RamUsedPercent, s.ThisProcessMb, s.PeakProcessMb, s.ManagedHeapMb);
        DiskSummary = string.Format(CultureInfo.InvariantCulture,
            "Disk: {0:F1}% busy | R {1:F2} / W {2:F2} MB/s | Free {3:F1} GB",
            s.DiskBusyPercent, s.DiskReadMbPerSec, s.DiskWriteMbPerSec, s.DiskFreeGb);
        GcSummary = string.Format(CultureInfo.InvariantCulture,
            "GC: Gen0 {0} | Gen1 {1} | Gen2 {2} | Priv {3:F1} MB",
            s.GcGen0, s.GcGen1, s.GcGen2, s.PrivateBytesMb);
        RuntimeSummary = string.Format(CultureInfo.InvariantCulture,
            "Activity: {0} | Warn {1} | Err {2} | 1stChance {3}",
            s.Activity, s.Warnings, s.Errors, s.FirstChanceExceptions);
    }

    partial void OnPerfIntervalSecondsChanged(int value)
    {
        var clamped = Math.Clamp(value, 1, 60);
        if (clamped != value)
        {
            PerfIntervalSeconds = clamped;
            return;
        }
        _perfMonitor.IntervalSeconds = clamped;
    }

    partial void OnCaptureFirstChanceExceptionsChanged(bool value)
    {
        _runtimeLog.CaptureFirstChanceExceptions = value;
    }

    partial void OnSelectedLogFilterChanged(RuntimeLogFilter value) => RefreshRuntimeLogs();

    [RelayCommand]
    private void ToggleDebugPanel()
    {
        IsDebugPanelOpen = !IsDebugPanelOpen;
        if (IsDebugPanelOpen)
        {
            _perfMonitor.SampleNow(writeCsvIfEnabled: false);
            RefreshRuntimeLogs();
        }
    }

    [RelayCommand]
    private void ToggleCsvLogging()
    {
        if (_perfMonitor.IsCsvLogging)
        {
            _perfMonitor.StopCsvLogging();
            _runtimeLog.StopFileLogging();
            IsCsvLogging = false;
            CsvLogButtonText = "Start CSV Log";
            Status = "Stopped performance CSV logging.";
        }
        else
        {
            try
            {
                _perfMonitor.StartCsvLogging();
                _runtimeLog.StartFileLogging(_perfMonitor.LogDirectory);
                IsCsvLogging = true;
                CsvLogButtonText = "Stop CSV Log";
                _perfMonitor.SampleNow(writeCsvIfEnabled: true);
                Status = $"CSV performance log writing to {_perfMonitor.LogDirectory}.";
            }
            catch (Exception ex)
            {
                _perfMonitor.StopCsvLogging();
                _runtimeLog.StopFileLogging();
                IsCsvLogging = false;
                CsvLogButtonText = "Start CSV Log";
                _runtimeLog.RecordWarning("MainViewModel.ToggleCsvLogging", ex.Message, ex);
                Status = $"Could not start CSV logging: {ex.Message}";
            }
        }
    }

    [RelayCommand]
    private void OpenPerfLogFolder()
    {
        try
        {
            var dir = _perfMonitor.LogDirectory;
            Directory.CreateDirectory(dir);
            if (OperatingSystem.IsAndroid())
            {
                Status = $"Perf logs: {dir}";
                return;
            }
            Process.Start(new ProcessStartInfo(dir) { UseShellExecute = true });
            Status = $"Opened log folder: {dir}";
        }
        catch (Exception ex)
        {
            _runtimeLog.RecordWarning("MainViewModel.OpenPerfLogFolder", ex.Message, ex);
            Status = $"Could not open log folder: {ex.Message}";
        }
    }

    [RelayCommand]
    private void ForceGc()
    {
        var (before, after, freed) = _perfMonitor.ForceGcCompactLoh();
        LastGcResultText = string.Format(CultureInfo.InvariantCulture,
            "GC freed {0:F1} MB ({1:F1} → {2:F1} MB)", freed, before, after);
        Status = LastGcResultText;
    }

    [RelayCommand]
    private async Task ClearCache()
    {
        await RunBusy("Clearing caches…", () =>
        {
            _ws?.ClearCaches();
        }, activity: "Idle");
        _renderedTabs = (0, null, null, null);
        Status = "Cleared decompiler and stub assembly caches.";
    }

    [RelayCommand]
    private async Task CopyPerfSnapshot()
    {
        if (Ui is null) return;
        var sample = _perfMonitor.SampleNow(writeCsvIfEnabled: false);
        await Ui.SetClipboardAsync(PerformanceMonitorService.FormatSnapshotText(sample));
        Status = "Copied performance snapshot to clipboard.";
    }

    [RelayCommand]
    private void ClearRuntimeLogs()
    {
        _runtimeLog.Clear();
        RefreshRuntimeLogs();
        Status = "Cleared runtime diagnostics log.";
    }

    [RelayCommand]
    private async Task CopyRuntimeLogs()
    {
        if (Ui is null) return;
        await Ui.SetClipboardAsync(_runtimeLog.FormatText(SelectedLogFilter));
        Status = "Copied runtime logs to clipboard.";
    }

    public void ReportUiDiagnostic(DiagnosticSeverity severity, string message, Exception? ex = null)
    {
        switch (severity)
        {
            case DiagnosticSeverity.Error:
                _sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.SyntaxHighlightingStatus, message, null, ex);
                break;
            case DiagnosticSeverity.Warning:
                _sink.Warn(DiagnosticCategory.Workspace, DiagnosticCodes.SyntaxHighlightingStatus, message, null, ex);
                break;
            default:
                _sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.SyntaxHighlightingStatus, message, null);
                break;
        }
    }

    private void AddDiagnostic(Diagnostic d)
    {
        Diagnostics.Add(d);
        if (Diagnostics.Count > 20_000) Diagnostics.RemoveAt(0);
    }

    // ------------------------------------------------------------------ File menu

    [RelayCommand]
    private async Task LoadFolder()
    {
        if (Ui is null) return;
        var folder = await Ui.PickFolderAsync("Select an IL2CPP game folder");
        if (folder is not null) await LoadFolderAsync(folder);
    }

    [RelayCommand]
    private async Task LoadFile()
    {
        if (Ui is null) return;
        var file = await Ui.PickFileAsync("Load IL2CPP File (APK/XAPK/APKS/APKM, iOS IPA/Mach-O, PS4 PKG/PRX, Switch NSP/main, GameAssembly.dll/.so, WebGL, global-metadata.dat)");
        if (file is null) return;
        await LoadPathAsync(file);
    }

    [RelayCommand]
    private async Task LoadInstalledApp()
    {
        if (Ui is null) return;
        var app = await Ui.PickInstalledAppAsync();
        if (app is null) return;
        await LoadFolderAsync(
            app.BaseApkPath,
            switchKeysetPath: null,
            ps4Passcode: null,
            additionalApkPaths: app.SplitApkPaths,
            nativeLibraryDir: app.NativeLibraryDir);
    }

    public async Task LoadPathAsync(string path)
    {
        if (Ui is null || string.IsNullOrWhiteSpace(path)) return;

        string? keysetPath = null;
        string? ps4Passcode = null;

        if (SwitchNspExtractor.IsNspPath(path) && SwitchNspExtractor.RequiresKeyset(path))
        {
            var settings = UserSettings.Load();
            keysetPath = SwitchKeySet.ResolveDefaultPath(settings.SwitchKeysetPath);
            if (keysetPath is null)
            {
                keysetPath = await Ui.PickKeysetFileAsync("Select Nintendo Switch keyset (prod.keys / dev.keys)");
                if (keysetPath is null) return;
                // Never persist a materialized temp copy of key material; it is deleted after load.
                if (!PickedTempFile.IsPickedCopy(keysetPath))
                {
                    settings.SwitchKeysetPath = keysetPath;
                    settings.Save();
                }
            }
        }
        else if (Ps4PkgExtractor.IsPkgPath(path) && Ps4PkgExtractor.NeedsUserKey(path))
        {
            ps4Passcode = await Ui.PromptTextAsync(
                "PS4 Package Key Required",
                "This PS4 .pkg is encrypted with a non-default key. Enter a 64-character hex EKPFS key or 32-character passcode:",
                "64-hex EKPFS or 32-char passcode", maskInput: true);
            if (string.IsNullOrWhiteSpace(ps4Passcode)) return;
        }

        string? explicitBinaryPath = null;
        string? explicitMetadataPath = null;
        switch (GameFolderLocator.ProbeStandaloneFile(path))
        {
            case CompanionFileRequirement.NeedsBinary:
                explicitBinaryPath = await Ui.PickBinaryFileAsync(
                    "Select matching IL2CPP binary (GameAssembly.dll, GameAssembly.so, libil2cpp.so, Mach-O, PRX, main, WebGL)");
                if (string.IsNullOrWhiteSpace(explicitBinaryPath))
                {
                    Status = "Load cancelled — matching IL2CPP binary was not selected.";
                    return;
                }
                break;
            case CompanionFileRequirement.NeedsMetadata:
                explicitMetadataPath = await Ui.PickMetadataFileAsync(
                    "Select matching global-metadata.dat");
                if (string.IsNullOrWhiteSpace(explicitMetadataPath))
                {
                    Status = "Load cancelled — matching global-metadata.dat was not selected.";
                    return;
                }
                break;
        }

        try
        {
            await LoadFolderAsync(path, keysetPath, ps4Passcode,
                explicitBinaryPath: explicitBinaryPath,
                explicitMetadataPath: explicitMetadataPath);
        }
        finally
        {
            // Key-material temp copies live only for the load that needed them.
            PickedTempFile.TryDeletePickedCopy(keysetPath);
        }
    }

    public Task LoadFolderAsync(string folder) => LoadFolderAsync(folder, null, null);

    public async Task LoadFolderAsync(
        string folder,
        string? switchKeysetPath,
        string? ps4Passcode,
        IReadOnlyList<string>? additionalApkPaths = null,
        string? nativeLibraryDir = null,
        string? explicitBinaryPath = null,
        string? explicitMetadataPath = null,
        ulong? codeRegistrationVa = null,
        ulong? metadataRegistrationVa = null)
    {
        CancelSearch();
        CancelRender();

        SelectedTreeNode = null;
        SelectedSearchNode = null;
        SelectedNode = null;
        ContextNode = null;
        SelectedUsage = null;
        Usages.Clear();
        UsagesSummary = "Right-click a type, method, field, or string literal and choose Find Usages.";
        IsSearching = false;
        SearchSummary = "";
        SearchResults = Array.Empty<TreeNodeViewModel>();
        ReleaseNodes(FilteredRoots);
        FilteredRoots = Array.Empty<TreeNodeViewModel>();
        SearchText = "";
        ReleaseTree();

        await RunBusy($"Loading {folder}…", () =>
        {
            _searchIndex = null;
            _ws?.Dispose();
            _ws = null;
            var ws = Il2CppWorkspace.Load(folder, _sink, new WorkspaceOptions
            {
                SubstituteBcl = SubstituteBcl,
                UseBuildBackup = !SkipBuildBackup,
                SwitchKeysetPath = switchKeysetPath,
                Ps4PkgPasscode = ps4Passcode,
                AdditionalApkPaths = additionalApkPaths,
                NativeLibraryDir = nativeLibraryDir,
                MetadataXorKey = string.IsNullOrWhiteSpace(MetadataXorKey) ? null : MetadataXorKey,
                ExplicitBinaryPath = explicitBinaryPath,
                ExplicitMetadataPath = explicitMetadataPath,
                CodeRegistrationVa = codeRegistrationVa,
                MetadataRegistrationVa = metadataRegistrationVa,
                CSharpLanguageVersion = SelectedCSharpLanguageVersion.Version,
            });
            WorkspaceSetup.Attach(ws);
            _searchIndex = WorkspaceSearchIndex.Build(ws.Model);
            _ws = ws;
        }, activity: "Loading");
        if (_ws is null) return;
        ModeLabel = _ws.ModeLabel;
        Title = $"Il2CppStudio — {_ws.Files.Root}";
        InspectionText = BuildInspectionText(_ws);
        PopulateRoots();
        Status = $"{_ws.ModeLabel}  {_ws.Model.Statistics.Types:N0} types, {_ws.Model.Statistics.Methods:N0} methods.";

        // Non-intrusive fallback prompt only when auto-registration failed on an unencrypted binary.
        if (Ui is not null
            && codeRegistrationVa is null && metadataRegistrationVa is null
            && _ws.Binary is not null
            && _ws.Binary is not Core.Binary.MachOBinaryImage { IsEncrypted: true }
            && _ws.Registration is { IsComplete: false })
        {
            var rawOverrides = await Ui.PromptTextAsync(
                "Registration Pointers Not Found",
                "Auto-scan could not locate CodeRegistration / MetadataRegistration. Optionally enter hex VAs as 'CodeRegVA, MetadataRegVA' (or Cancel to continue in metadata-only mode):",
                "0xCodeRegVA, 0xMetadataRegVA");
            if (!string.IsNullOrWhiteSpace(rawOverrides))
            {
                var parts = rawOverrides.Split([',', ';', ' '], StringSplitOptions.RemoveEmptyEntries | StringSplitOptions.TrimEntries);
                if (parts.Length == 2
                    && Il2CppWorkspace.TryParseHexAddress(parts[0], out var crVa)
                    && Il2CppWorkspace.TryParseHexAddress(parts[1], out var mrVa))
                {
                    await LoadFolderAsync(folder, switchKeysetPath, ps4Passcode, additionalApkPaths, nativeLibraryDir,
                        explicitBinaryPath, explicitMetadataPath, crVa, mrVa);
                }
                else
                {
                    Status = "Invalid manual registration VAs (expected two hex addresses separated by a comma).";
                }
            }
        }
    }

    [RelayCommand]
    private async Task SetMetadataXorKey()
    {
        if (Ui is null) return;
        var input = await Ui.PromptTextAsync(
            "Set Metadata XOR Key",
            "Optional hex XOR key (e.g. 5A or DEADBEEF) for custom encrypted global-metadata.dat. Leave blank to auto-detect:",
            "5A or DEADBEEF (optional)", maskInput: true);
        if (input is null) return;
        var trimmed = input.Trim();
        if (trimmed.Length == 0)
        {
            MetadataXorKey = null;
            Status = "Cleared custom metadata XOR key (auto-detection active).";
            return;
        }
        if (!MetadataDecryptor.TryParseHexKey(trimmed, out _, out var err))
        {
            Status = err ?? "Invalid hex XOR key.";
            return;
        }
        MetadataXorKey = trimmed;
        // Session-only: never echoed, never persisted to plaintext settings.
        Status = "Metadata XOR key set for this session.";
    }

    private async Task RunDirectoryExportAsync(string title, string zipBaseName, Func<string, Task<string?>> exportToDir)
    {
        if (_ws is null || Ui is null) return;
        if (!OperatingSystem.IsAndroid())
        {
            var dir = await Ui.PickFolderAsync(title);
            if (dir is null) return;
            var desktopStatus = await exportToDir(dir);
            if (desktopStatus is not null) Status = desktopStatus;
            return;
        }

        var stageDir = Path.Combine(Path.GetTempPath(), "Il2CppStudio", "export", Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(stageDir);
        try
        {
            var summaryStatus = await exportToDir(stageDir);
            if (summaryStatus is null) return;
            var zipName = $"{WorkspaceSerializer.Sanitize(zipBaseName)}.zip";
            var saved = await Ui.SaveZipFromDirectoryAsync(title, zipName, stageDir);
            Status = saved is not null
                ? $"{summaryStatus} (saved archive: {saved})"
                : "Export cancelled.";
        }
        finally
        {
            try
            {
                if (Directory.Exists(stageDir)) Directory.Delete(stageDir, recursive: true);
            }
            catch
            {
                // Best-effort export staging cleanup.
            }
        }
    }

    [RelayCommand]
    private Task ExportAll() => RunDirectoryExportAsync("Export all to…", "Il2CppStudio-Export", async dir =>
    {
        ExportSummary? summary = null;
        await RunBusy("Exporting…", () => summary = ExportService.ExportAll(_ws!, dir, includeIl: true,
            progress: new Progress<string>(m => Ui?.Post(() => Status = m)), includeScripts: IncludeAnnotationScripts,
            options: new ExportOptions
            {
                CSharpLanguageVersion = SelectedCSharpLanguageVersion.Version,
                SanitizeNames = SanitizeExportNames,
            }), activity: "Exporting");
        if (summary is null) return null;
        ShowArtifacts(summary.Artifacts);
        return $"Exported {summary.Assemblies.Count} assemblies to {dir} in {summary.Elapsed.TotalSeconds:F1}s. " +
            $"Census: {summary.CensusEmptySilent:N0} empty-silent, {summary.CensusPartial:N0} partial, " +
            $"{summary.CensusMarkerOnly:N0} marker-only, {summary.CensusStub:N0} stub, {summary.CensusIntrinsics:N0} intrinsics (census.json).";
    });

    [RelayCommand]
    private Task ExportScripts() => RunDirectoryExportAsync("Export IDA Pro & Ghidra scripts to…", "Il2CppStudio-Scripts", async dir =>
    {
        ScriptExportSummary? summary = null;
        await RunBusy("Generating annotation scripts…", () => summary = AnnotationScriptExporter.Export(_ws!, dir), activity: "Exporting");
        return summary is null
            ? null
            : $"Exported scripts, il2cpp.h ({summary.StructCount:N0} structs) & JSON sidecars ({summary.MethodCount:N0} methods, {summary.StringLiteralCount:N0} strings) to {dir}.";
    });

    /// <summary>Sidebar right-click on an assembly: export just that project (optionally with its reference closure).</summary>
    public Task ExportAssemblyAsync(TreeNodeViewModel node, bool withReferences)
    {
        if (_ws is null || Ui is null || node.Assembly is not { } asm) return Task.CompletedTask;
        var suffix = withReferences ? "-with-refs" : "";
        return RunDirectoryExportAsync(
            $"Export {asm.Name}{(withReferences ? " + references" : "")} to…",
            $"{asm.Name}{suffix}",
            async dir =>
            {
                var set = withReferences ? AssemblyClosure.Of(_ws!.Model, asm) : [asm];
                ExportSummary? summary = null;
                await RunBusy($"Exporting {asm.Name}…", () => summary = ExportService.ExportAll(_ws!, dir, includeIl: true,
                    AssemblyClosure.Filter(set), new Progress<string>(m => Ui?.Post(() => Status = m)), includeScripts: IncludeAnnotationScripts,
                    options: new ExportOptions
                    {
                        CSharpLanguageVersion = SelectedCSharpLanguageVersion.Version,
                        SanitizeNames = SanitizeExportNames,
                    }), activity: "Exporting");
                if (summary is null) return null;
                ShowArtifacts(summary.Artifacts);
                return $"Exported {summary.Assemblies.Count} assemblies ({string.Join(", ", set.Select(a => a.Name).Take(6))}{(set.Count > 6 ? ", …" : "")}) to {dir} in {summary.Elapsed.TotalSeconds:F1}s. " +
                    $"Census: {summary.CensusEmptySilent:N0} empty-silent, {summary.CensusPartial:N0} partial, {summary.CensusIntrinsics:N0} intrinsics (census.json).";
            });
    }

    // ------------------------------------------------------------------ Tools menu

    [RelayCommand]
    private async Task ConfigureBootFlags()
    {
        if (_ws is null || Ui is null) return;
        await Ui.ShowBootConfigDialogAsync(new BootConfigViewModel(_ws.Files.Root, _sink));
    }

    [RelayCommand]
    private Task ExportResources() => RunDirectoryExportAsync("Export resources to…", "Il2CppStudio-Resources", async dir =>
    {
        SerializationSummary? s = null;
        await RunBusy("Exporting resources…", () => s = _ws!.ExportArtifacts(dir));
        if (s is null) return null;
        ShowArtifacts(s);
        return $"{s.Resources} resources, {s.StringLiterals:N0} string literals exported to {dir}.";
    });

    [RelayCommand]
    private async Task CopyMcpConfig()
    {
        if (OperatingSystem.IsAndroid() || Ui is null) return;
        var (cliPath, found) = McpConfigBuilder.ResolveCliPath();
        var json = McpConfigBuilder.BuildJson(cliPath);
        await Ui.SetClipboardAsync(json);
        Status = found
            ? $"Copied MCP config to clipboard ({cliPath})."
            : "Copied MCP config to clipboard (il2cppstudio not found nearby — update \"command\" to your CLI path).";
    }

    private void ShowArtifacts(SerializationSummary s)
    {
        ExportedResources.Clear();
        foreach (var f in s.Files) ExportedResources.Add(f);
    }

    partial void OnSubstituteBclChanged(bool value)
    {
        if (_ws is null) return;
        _ws.SubstituteBcl = value;
        Status = value ? "Substitute BCL (Clean/Fast)" : "Pure Native View";
        _renderedTabs = (0, null, null, null);
        if (SelectedNode?.Type is not null)
            TriggerRender(SelectedNode, isTabSwitch: true);
    }

    partial void OnSelectedCSharpLanguageVersionChanged(CSharpLanguageVersionOption value)
    {
        if (value is null) return;
        if (PersistUserSettings)
        {
            var settings = UserSettings.Load();
            settings.CSharpLanguageVersion = value.CliToken;
            settings.Save();
        }
        if (_ws is null)
        {
            Status = $"C# language version: {value.DisplayName}";
            return;
        }
        _ws.CSharpLanguageVersion = value.Version;
        _renderedTabs.Cs = null;
        Status = $"C# language version: {value.DisplayName}";
        if (SelectedNode?.Type is not null && ActiveCodeView == CodeView.CSharp)
            TriggerRender(SelectedNode, isTabSwitch: true);
    }

    partial void OnSanitizeExportNamesChanged(bool value)
    {
        if (PersistUserSettings)
        {
            var settings = UserSettings.Load();
            settings.SanitizeExportNames = value;
            settings.Save();
        }
        Status = value
            ? "Export will sanitize obfuscated names and emit name-map.tsv."
            : "Export will preserve original identifier names.";
    }

    // ------------------------------------------------------------------ tree & filtered search

    partial void OnSearchTextChanged(string value)
    {
        var filter = value?.Trim() ?? "";
        if (filter.Length == 0 || _searchIndex is not { } index)
        {
            CancelSearch();
            ClearSearchState();
            return;
        }

        var generation = Interlocked.Increment(ref _searchGeneration);
        var cts = ReplaceSearchCts();
        CurrentSearchTask = RunDebouncedSearchAsync(index, filter, cts, generation);
    }

    private CancellationTokenSource ReplaceSearchCts()
    {
        var cts = new CancellationTokenSource();
        var old = Interlocked.Exchange(ref _searchCts, cts);
        if (old is not null)
        {
            try { old.Cancel(); } catch (ObjectDisposedException) { }
        }
        return cts;
    }

    private void CancelSearch()
    {
        Interlocked.Increment(ref _searchGeneration);
        var old = Interlocked.Exchange(ref _searchCts, null);
        if (old is not null)
        {
            try { old.Cancel(); } catch (ObjectDisposedException) { }
        }
    }

    private void ClearSearchState()
    {
        SelectedSearchNode = null;
        if (ContextNode?.Subtitle is not null) ContextNode = null;
        IsSearching = false;
        SearchSummary = "";
        SearchResults = Array.Empty<TreeNodeViewModel>();
        ReleaseNodes(FilteredRoots);
        FilteredRoots = Array.Empty<TreeNodeViewModel>();
    }

    private static void ReleaseNodes(IReadOnlyList<TreeNodeViewModel> nodes)
    {
        foreach (var node in nodes)
            node.ReleaseChildren();
    }

    private async Task RunDebouncedSearchAsync(WorkspaceSearchIndex index, string filter, CancellationTokenSource cts, long generation)
    {
        var token = cts.Token;
        try
        {
            await Task.Delay(SearchDebounceMs, token);
            var ws = _ws;
            if (ws is null || token.IsCancellationRequested || generation != Volatile.Read(ref _searchGeneration)) return;

            var result = await Task.Run(() => index.Search(filter, MaxSearchResults, token), token);
            if (token.IsCancellationRequested || generation != Volatile.Read(ref _searchGeneration)) return;

            var nodes = new TreeNodeViewModel[result.Matches.Count];
            for (var i = 0; i < result.Matches.Count; i++)
            {
                if ((i & 63) == 0) token.ThrowIfCancellationRequested();
                var m = result.Matches[i];
                if (m.Method is { } method)
                {
                    var rva = ws.GetMethodRva(method);
                    var text = rva != 0 ? $"{method.DisplaySignature}  @0x{rva:X}" : method.DisplaySignature;
                    nodes[i] = new TreeNodeViewModel(NodeKind.Method, text)
                    {
                        Assembly = m.Assembly,
                        Type = m.Type,
                        Method = method,
                        Subtitle = $"{m.Type.FullName}  [{m.Assembly.Name}]",
                    };
                }
                else
                {
                    var sub = m.Type.DeclaringType is { } decl
                        ? $"{decl.FullName}  [{m.Assembly.Name}]"
                        : string.IsNullOrEmpty(m.Type.Namespace) ? m.Assembly.Name : $"{m.Type.Namespace}  [{m.Assembly.Name}]";
                    nodes[i] = new TreeNodeViewModel(NodeKind.Type, m.Type.DisplayName)
                    {
                        Assembly = m.Assembly,
                        Type = m.Type,
                        Subtitle = sub,
                    };
                }
            }

            if (token.IsCancellationRequested || generation != Volatile.Read(ref _searchGeneration)) return;

            var filteredTree = BuildFilteredTree(ws, result.Matches, filter, token);
            if (token.IsCancellationRequested || generation != Volatile.Read(ref _searchGeneration)) return;

            var summary = result.IsTruncated
                ? $"Showing {nodes.Length:N0} of {result.TotalMatches:N0} matches — refine search"
                : $"{nodes.Length:N0} match{(nodes.Length == 1 ? "" : "es")}";

            void Apply()
            {
                if (_disposed || generation != Volatile.Read(ref _searchGeneration) || !ReferenceEquals(_ws, ws)) return;
                SelectedSearchNode = null;
                SearchSummary = summary;
                SearchResults = nodes;
                ReleaseNodes(FilteredRoots);
                FilteredRoots = filteredTree;
                IsSearching = true;
            }

            if (Ui is { } ui) ui.Post(Apply);
            else Apply();
        }
        catch (OperationCanceledException)
        {
        }
        catch (ObjectDisposedException)
        {
        }
        catch (Exception ex)
        {
            _runtimeLog.RecordError("MainViewModel.Search", ex.Message, ex);
        }
        finally
        {
            Interlocked.CompareExchange(ref _searchCts, null, cts);
            cts.Dispose();
        }
    }

    private TreeNodeViewModel[] BuildFilteredTree(Il2CppWorkspace ws, IReadOnlyList<SearchMatch> matches, string filter, CancellationToken ct)
    {
        var strNodes = FindMatchingStringNodes(ws, filter, ct);
        if (matches.Count == 0 && strNodes.Count == 0) return [];

        var asmList = new List<AssemblyModel>();
        var nsByAsm = new Dictionary<AssemblyModel, List<(string NsName, List<TypeModel> RootTypes)>>();
        var nsLookup = new Dictionary<(AssemblyModel, string), List<TypeModel>>();
        var methodsByType = new Dictionary<TypeModel, List<MethodModel>>();
        var nestedByType = new Dictionary<TypeModel, List<TypeModel>>();
        var seenTypes = new HashSet<TypeModel>();

        void EnsureTypeChain(AssemblyModel asm, TypeModel t)
        {
            if (!seenTypes.Add(t)) return;
            if (t.DeclaringType is { } parent)
            {
                EnsureTypeChain(asm, parent);
                if (!nestedByType.TryGetValue(parent, out var list))
                    nestedByType[parent] = list = [];
                list.Add(t);
            }
            else
            {
                var nsName = string.IsNullOrEmpty(t.Namespace) ? "-" : t.Namespace;
                if (!nsLookup.TryGetValue((asm, nsName), out var roots))
                {
                    roots = [];
                    nsLookup[(asm, nsName)] = roots;
                    if (!nsByAsm.TryGetValue(asm, out var asmNs))
                    {
                        asmNs = [];
                        nsByAsm[asm] = asmNs;
                        asmList.Add(asm);
                    }
                    asmNs.Add((nsName, roots));
                }
                roots.Add(t);
            }
        }

        for (var i = 0; i < matches.Count; i++)
        {
            if ((i & 63) == 0) ct.ThrowIfCancellationRequested();
            var m = matches[i];
            EnsureTypeChain(m.Assembly, m.Type);
            if (m.Method is { } method)
            {
                if (!methodsByType.TryGetValue(m.Type, out var mlist))
                    methodsByType[m.Type] = mlist = [];
                mlist.Add(method);
            }
        }

        TreeNodeViewModel BuildTypeNode(AssemblyModel asm, TypeModel t)
        {
            nestedByType.TryGetValue(t, out var nested);
            methodsByType.TryGetValue(t, out var methods);
            if (nested is null && methods is null)
                return TypeNode(t);

            var children = new List<TreeNodeViewModel>((nested?.Count ?? 0) + (methods?.Count ?? 0));
            if (nested is not null)
            {
                foreach (var nt in nested)
                    children.Add(BuildTypeNode(asm, nt));
            }
            if (methods is not null)
            {
                foreach (var method in methods)
                {
                    var rva = ws.GetMethodRva(method);
                    var text = $"{method.DisplaySignature}{(rva != 0 ? $"  @0x{rva:X}" : "")}";
                    children.Add(new TreeNodeViewModel(NodeKind.Method, text) { Assembly = asm, Type = t, Method = method });
                }
            }
            return new TreeNodeViewModel(NodeKind.Type, t.DisplayName, children, isExpanded: true) { Assembly = asm, Type = t };
        }

        var extra = strNodes.Count > 0 ? 1 : 0;
        var result = new TreeNodeViewModel[asmList.Count + extra];
        for (var a = 0; a < asmList.Count; a++)
        {
            var asm = asmList[a];
            var nsEntries = nsByAsm[asm];
            var nsNodes = new TreeNodeViewModel[nsEntries.Count];
            for (var n = 0; n < nsEntries.Count; n++)
            {
                var (nsName, rootTypes) = nsEntries[n];
                var typeNodes = new TreeNodeViewModel[rootTypes.Count];
                for (var t = 0; t < rootTypes.Count; t++)
                    typeNodes[t] = BuildTypeNode(asm, rootTypes[t]);
                nsNodes[n] = new TreeNodeViewModel(NodeKind.Namespace, nsName, typeNodes, isExpanded: true);
            }
            var bcl = ws.SubstituteBcl && Core.Decompilation.BclReferenceProvider.IsBclAssembly(asm.Name);
            var asmLabel = $"{asm.Name} ({asm.Version}){(bcl ? "  [BCL]" : "")}";
            result[a] = new TreeNodeViewModel(NodeKind.Assembly, asmLabel, nsNodes, isExpanded: true) { Assembly = asm };
        }
        if (strNodes.Count > 0)
            result[^1] = new TreeNodeViewModel(NodeKind.Namespace, $"String Literals ({strNodes.Count})", strNodes, isExpanded: true);
        return result;
    }

    private static List<TreeNodeViewModel> FindMatchingStringNodes(Il2CppWorkspace ws, string filter, CancellationToken ct)
    {
        var list = new List<TreeNodeViewModel>();
        if (filter.Length < 2) return list;
        const int maxStringNodes = 50;
        var count = ws.Metadata.StringLiterals.Length;
        for (var i = 0; i < count && list.Count < maxStringNodes; i++)
        {
            if ((i & 511) == 0) ct.ThrowIfCancellationRequested();
            var val = ws.Metadata.GetStringLiteral(i);
            if (!val.Contains(filter, StringComparison.OrdinalIgnoreCase)) continue;
            var preview = NativeSymbolizer.Escape(val);
            list.Add(new TreeNodeViewModel(NodeKind.StringLiteral, $"[{i}] \"{preview}\"")
            {
                StringLiteralIndex = i,
                StringLiteralValue = val,
            });
        }
        return list;
    }

    private void ReleaseTree()
    {
        foreach (var root in Roots)
            root.ReleaseChildren();
        Roots.Clear();
    }

    private void PopulateRoots()
    {
        ReleaseTree();
        if (_ws is null) return;
        foreach (var asm in _ws.Model.Assemblies.OrderBy(a => a.Name, StringComparer.OrdinalIgnoreCase))
            Roots.Add(AssemblyNode(asm));
    }

    private TreeNodeViewModel AssemblyNode(AssemblyModel asm)
    {
        var bcl = _ws!.SubstituteBcl && Core.Decompilation.BclReferenceProvider.IsBclAssembly(asm.Name);
        return new TreeNodeViewModel(NodeKind.Assembly, $"{asm.Name} ({asm.Version}){(bcl ? "  [BCL]" : "")}", () =>
        {
            return asm.Namespaces.Select(ns => new TreeNodeViewModel(
                NodeKind.Namespace,
                ns.Name.Length == 0 ? "-" : ns.Name,
                () => ns.Types.Select(TypeNode)));
        }) { Assembly = asm };
    }

    private TreeNodeViewModel TypeNode(TypeModel t) =>
        new(NodeKind.Type, t.DisplayName, () => TypeChildren(t)) { Type = t };

    private IEnumerable<TreeNodeViewModel> TypeChildren(TypeModel t)
    {
        foreach (var n in t.NestedTypes) yield return TypeNode(n);
        foreach (var m in t.Methods)
        {
            var rva = _ws!.GetMethodRva(m);
            yield return new TreeNodeViewModel(NodeKind.Method, $"{m.DisplaySignature}{(rva != 0 ? $"  @0x{rva:X}" : "")}") { Type = t, Method = m };
        }
        foreach (var p in t.Properties) yield return new TreeNodeViewModel(NodeKind.Property, p.Name) { Type = t };
        foreach (var f in t.Fields) yield return new TreeNodeViewModel(NodeKind.Field, $"{f.Name} : {_ws!.Names.CSharpName(f.TypeIndex)}") { Type = t, Field = f };
        foreach (var e in t.Events) yield return new TreeNodeViewModel(NodeKind.Event, e.Name) { Type = t };
    }

    partial void OnSelectedTreeNodeChanged(TreeNodeViewModel? value)
    {
        if (value is not null) SelectedNode = value;
    }

    partial void OnSelectedSearchNodeChanged(TreeNodeViewModel? value)
    {
        if (value is not null) SelectedNode = value;
    }

    partial void OnSelectedNodeChanged(TreeNodeViewModel? value)
    {
        if (value is { Kind: NodeKind.StringLiteral, StringLiteralIndex: { } sIdx, StringLiteralValue: { } sVal })
        {
            Status = $"String [{sIdx}] \"{NativeSymbolizer.Escape(sVal)}\" — right-click → Find Usages";
            return;
        }
        TriggerRender(value, isTabSwitch: false);
    }

    partial void OnSelectedUsageChanged(UsageItemViewModel? value) => NavigateToUsage(value);

    public void NavigateToUsage(UsageItemViewModel? usage)
    {
        if (_ws is null || usage?.TargetType is null) return;
        var label = usage.TargetMethod is null
            ? usage.TargetType.DisplayName
            : $"{usage.TargetMethod.DisplaySignature}{(usage.SiteRva != 0 ? $"  @0x{usage.SiteRva:X}" : "")}";
        SelectedNode = new TreeNodeViewModel(usage.TargetMethod is null ? NodeKind.Type : NodeKind.Method, label)
        {
            Type = usage.TargetType,
            Method = usage.TargetMethod,
        };
    }

    partial void OnSelectedCodeTabIndexChanged(int value)
    {
        if (SelectedNode?.Type is null) return;
        var ver = Volatile.Read(ref _selectionVersion);
        if (_renderedTabs.Version == ver)
        {
            var cached = ActiveCodeView switch
            {
                CodeView.Cpp => _renderedTabs.Cpp,
                CodeView.Il => _renderedTabs.Il,
                CodeView.CSharp => _renderedTabs.Cs,
                _ => null,
            };
            if (cached is not null) return;
        }
        TriggerRender(SelectedNode, isTabSwitch: true);
    }

    private CodeView ActiveCodeView => SelectedCodeTabIndex switch
    {
        1 => CodeView.Il,
        2 => CodeView.CSharp,
        _ => CodeView.Cpp,
    };

    private CancellationTokenSource ReplaceRenderCts()
    {
        var cts = new CancellationTokenSource();
        var prev = Interlocked.Exchange(ref _renderCts, cts);
        if (prev is not null)
        {
            try { prev.Cancel(); } catch (ObjectDisposedException) { }
        }
        return cts;
    }

    private void CancelRender()
    {
        Interlocked.Increment(ref _selectionVersion);
        var prev = Interlocked.Exchange(ref _renderCts, null);
        if (prev is not null)
        {
            try { prev.Cancel(); } catch (ObjectDisposedException) { }
        }
    }

    private void TriggerRender(TreeNodeViewModel? node, bool isTabSwitch)
    {
        if (_disposed || _ws is null || node?.Type is null)
        {
            CancelRender();
            return;
        }
        var version = isTabSwitch ? Volatile.Read(ref _selectionVersion) : Interlocked.Increment(ref _selectionVersion);
        var cts = ReplaceRenderCts();
        _ = RenderSelectionSafeAsync(version, node, cts, isTabSwitch);
    }

    /// <summary>Debounced, cancellable active-tab rendering for the selected type or method.</summary>
    private async Task RenderSelectionSafeAsync(long version, TreeNodeViewModel? node, CancellationTokenSource cts, bool isTabSwitch)
    {
        var token = cts.Token;
        var gateAcquired = false;
        try
        {
            if (_disposed || _ws is null || node?.Type is not { } type) return;
            if (!isTabSwitch)
                await Task.Delay(SelectionDebounceMs, token);

            if (token.IsCancellationRequested || Volatile.Read(ref _selectionVersion) != version || _disposed) return;

            var view = ActiveCodeView;
            var method = node.Method;
            var target = method is null ? type.FullName : $"{type.FullName}::{method.DisplaySignature}";

            await _gate.WaitAsync(token);
            gateAcquired = true;

            if (token.IsCancellationRequested || Volatile.Read(ref _selectionVersion) != version || _disposed) return;
            var ws = _ws;
            if (ws is null) return;

            IsBusy = true;
            _perfMonitor.SetActivity("Decompiling");
            Status = $"Rendering {target}…";

            var rendered = await Task.Run(() => ws.Render(type, method, view, token), token);
            if (token.IsCancellationRequested || Volatile.Read(ref _selectionVersion) != version || _disposed) return;

            void ApplyResult()
            {
                if (token.IsCancellationRequested || Volatile.Read(ref _selectionVersion) != version || _disposed) return;
                if (_renderedTabs.Version != version)
                    _renderedTabs = (version, null, null, null);
                switch (view)
                {
                    case CodeView.Cpp:
                        _renderedTabs.Cpp = rendered;
                        CppText = rendered;
                        break;
                    case CodeView.Il:
                        _renderedTabs.Il = rendered;
                        IlText = rendered;
                        break;
                    case CodeView.CSharp:
                        _renderedTabs.Cs = rendered;
                        CSharpText = rendered;
                        break;
                }
                Status = method is not null && ws.GetMethodRva(method) is var rva and > 0
                    ? $"{target}  RVA 0x{rva:X}  file offset 0x{ws.GetMethodFileOffset(method):X}"
                    : target;
            }

            if (Ui is { } ui) ui.Post(ApplyResult);
            else ApplyResult();
        }
        catch (OperationCanceledException)
        {
        }
        catch (ObjectDisposedException)
        {
        }
        catch (Exception ex)
        {
            _runtimeLog.RecordError("MainViewModel.RenderSelection", ex.Message, ex);
            _sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.StageFailed, ex.Message, null, ex);
            Status = "Error: " + ex.Message;
        }
        finally
        {
            _perfMonitor.SetActivity("Idle");
            IsBusy = false;
            if (gateAcquired) _gate.Release();
            Interlocked.CompareExchange(ref _renderCts, null, cts);
            cts.Dispose();
        }
    }

    // ------------------------------------------------------------------ context menu commands

    [RelayCommand]
    private async Task FindUsages()
    {
        if (ContextTarget is { } node) await FindUsagesAsync(node);
    }

    public async Task FindUsagesAsync(TreeNodeViewModel node)
    {
        if (_ws is null || !node.CanFindUsages) return;
        var ws = _ws;
        List<UsageItemViewModel> collected = [];
        var header = node.Text;

        await RunBusy($"Finding usages for {node.Text}…", () =>
        {
            var xrefs = ws.CrossReferences;
            MethodModel? FindMethod(int typeIdx, int methodIdx) =>
                (uint)typeIdx < (uint)ws.Model.Types.Count
                    ? ws.Model.Types[typeIdx].Methods.FirstOrDefault(m => m.Index == methodIdx)
                    : null;
            TypeModel? FindType(int typeIdx) =>
                (uint)typeIdx < (uint)ws.Model.Types.Count ? ws.Model.Types[typeIdx] : null;

            switch (node.Kind)
            {
                case NodeKind.Method when node.Method is { } m:
                    header = $"{node.Type?.FullName}::{m.Name}";
                    foreach (var c in xrefs.FindCallers(m.Index, 300))
                    {
                        var tt = FindType(c.CallerTypeIndex);
                        var tm = FindMethod(c.CallerTypeIndex, c.CallerMethodIndex);
                        collected.Add(new UsageItemViewModel(
                            c.Kind.ToString(),
                            $"{c.CallerType}::{c.CallerSignature}",
                            $"@0x{c.CallSiteRva:X}  [{c.CallerAssembly}]",
                            c.CallSiteRva,
                            tt,
                            tm));
                    }
                    break;

                case NodeKind.Field when node.Field is { } f:
                    header = $"{node.Type?.FullName}.{f.Name}";
                    foreach (var fr in xrefs.FindFieldRefs(f.Index, 300))
                    {
                        var tt = FindType(fr.TypeIndex);
                        var tm = FindMethod(fr.TypeIndex, fr.MethodIndex);
                        collected.Add(new UsageItemViewModel(
                            fr.Kind.ToString(),
                            $"{fr.DeclaringType}::{fr.MethodSignature}",
                            $"@0x{fr.SiteRva:X}  [{fr.Assembly}]",
                            fr.SiteRva,
                            tt,
                            tm));
                    }
                    break;

                case NodeKind.StringLiteral when node.StringLiteralIndex is { } sIdx:
                    header = $"String[{sIdx}]";
                    foreach (var sr in xrefs.FindStringRefs(sIdx, 300))
                    {
                        var tt = FindType(sr.TypeIndex);
                        var tm = FindMethod(sr.TypeIndex, sr.MethodIndex);
                        collected.Add(new UsageItemViewModel(
                            "StringRef",
                            $"{sr.DeclaringType}::{sr.MethodSignature}",
                            $"@0x{sr.SiteRva:X}  \"{NativeSymbolizer.Escape(sr.Value)}\"  [{sr.Assembly}]",
                            sr.SiteRva,
                            tt,
                            tm));
                    }
                    break;

                case NodeKind.Type when node.Type is { } t:
                    header = t.FullName;
                    foreach (var u in xrefs.FindTypeUsages(t.Index, 300))
                    {
                        var tt = FindType(u.TypeIndex);
                        var tm = FindMethod(u.TypeIndex, u.MethodIndex);
                        collected.Add(new UsageItemViewModel(
                            u.Kind.ToString(),
                            $"{u.DeclaringType}::{u.MethodSignature}",
                            $"@0x{u.SiteRva:X}  {u.Detail}  [{u.Assembly}]",
                            u.SiteRva,
                            tt,
                            tm));
                    }
                    break;
            }
        }, activity: "Finding usages");

        void ApplyUsages()
        {
            if (_disposed || !ReferenceEquals(_ws, ws)) return;
            SelectedUsage = null;
            Usages.Clear();
            foreach (var item in collected)
                Usages.Add(item);
            UsagesSummary = $"{collected.Count:N0} usage{(collected.Count == 1 ? "" : "s")} for {header}";
            if (ws.CrossReferenceCoverage.Limitation(node.Kind is NodeKind.Type or NodeKind.Method) is { } note)
                UsagesSummary += " — " + note;
            SelectedBottomTabIndex = 3;
            Status = UsagesSummary;
        }

        if (Ui is { } ui) ui.Post(ApplyUsages);
        else ApplyUsages();
    }

    [RelayCommand]
    private async Task CopyRva()
    {
        if (ContextTarget is { } node) await CopyRvaAsync(node);
    }

    [RelayCommand]
    private async Task ViewInHxd()
    {
        if (ContextTarget is { } node) await ViewInHxdAsync(node);
    }

    [RelayCommand]
    private async Task ExportCSharp()
    {
        if (ContextTarget is { } node) await ExportNodeAsync(node, CodeView.CSharp);
    }

    [RelayCommand]
    private async Task ExportCpp()
    {
        if (ContextTarget is { } node) await ExportNodeAsync(node, CodeView.Cpp);
    }

    [RelayCommand]
    private async Task ExportAssembly()
    {
        if (ContextTarget is { } node) await ExportAssemblyAsync(node, withReferences: false);
    }

    [RelayCommand]
    private async Task ExportAssemblyWithReferences()
    {
        if (ContextTarget is { } node) await ExportAssemblyAsync(node, withReferences: true);
    }

    public async Task CopyRvaAsync(TreeNodeViewModel node)
    {
        if (_ws is null || node.Method is null || Ui is null) return;
        var rva = _ws.GetMethodRva(node.Method);
        if (rva == 0) { Status = "Method has no native code."; return; }
        await Ui.SetClipboardAsync($"0x{rva:X}");
        Status = $"Copied RVA 0x{rva:X}.";
    }

    public async Task ViewInHxdAsync(TreeNodeViewModel node)
    {
        if (_ws is null || node.Method is null || Ui is null) return;
        var target = HexEditorLauncher.Resolve(_ws, node.Method);
        if (target is null) { Status = "Method has no native code."; return; }
        await Ui.SetClipboardAsync(target.FileOffset.ToString("X"));
        Status = HexEditorLauncher.Open(target, _sink) ? target.Instructions + " (offset copied to clipboard)" : "HxD could not be started; see Diagnostics.";
    }

    public async Task ExportNodeAsync(TreeNodeViewModel node, CodeView view)
    {
        if (_ws is null || node.Type is null || Ui is null) return;
        var name = node.Method is null ? node.Type.Name : $"{node.Type.Name}.{node.Method.Name}";
        var ext = view == CodeView.CSharp ? "cs" : "cpp";
        string text = "";
        await RunBusy("Rendering export…", () => text = _ws.Render(node.Type, node.Method, view));
        var savedPath = await Ui.SaveTextFileAsync($"Export {(view == CodeView.CSharp ? "C#" : "C++")}", WorkspaceSerializer.Sanitize(name) + "." + ext, ext, text);
        if (savedPath is not null)
            Status = $"Saved {savedPath}.";
    }

    // ------------------------------------------------------------------ helpers

    private async Task RunBusy(string status, Action work, string activity = "Busy")
    {
        await _gate.WaitAsync();
        IsBusy = true;
        _perfMonitor.SetActivity(activity);
        Status = status;
        try { await Task.Run(work); }
        catch (Exception ex)
        {
            _runtimeLog.RecordError("MainViewModel.RunBusy", ex.Message, ex);
            _sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.StageFailed, ex.Message, null, ex);
            Status = "Error: " + ex.Message;
        }
        finally
        {
            _perfMonitor.SetActivity("Idle");
            IsBusy = false;
            _gate.Release();
        }
    }

    private static string BuildInspectionText(Il2CppWorkspace ws)
    {
        var sb = new StringBuilder();
        var s = ws.Model.Statistics;
        sb.AppendLine(ws.ModeLabel);
        sb.AppendLine($"Game root     : {ws.Files.Root}");
        sb.AppendLine($"Unity         : {ws.Environment.UnityVersion ?? "unknown"} ({ws.Environment.UnityVersionSource})  backend {ws.Environment.ScriptingBackend}");
        sb.AppendLine($"API compat    : {ws.Environment.ApiCompatibility?.Value}   stripping: {ws.Environment.StrippingLevel?.Value}");
        sb.AppendLine($"Metadata      : v{s.Version} ({s.UnityRange}), {s.FileSize:N0} bytes — {ws.Metadata.Path}");
        sb.AppendLine($"Counts        : {s.Images} images, {s.Types:N0} types, {s.Methods:N0} methods, {s.Fields:N0} fields, {s.Properties:N0} properties, {s.Events:N0} events");
        sb.AppendLine($"                {s.GenericContainers:N0} generic containers, {s.GenericParameters:N0} generic params, {s.StringLiterals:N0} string literals, {s.VTableSlots:N0} vtable slots");
        if (ws.Binary is { } pe)
        {
            var linker = pe is Core.Binary.PeBinaryImage pei ? $"  linker {pei.Headers.LinkerVersion}" : "";
            sb.AppendLine($"Binary        : {pe.Path}  {pe.Format} {pe.Architecture}  image base 0x{pe.ImageBase:X}{linker}");
            foreach (var sec in pe.Sections) sb.AppendLine($"   {sec.Name,-8} RVA 0x{sec.Rva:X8}  size 0x{sec.VirtualSize:X}  file 0x{sec.FileOffset:X}");
        }
        if (ws.Registration is { } reg)
        {
            sb.AppendLine($"CodeRegistration     RVA 0x{reg.CodeRegistrationVa - reg.Reader.ImageBase:X}  ({reg.CodeGenModules.Count} modules)");
            sb.AppendLine($"MetadataRegistration RVA 0x{reg.MetadataRegistrationVa - reg.Reader.ImageBase:X}  ({reg.TypeCount:N0} types, {reg.MetadataUsages.Count:N0} runtime metadata globals)");
        }
        if (ws.AddressMap is { } map) sb.AppendLine($"Methods with code    {map.ResolvedMethodCount:N0} definitions, {map.GenericInstanceCount:N0} generic instances");
        if (ws.Backup is { } b) sb.AppendLine($"Build backup         {b.Folder}  ({b.CppFileCount} C/C++ files, PDB match: {b.PdbMatchesBinary?.ToString() ?? "n/a"})");
        sb.AppendLine();
        sb.AppendLine($"{"Section",-40} {"Offset",10} {"Size",12} {"Elem",5} {"Count",9}  OK");
        foreach (var r in ws.Metadata.SectionReports.OrderBy(r => r.Offset))
            sb.AppendLine($"{r.Name,-40} 0x{r.Offset,8:X} {r.Size,12:N0} {r.ElementSize,5} {r.ElementCount,9:N0}  {(r.InBounds && r.Aligned ? "yes" : "NO")}");
        return sb.ToString();
    }

    public void Dispose()
    {
        if (_disposed) return;
        _disposed = true;
        _sink.DiagnosticReported -= OnDiagnosticReported;
        _runtimeLog.Changed -= OnRuntimeLogChanged;
        _perfMonitor.Sampled -= OnPerformanceSampled;
        CancelSearch();
        CancelRender();
        _searchIndex = null;
        SearchResults = Array.Empty<TreeNodeViewModel>();
        ReleaseNodes(FilteredRoots);
        FilteredRoots = Array.Empty<TreeNodeViewModel>();
        ReleaseTree();
        _perfMonitor.Dispose();
        _runtimeLog.Dispose();
        _ws?.Dispose();
        _ws = null;
        Ui?.CleanupStagedFiles();
        _logger.Dispose();
    }
}

public sealed record UsageItemViewModel(
    string KindLabel,
    string DisplayTitle,
    string Subtitle,
    ulong SiteRva,
    TypeModel? TargetType,
    MethodModel? TargetMethod);
