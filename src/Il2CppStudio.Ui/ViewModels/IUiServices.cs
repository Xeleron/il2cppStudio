namespace Il2CppStudio.Gui.ViewModels;

/// <summary>Installed Android app metadata returned by the Android package scanner.</summary>
public sealed record InstalledAndroidApp(
    string PackageName,
    string Label,
    string BaseApkPath,
    IReadOnlyList<string> SplitApkPaths,
    string? NativeLibraryDir,
    string? VersionName)
{
    public string DisplayTitle => string.IsNullOrWhiteSpace(VersionName) ? Label : $"{Label} ({VersionName})";
    public string DisplaySubtitle => SplitApkPaths.Count > 0
        ? $"{PackageName} · {SplitApkPaths.Count + 1} APKs"
        : PackageName;
}

/// <summary>Host-level UI services the view models need (implemented by the main view across desktop and mobile).</summary>
public interface IUiServices
{
    Task<string?> PickFolderAsync(string title);
    Task<string?> PickFileAsync(string title);
    Task<string?> PickBinaryFileAsync(string title);
    Task<string?> PickMetadataFileAsync(string title);
    Task<string?> PickKeysetFileAsync(string title);
    Task<InstalledAndroidApp?> PickInstalledAppAsync();
    Task<string?> PromptTextAsync(string title, string message, string watermark, bool maskInput = false);
    Task<string?> SaveFileAsync(string title, string suggestedName, string extension);
    Task<string?> SaveTextFileAsync(string title, string suggestedName, string extension, string content);
    Task<string?> SaveZipFromDirectoryAsync(string title, string suggestedName, string sourceDirectory) => Task.FromResult<string?>(null);
    void CleanupStagedFiles() { }
    Task SetClipboardAsync(string text);
    Task ShowBootConfigDialogAsync(BootConfigViewModel vm);
    void Post(Action action);
}
