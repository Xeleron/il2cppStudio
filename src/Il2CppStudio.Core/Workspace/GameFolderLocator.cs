using System.Text.Json.Serialization;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Plugins;

namespace Il2CppStudio.Core.Workspace;

public sealed record GameFiles(
    string Root,
    string? BinaryPath,
    string? MetadataPath,
    string? DataFolder,
    string? BackupFolder,
    string? LegacyAsmJsPath = null,
    [property: JsonIgnore] VirtualArchiveSession? Archive = null,
    string? LoadError = null);

public enum CompanionFileRequirement
{
    None,
    NeedsBinary,
    NeedsMetadata,
}

/// <summary>
/// Locates the IL2CPP binary, global-metadata.dat and (optionally) the build backup folder from a game
/// root, a *_Data folder, an APK/XAPK/APKS/APKM archive, an extracted split-APK folder, or a direct file path.
/// </summary>
public static class GameFolderLocator
{
    private static readonly string[] BinaryNames = ["GameAssembly.dll", "GameAssembly.so", "GameAssembly.dylib", "libil2cpp.so", "Il2CppUserAssemblies.prx"];

    /// <summary>
    /// Checks whether a standalone file selection needs a companion binary or <c>global-metadata.dat</c> before loading.
    /// Archives, containers, and standalone executables return <see cref="CompanionFileRequirement.None"/>.
    /// </summary>
    public static CompanionFileRequirement ProbeStandaloneFile(string path)
    {
        if (string.IsNullOrWhiteSpace(path) || !File.Exists(path))
            return CompanionFileRequirement.None;

        var full = Path.GetFullPath(path);
        if (ApkExtractor.IsApkPath(full) || IpaExtractor.IsIpaPath(full)
            || AppxExtractor.IsAppxPath(full) || AppxExtractor.IsEncryptedXboxPackagePath(full)
            || Ps4PkgExtractor.IsPkgPath(full) || SwitchNspExtractor.IsNspPath(full)
            || full.EndsWith(".exe", StringComparison.OrdinalIgnoreCase)
            || WebDataExtractor.IsDataFilePath(full))
            return CompanionFileRequirement.None;

        if (IsMetadataFile(full))
        {
            var root = FindAncestorGameRoot(Path.GetDirectoryName(full)!);
            return FindAutoDetectedBinary(root) is not null
                ? CompanionFileRequirement.None
                : CompanionFileRequirement.NeedsBinary;
        }

        if (IsStandaloneBinaryFile(full))
        {
            var dir = Path.GetDirectoryName(full)!;
            var root = (WasmFiles.IsWasmPath(full) || WebDataExtractor.IsLegacyAsmJsPath(full))
                       && WebDataExtractor.IsWebGlSubdir(Path.GetFileName(dir))
                ? (Directory.GetParent(dir)?.FullName ?? dir)
                : FindAncestorGameRoot(dir);
            return HasMetadataInRoot(root)
                ? CompanionFileRequirement.None
                : CompanionFileRequirement.NeedsMetadata;
        }

        return CompanionFileRequirement.None;
    }

    public static GameFiles Locate(string path, IDiagnosticSink sink) => Locate(path, sink, null);

    public static GameFiles Locate(string path, IDiagnosticSink sink, WorkspaceOptions? options) =>
        LocateCore(path, sink, explicitBinary: options?.ExplicitBinaryPath, options);

    private static GameFiles LocateCore(string path, IDiagnosticSink sink, string? explicitBinary, WorkspaceOptions? options = null)
    {
        path = Path.GetFullPath(path);

        if (File.Exists(path))
        {
            if (explicitBinary is null && ApkExtractor.IsApkPath(path))
            {
                var archive = ApkExtractor.OpenZeroCopy(path, options?.AdditionalApkPaths, options?.NativeLibraryDir, sink);
                if (archive is null) return new GameFiles(path, null, null, null, null);
                if (archive.Metadata is null)
                {
                    sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.MetadataNotFound, "global-metadata.dat not found.", new() { File = path });
                    archive.Dispose();
                    return new GameFiles(path, null, null, null, null);
                }
                if (archive.Binary is null && archive.BinaryFilePathOnDisk is null)
                    sink.Warn(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                        "No libil2cpp.so found inside APK.", new() { File = path });
                return new GameFiles(
                    path,
                    archive.BinaryFilePathOnDisk ?? archive.BinaryVirtualPath,
                    archive.MetadataVirtualPath,
                    DataFolder: null,
                    BackupFolder: null,
                    LegacyAsmJsPath: null,
                    Archive: archive);
            }

            if (AppxExtractor.IsEncryptedXboxPackageFile(path))
            {
                var msg = $"Encrypted Xbox package '{Path.GetFileName(path)}' (.xvc / .msixvc) cannot be read directly. Decrypt or unpack the package into a standard GDK / UWP folder containing GameAssembly.dll and Data/il2cpp_data/Metadata/global-metadata.dat before loading.";
                sink.Error(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatUnsupported, msg, new() { File = path });
                return new GameFiles(path, null, null, null, null, LoadError: msg);
            }

            if (explicitBinary is null && AppxExtractor.IsAppxPath(path))
            {
                var archive = AppxExtractor.OpenZeroCopy(path, sink);
                if (archive is null) return new GameFiles(path, null, null, null, null);
                if (archive.Metadata is null)
                {
                    sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.MetadataNotFound, "global-metadata.dat not found inside UWP package.", new() { File = path });
                    archive.Dispose();
                    return new GameFiles(path, null, null, null, null);
                }
                if (archive.Binary is null)
                    sink.Warn(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                        "No GameAssembly.dll found inside UWP package.", new() { File = path });
                return new GameFiles(
                    path,
                    archive.BinaryVirtualPath,
                    archive.MetadataVirtualPath,
                    DataFolder: null,
                    BackupFolder: null,
                    LegacyAsmJsPath: null,
                    Archive: archive);
            }

            if (IpaExtractor.IsIpaPath(path))
            {
                var archive = IpaExtractor.OpenZeroCopy(path, sink);
                if (archive is null) return new GameFiles(path, null, null, null, null);
                if (archive.Metadata is null)
                {
                    sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.MetadataNotFound, "global-metadata.dat not found.", new() { File = path });
                    archive.Dispose();
                    return new GameFiles(path, null, null, null, null);
                }
                if (archive.Binary is null)
                    sink.Warn(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                        "No UnityFramework / Mach-O executable found inside IPA.", new() { File = path });
                return new GameFiles(
                    path,
                    archive.BinaryVirtualPath,
                    archive.MetadataVirtualPath,
                    DataFolder: null,
                    BackupFolder: null,
                    LegacyAsmJsPath: null,
                    Archive: archive);
            }

            if (Ps4PkgExtractor.IsPkgPath(path))
            {
                return Ps4PkgExtractor.Extract(path, sink, options?.Ps4PkgPasscode) is { } extractedPkg
                    ? LocateCore(extractedPkg, sink, explicitBinary: null)
                    : new GameFiles(path, null, null, null, null);
            }

            if (SwitchNspExtractor.IsNspPath(path))
            {
                return SwitchNspExtractor.Extract(path, sink, options?.SwitchKeysetPath) is { } extractedNsp
                    ? LocateCore(extractedNsp, sink, explicitBinary: null)
                    : new GameFiles(path, null, null, null, null);
            }

            if (IsMetadataFile(path))
            {
                var pairedBinary = explicitBinary ?? options?.ExplicitBinaryPath;
                if (!string.IsNullOrWhiteSpace(pairedBinary))
                {
                    var pairedRoot = Directory.Exists(Path.GetDirectoryName(pairedBinary)!)
                        ? FindAncestorGameRoot(Path.GetDirectoryName(pairedBinary)!)
                        : Path.GetDirectoryName(path)!;
                    var pairedData = Directory.Exists(pairedRoot) ? FindDataFolder(pairedRoot, pairedRoot, path) : null;
                    return new GameFiles(pairedRoot, pairedBinary, path, pairedData, FindBackup(pairedRoot));
                }
                var ancestorRoot = FindAncestorGameRoot(Path.GetDirectoryName(path)!);
                if (FindAutoDetectedBinary(ancestorRoot) is { } autoBinary)
                    return new GameFiles(ancestorRoot, autoBinary, path, FindDataFolder(ancestorRoot, ancestorRoot, path), FindBackup(ancestorRoot));
                return new GameFiles(Path.GetDirectoryName(path)!, null, path, null, null);
            }

            if (explicitBinary is null && WebDataExtractor.IsDataFilePath(path))
            {
                var dir = Path.GetDirectoryName(path)!;
                var root = WebDataExtractor.IsWebGlSubdir(Path.GetFileName(dir))
                    ? (Directory.GetParent(dir)?.FullName ?? dir)
                    : dir;
                return LocateCore(root, sink, explicitBinary: null, options);
            }

            if (explicitBinary is null && (IsStandaloneBinaryFile(path)
                || ((options?.IsMemoryDump == true || options?.ArchitectureOverride != CpuArchitecture.Unknown) && !IsMetadataFile(path))))
            {
                var dir = Path.GetDirectoryName(path)!;
                var isWeb = WasmFiles.IsWasmPath(path) || WebDataExtractor.IsLegacyAsmJsPath(path);
                var root = isWeb && WebDataExtractor.IsWebGlSubdir(Path.GetFileName(dir))
                    ? (Directory.GetParent(dir)?.FullName ?? dir)
                    : FindAncestorGameRoot(dir);
                if (options?.ExplicitMetadataPath is { Length: > 0 } pairedMeta)
                {
                    var pairedData = Directory.Exists(root) ? FindDataFolder(root, root, pairedMeta) : null;
                    var resolvedBin = WebDataExtractor.IsLegacyAsmJsPath(path) && !AsmJsBinaryImage.CanLoad(path) ? null : path;
                    var legacyPath = WebDataExtractor.IsLegacyAsmJsPath(path) ? path : null;
                    return new GameFiles(root, resolvedBin, pairedMeta, pairedData, FindBackup(root), legacyPath);
                }
                return LocateCore(root, sink, explicitBinary: isWeb && !WasmFiles.IsWasmPath(path) ? null : path, options);
            }

            if (explicitBinary is null && path.EndsWith(".exe", StringComparison.OrdinalIgnoreCase) && Path.GetDirectoryName(path) is { } exeDir)
                return LocateCore(exeDir, sink, explicitBinary: null, options);
        }

        if (!Directory.Exists(path))
        {
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.GameFolderNotFound, $"'{path}' does not exist.", new() { File = path });
            return new GameFiles(path, null, null, null, null);
        }

        var binary = explicitBinary;
        binary ??= BinaryNames.Select(n => Path.Combine(path, n)).FirstOrDefault(File.Exists);
        binary ??= FindMachOBinary(path);
        binary ??= PreferAbi(Directory.EnumerateFiles(path, "libil2cpp.so", SearchOption.AllDirectories));
        binary ??= new[] { Path.Combine(path, "main"), Path.Combine(path, "exefs", "main"), Path.Combine(path, "0", "main") }
            .Concat(Directory.EnumerateFiles(path, "main", SearchOption.AllDirectories))
            .FirstOrDefault(p => File.Exists(p) && ConsoleBinaryPluginRegistry.CanOpen(p));
        binary ??= new[] { Path.Combine(path, "Media", "Modules", "Il2CppUserAssemblies.prx"), Path.Combine(path, "Il2CppUserAssemblies.prx") }
            .Concat(Directory.EnumerateFiles(path, "Il2CppUserAssemblies.prx", SearchOption.AllDirectories))
            .FirstOrDefault(p => File.Exists(p) && (ElfBinaryImage.IsElf(p) || ConsoleBinaryPluginRegistry.CanOpen(p)));

        // WebGL: no native binary; metadata lives inside the (optionally brotli/gzip-compressed) UnityWebData / Emscripten data container.
        string? wasm = null;
        string? legacyAsmJs = null;
        VirtualArchiveSession? webArchive = null;
        var searchRoot = path;
        if ((binary is null || WasmFiles.IsWasmPath(binary)) && WebDataExtractor.FindDataFile(path) is { } webData)
        {
            if (binary is null) wasm = WasmFiles.Find(path);
            if (binary is null && wasm is null) legacyAsmJs = WebDataExtractor.FindLegacyAsmJs(path);
            if (!Directory.EnumerateFiles(path, "global-metadata.dat", SearchOption.AllDirectories).Any())
                webArchive = WebDataExtractor.OpenZeroCopy(webData, sink);
        }
        else if (binary is null)
        {
            wasm = WasmFiles.Find(path);
            if (wasm is null) legacyAsmJs = WebDataExtractor.FindLegacyAsmJs(path);
        }

        string? metadata;
        if (!string.IsNullOrWhiteSpace(options?.ExplicitMetadataPath))
        {
            metadata = options.ExplicitMetadataPath;
        }
        else if (webArchive?.Metadata is not null)
        {
            metadata = webArchive.MetadataVirtualPath;
        }
        else
        {
            webArchive?.Dispose();
            webArchive = null;
            var metadataCandidates = FindDiskMetadataFiles(searchRoot);
            // Android ships one tree per ABI: take the metadata from the same tree as the chosen binary.
            if (binary is not null && metadataCandidates.Count > 1)
                metadataCandidates = [.. metadataCandidates.OrderByDescending(m => CommonPrefix(m, binary))];
            if (metadataCandidates.Count > 1)
                sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.MultipleCandidates,
                    $"{metadataCandidates.Count} global-metadata.dat files found; using '{metadataCandidates[0]}'.", new() { File = path });
            metadata = metadataCandidates.FirstOrDefault();
        }

        if (binary is null && metadata is null && webArchive is null
            && ApkExtractor.TryFindSplitApkBundle(path, out var splitBaseApk, out var splitConfigApks))
        {
            var archive = ApkExtractor.OpenZeroCopy(splitBaseApk, splitConfigApks, options?.NativeLibraryDir, sink);
            if (archive?.Metadata is not null)
            {
                if (archive.Binary is null && archive.BinaryFilePathOnDisk is null)
                    sink.Warn(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                        "No libil2cpp.so found inside split-APK bundle.", new() { File = path });
                return new GameFiles(
                    path,
                    archive.BinaryFilePathOnDisk ?? archive.BinaryVirtualPath,
                    archive.MetadataVirtualPath,
                    DataFolder: null,
                    BackupFolder: null,
                    LegacyAsmJsPath: null,
                    Archive: archive);
            }
            archive?.Dispose();
        }

        var dataFolder = FindDataFolder(path, searchRoot, metadata);
        var backup = Directory.EnumerateDirectories(path, "*BackUpThisFolder_ButDontShipItWithYourGame").FirstOrDefault();

        if (binary is null && wasm is not null)
        {
            binary = wasm;   // WebGL: the WebAssembly module carries the registration data (linear-memory data segments) and the code
            sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                $"WebGL build: using WebAssembly module '{Path.GetFileName(wasm)}'.", new() { File = path });
        }
        else if (binary is null && legacyAsmJs is not null)
        {
            if (AsmJsBinaryImage.CanLoad(legacyAsmJs))
            {
                binary = legacyAsmJs;
                sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                    $"Legacy WebGL asm.js build: using '{Path.GetFileName(legacyAsmJs)}' + memory initializer.",
                    new() { File = legacyAsmJs });
            }
            else
            {
                sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryFormatUnsupported,
                    $"Legacy WebGL asm.js build detected ('{Path.GetFileName(legacyAsmJs)}'): metadata loaded; native method-body lifting is skipped for pre-5.6 asm.js builds (no WebAssembly module).",
                    new() { File = legacyAsmJs });
            }
        }
        else if (binary is null)
            sink.Warn(DiagnosticCategory.Workspace, DiagnosticCodes.BinaryNotFound,
                "No GameAssembly.dll / libil2cpp.so found. If Managed/Assembly-CSharp.dll exists this is a Mono build, not IL2CPP.", new() { File = path });
        if (metadata is null)
            sink.Error(DiagnosticCategory.Workspace, DiagnosticCodes.MetadataNotFound, "global-metadata.dat not found.", new() { File = path });

        return new GameFiles(path, binary, metadata, dataFolder, backup, legacyAsmJs, webArchive);
    }

    private static string? FindDataFolder(string path, string searchRoot, string? metadata)
    {
        if (Directory.EnumerateDirectories(path, "*_Data").FirstOrDefault(d => !Path.GetFileName(d).Equals("il2cpp_data", StringComparison.OrdinalIgnoreCase)) is { } pcData)
            return pcData;
        var androidData = Path.Combine(path, "assets", "bin", "Data");
        if (Directory.Exists(androidData))
            return androidData;
        var switchData = Path.Combine(path, "romfs", "Data");
        if (Directory.Exists(switchData))
            return switchData;
        var switchTitleData = Path.Combine(path, "1", "Data");
        if (Directory.Exists(switchTitleData))
            return switchTitleData;
        var ps4Media = Path.Combine(path, "Media");
        if (Directory.Exists(ps4Media) && (File.Exists(Path.Combine(ps4Media, "globalgamemanagers")) || File.Exists(Path.Combine(ps4Media, "data.unity3d"))))
            return ps4Media;
        var macData = Path.Combine(path, "Contents", "Resources", "Data");
        if (Directory.Exists(macData))
            return macData;
        var directData = Path.Combine(path, "Data");
        if (Directory.Exists(directData))
            return directData;
        if (searchRoot != path)
            return searchRoot;
        if (metadata is not null)
        {
            for (var d = Path.GetDirectoryName(metadata); d is not null; d = Directory.GetParent(d)?.FullName)
            {
                if (File.Exists(Path.Combine(d, "data.unity3d")) || File.Exists(Path.Combine(d, "globalgamemanagers")))
                    return d;
                if (string.Equals(d, path, StringComparison.OrdinalIgnoreCase))
                    break;
            }
        }
        return null;
    }

    private static string? FindMachOBinary(string path)
    {
        var macFramework = Path.Combine(path, "Contents", "Frameworks", "UnityFramework.framework", "UnityFramework");
        if (File.Exists(macFramework) && MachOBinaryImage.IsMachO(macFramework)) return macFramework;
        var macFrameworkVersioned = Path.Combine(path, "Contents", "Frameworks", "UnityFramework.framework", "Versions", "A", "UnityFramework");
        if (File.Exists(macFrameworkVersioned) && MachOBinaryImage.IsMachO(macFrameworkVersioned)) return macFrameworkVersioned;
        var macDylib = Path.Combine(path, "Contents", "Frameworks", "GameAssembly.dylib");
        if (File.Exists(macDylib) && MachOBinaryImage.IsMachO(macDylib)) return macDylib;

        var iosFramework = Path.Combine(path, "Frameworks", "UnityFramework.framework", "UnityFramework");
        if (File.Exists(iosFramework) && MachOBinaryImage.IsMachO(iosFramework)) return iosFramework;

        var payloadDir = Path.Combine(path, "Payload");
        if (Directory.Exists(payloadDir))
        {
            foreach (var appDir in Directory.EnumerateDirectories(payloadDir, "*.app"))
            {
                if (FindAppBundleExecutable(appDir) is { } found)
                    return found;
            }
        }

        foreach (var uf in Directory.EnumerateFiles(path, "UnityFramework", SearchOption.AllDirectories))
        {
            if (MachOBinaryImage.IsMachO(uf)) return uf;
        }

        var macOsDir = Path.Combine(path, "Contents", "MacOS");
        if (Directory.Exists(macOsDir))
        {
            foreach (var exe in Directory.EnumerateFiles(macOsDir))
                if (MachOBinaryImage.IsMachO(exe)) return exe;
        }

        if (path.EndsWith(".app", StringComparison.OrdinalIgnoreCase) && FindAppBundleExecutable(path) is { } directExe)
            return directExe;

        return null;
    }

    private static string? FindAppBundleExecutable(string appDir)
    {
        var uf = Path.Combine(appDir, "Frameworks", "UnityFramework.framework", "UnityFramework");
        if (File.Exists(uf) && MachOBinaryImage.IsMachO(uf)) return uf;

        var infoPlist = Path.Combine(appDir, "Info.plist");
        if (File.Exists(infoPlist))
        {
            try
            {
                if (IpaExtractor.TryReadBundleExecutable(File.ReadAllBytes(infoPlist)) is { Length: > 0 } bundleExe)
                {
                    var plistExe = Path.Combine(appDir, bundleExe);
                    if (File.Exists(plistExe) && MachOBinaryImage.IsMachO(plistExe)) return plistExe;
                }
            }
            catch
            {
                // Ignore unreadable Info.plist and continue probing.
            }
        }

        var exeName = Path.GetFileNameWithoutExtension(appDir);
        var stemExe = Path.Combine(appDir, exeName);
        if (File.Exists(stemExe) && MachOBinaryImage.IsMachO(stemExe)) return stemExe;

        try
        {
            foreach (var candidate in Directory.EnumerateFiles(appDir)
                         .Where(f => IpaExtractor.IsPlausibleTopLevelAppBinary(Path.GetFileName(f)))
                         .OrderByDescending(f => new FileInfo(f).Length))
            {
                if (MachOBinaryImage.IsMachO(candidate))
                    return candidate;
            }
        }
        catch
        {
            // Ignore directory enumeration errors cleanly.
        }

        return null;
    }

    private static string? FindBackup(string root) =>
        Directory.Exists(root)
            ? Directory.EnumerateDirectories(root, "*BackUpThisFolder_ButDontShipItWithYourGame").FirstOrDefault()
            : null;

    private static bool IsMetadataFile(string path)
    {
        var name = Path.GetFileName(path);
        return name.Equals("global-metadata.dat", StringComparison.OrdinalIgnoreCase)
            || name.Equals("libil2cpp-global-metadata.dat.so", StringComparison.OrdinalIgnoreCase)
            || (name.EndsWith(".dat", StringComparison.OrdinalIgnoreCase)
                && name.Contains("metadata", StringComparison.OrdinalIgnoreCase));
    }

    private static bool IsStandaloneBinaryFile(string path)
    {
        var name = Path.GetFileName(path);
        return BinaryNames.Contains(name, StringComparer.OrdinalIgnoreCase)
            || name.Equals("UnityFramework", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".so", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".dylib", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".prx", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".bin", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".dmp", StringComparison.OrdinalIgnoreCase)
            || path.EndsWith(".raw", StringComparison.OrdinalIgnoreCase)
            || ConsoleBinaryPluginRegistry.CanOpen(path)
            || SafeIsElf(path)
            || MachOBinaryImage.IsMachO(path)
            || WasmFiles.IsWasmPath(path)
            || WebDataExtractor.IsLegacyAsmJsPath(path);
    }

    private static bool SafeIsElf(string path)
    {
        try { return ElfBinaryImage.IsElf(path); }
        catch { return false; }
    }

    private static string? FindAutoDetectedBinary(string root)
    {
        if (!Directory.Exists(root)) return null;
        var binary = BinaryNames.Select(n => Path.Combine(root, n)).FirstOrDefault(File.Exists);
        binary ??= FindMachOBinary(root);
        binary ??= PreferAbi(Directory.EnumerateFiles(root, "libil2cpp.so", SearchOption.AllDirectories));
        binary ??= new[] { Path.Combine(root, "main"), Path.Combine(root, "exefs", "main"), Path.Combine(root, "0", "main") }
            .Concat(Directory.EnumerateFiles(root, "main", SearchOption.AllDirectories))
            .FirstOrDefault(p => File.Exists(p) && ConsoleBinaryPluginRegistry.CanOpen(p));
        binary ??= new[] { Path.Combine(root, "Media", "Modules", "Il2CppUserAssemblies.prx"), Path.Combine(root, "Il2CppUserAssemblies.prx") }
            .Concat(Directory.EnumerateFiles(root, "Il2CppUserAssemblies.prx", SearchOption.AllDirectories))
            .FirstOrDefault(p => File.Exists(p) && (SafeIsElf(p) || ConsoleBinaryPluginRegistry.CanOpen(p)));
        binary ??= WasmFiles.Find(root);
        binary ??= WebDataExtractor.FindLegacyAsmJs(root) is { } asmJs && AsmJsBinaryImage.CanLoad(asmJs) ? asmJs : null;
        return binary;
    }

    private static List<string> FindDiskMetadataFiles(string root)
    {
        var standard = Directory.EnumerateFiles(root, "global-metadata.dat", SearchOption.AllDirectories)
            .Where(p => !p.Contains("BackUpThisFolder", StringComparison.OrdinalIgnoreCase))
            .ToList();
        if (standard.Count > 0) return standard;
        return Directory.EnumerateFiles(root, "libil2cpp-global-metadata.dat.so", SearchOption.AllDirectories)
            .Where(p => !p.Contains("BackUpThisFolder", StringComparison.OrdinalIgnoreCase))
            .ToList();
    }

    private static bool HasMetadataInRoot(string root)
    {
        if (!Directory.Exists(root)) return false;
        if (FindDiskMetadataFiles(root).Count > 0)
            return true;
        return WebDataExtractor.FindDataFile(root) is not null;
    }

    private static string FindAncestorGameRoot(string dir)
    {
        var cur = dir;
        for (var i = 0; i < 5 && cur is not null; i++)
        {
            if (Directory.EnumerateDirectories(cur, "*_Data").Any(d => !Path.GetFileName(d).Equals("il2cpp_data", StringComparison.OrdinalIgnoreCase))
                || Directory.Exists(Path.Combine(cur, "assets", "bin", "Data"))
                || Directory.Exists(Path.Combine(cur, "romfs", "Data"))
                || Directory.Exists(Path.Combine(cur, "1", "Data"))
                || Directory.Exists(Path.Combine(cur, "Media", "Metadata"))
                || Directory.Exists(Path.Combine(cur, "Data", "Managed", "Metadata"))
                || Directory.Exists(Path.Combine(cur, "Data", "il2cpp_data", "Metadata"))
                || Directory.Exists(Path.Combine(cur, "Contents", "Resources", "Data"))
                || File.Exists(Path.Combine(cur, "Data", "globalgamemanagers"))
                || File.Exists(Path.Combine(cur, "Media", "globalgamemanagers"))
                || File.Exists(Path.Combine(cur, "AppxManifest.xml"))
                || File.Exists(Path.Combine(cur, "MicrosoftGame.config")))
                return cur;
            cur = Directory.GetParent(cur)?.FullName;
        }
        return dir;
    }

    /// <summary>Android multi-ABI: prefer 64-bit (arm64-v8a, x86_64) over 32-bit libraries.</summary>
    private static string? PreferAbi(IEnumerable<string> libs) =>
        libs.OrderBy(l => l.Contains("arm64", StringComparison.OrdinalIgnoreCase) ? 0 : l.Contains("x86_64", StringComparison.OrdinalIgnoreCase) ? 1 : 2).FirstOrDefault();

    private static int CommonPrefix(string a, string b)
    {
        var n = 0;
        while (n < a.Length && n < b.Length && char.ToLowerInvariant(a[n]) == char.ToLowerInvariant(b[n])) n++;
        return n;
    }
}
