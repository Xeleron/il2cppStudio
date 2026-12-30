using Il2CppStudio.Core.Backup;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Fingerprinting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Plugins;

namespace Il2CppStudio.Core.Workspace;

public sealed record WorkspaceOptions
{
    /// <summary>Use pristine BCL reference assemblies for System.* / Microsoft.* / mscorlib instead of lifting them.</summary>
    public bool SubstituteBcl { get; init; } = true;

    /// <summary>Optional folder with BCL reference assemblies (overrides auto-detection).</summary>
    public string? BclReferenceDirectory { get; init; }

    /// <summary>Parse *_CodeGen.c tables when a build backup folder exists.</summary>
    public bool UseBuildBackup { get; init; } = true;

    /// <summary>Optional path to Nintendo Switch keyset file (prod.keys / dev.keys) for encrypted .nsp containers.</summary>
    public string? SwitchKeysetPath { get; init; }

    /// <summary>Optional PS4 .pkg 64-hex EKPFS key or 32-character passcode.</summary>
    public string? Ps4PkgPasscode { get; init; }

    /// <summary>Additional split APK paths (e.g. Android App Bundle config splits) to search alongside the base APK.</summary>
    public IReadOnlyList<string>? AdditionalApkPaths { get; init; }

    /// <summary>Optional native library directory on Android (containing <c>libil2cpp.so</c>) when extracted outside the APKs.</summary>
    public string? NativeLibraryDir { get; init; }

    /// <summary>Widen private/protected members accessed cross-type by inlined native code to internal for compilability.</summary>
    public bool RelaxInlinedAccess { get; init; } = false;

    /// <summary>Optional hex XOR key (e.g. "5A" or "DEADBEEF") for decrypting obfuscated global-metadata.dat.</summary>
    public string? MetadataXorKey { get; init; }

    /// <summary>Optional explicit IL2CPP binary path paired when loading a standalone global-metadata.dat.</summary>
    public string? ExplicitBinaryPath { get; init; }

    /// <summary>Optional explicit global-metadata.dat path paired when loading a standalone IL2CPP binary.</summary>
    public string? ExplicitMetadataPath { get; init; }

    /// <summary>Treat the native binary as a memory-mapped runtime dump (or raw flat dump when headers are missing).</summary>
    public bool IsMemoryDump { get; init; }

    /// <summary>Optional explicit image base virtual address override (required for headerless raw dumps).</summary>
    public ulong? ImageBaseOverride { get; init; }

    /// <summary>Optional explicit CPU architecture override (required for headerless raw dumps).</summary>
    public CpuArchitecture ArchitectureOverride { get; init; } = CpuArchitecture.Unknown;

    /// <summary>Optional manual override for Il2CppCodeRegistration virtual address.</summary>
    public ulong? CodeRegistrationVa { get; init; }

    /// <summary>Optional manual override for Il2CppMetadataRegistration virtual address.</summary>
    public ulong? MetadataRegistrationVa { get; init; }
    /// <summary>
    /// Optional user-generated helper signature library,
    /// applied to targets role discovery leaves unknown. Keyed exactly by the
    /// detected Unity version and binary architecture unless
    /// <see cref="HelperSignaturesClosestFallback"/> is set.
    /// </summary>
    public Lifting.Runtime.HelperSignatureLibrary? HelperSignatures { get; init; }

    /// <summary>
    /// Explicit opt-in: when no signature entries match the detected Unity version
    /// exactly, apply the closest library version instead. Reported in
    /// <c>info</c>; never enabled silently.
    /// </summary>
    public bool HelperSignaturesClosestFallback { get; init; }

    /// <summary>Explicit target C# language version; null derives it
    /// from the game's detected Unity version (unknown falls back to
    /// C# 9.0).</summary>
    public ICSharpCode.Decompiler.CSharp.LanguageVersion? CSharpLanguageVersion { get; init; }
}

/// <summary>
/// The root object of an analysis session: locates the game files, loads metadata and the native binary,
/// detects the optional build backup ("Fallback-to-Bare": everything works without it), and exposes the
/// higher-level services (registration, generators, lifter, decompiler) built on top. The GUI and the CLI
/// both drive the tool exclusively through this class, which is what guarantees identical results.
/// </summary>
public sealed partial class Il2CppWorkspace : IDisposable
{
    public GameFiles Files { get; }
    public WorkspaceOptions Options { get; }
    public IDiagnosticSink Sink { get; }
    public GlobalMetadata Metadata { get; }
    public MetadataModel Model { get; }
    public IBinaryImage? Binary { get; }
    public BuildBackupInfo? Backup { get; }
    public GameEnvironment Environment { get; }

    /// <summary>True when a build backup was found and (if a PDB exists) its GUID matches the binary.</summary>
    public bool IsEnhanced => Backup is not null && Backup.PdbMatchesBinary != false;

    public string ModeLabel => IsEnhanced ? Backup!.ModeLabel : BuildBackupDetector.BareModeLabel;

    public string? ResourcesFolder => Files.Archive is null && Metadata.Path is { } p
        ? Path.Combine(Path.GetDirectoryName(Path.GetDirectoryName(p)!)!, "Resources")
        : null;

    private Il2CppWorkspace(GameFiles files, WorkspaceOptions options, IDiagnosticSink sink, GlobalMetadata md, MetadataModel model,
        IBinaryImage? binary, BuildBackupInfo? backup, GameEnvironment env)
    {
        Files = files; Options = options; Sink = sink; Metadata = md; Model = model; Binary = binary; Backup = backup; Environment = env;
    }

    /// <summary>Parses a hex virtual address (accepting optional 0x prefix and separators).</summary>
    public static bool TryParseHexAddress(string? raw, out ulong value)
    {
        value = 0;
        if (string.IsNullOrWhiteSpace(raw)) return false;
        var span = raw.AsSpan().Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            span = span[2..];
        if (span.IsEmpty) return false;
        Span<char> clean = span.Length <= 64 ? stackalloc char[span.Length] : new char[span.Length];
        var len = 0;
        foreach (var ch in span)
        {
            if (ch is '_' or ' ') continue;
            clean[len++] = ch;
        }
        return len > 0 && ulong.TryParse(clean[..len], System.Globalization.NumberStyles.HexNumber,
            System.Globalization.CultureInfo.InvariantCulture, out value);
    }

    /// <summary>Parses a CPU architecture name for raw memory-dump loading.</summary>
    public static bool TryParseArchitecture(string? raw, out CpuArchitecture architecture)
    {
        architecture = raw?.Trim().ToLowerInvariant() switch
        {
            "x64" or "amd64" or "x86_64" or "x86-64" => CpuArchitecture.X64,
            "x86" or "i386" or "i686" => CpuArchitecture.X86,
            "arm64" or "aarch64" => CpuArchitecture.Arm64,
            "arm" or "armv7" or "arm32" => CpuArchitecture.Arm,
            _ => CpuArchitecture.Unknown,
        };
        return architecture != CpuArchitecture.Unknown;
    }

    /// <summary>Loads a game folder. Throws <see cref="MetadataLoadException"/> when metadata is missing or unusable.</summary>
    public static Il2CppWorkspace Load(string path, IDiagnosticSink sink, WorkspaceOptions? options = null)
    {
        options ??= new WorkspaceOptions();
        sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.WorkspaceLoadStarted, $"Loading '{path}'.", new() { File = path });

        var files = GameFolderLocator.Locate(path, sink, options);
        if (files.MetadataPath is null)
        {
            files.Archive?.Dispose();
            throw new MetadataLoadException(files.LoadError ?? $"global-metadata.dat not found under '{path}'.");
        }

        byte[]? metadataXorKey = null;
        if (!string.IsNullOrWhiteSpace(options.MetadataXorKey))
        {
            if (!MetadataDecryptor.TryParseHexKey(options.MetadataXorKey, out metadataXorKey, out var keyError))
            {
                files.Archive?.Dispose();
                sink.Error(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataPossiblyEncrypted, keyError!, new() { File = files.MetadataPath });
                throw new MetadataLoadException(keyError!);
            }
        }

        GlobalMetadata? md = null;
        IBinaryImage? pe = null;
        try
        {
            md = files.Archive?.Metadata is { } metaBuf
                ? GlobalMetadata.Load(metaBuf, sink, metadataXorKey)
                : GlobalMetadata.Load(files.MetadataPath, sink, metadataXorKey);
            var model = MetadataModel.Build(md, sink);
            var binOpts = new BinaryLoadOptions(options.IsMemoryDump, options.ImageBaseOverride, options.ArchitectureOverride);
            var wantsRawDump = options.IsMemoryDump || options.ImageBaseOverride is not null || options.ArchitectureOverride != CpuArchitecture.Unknown;
            if (files.Archive?.Binary is { } binBuf)
            {
                if (PeBinaryImage.IsPe(binBuf.Span))
                    pe = PeBinaryImage.Load(binBuf.VirtualPath, binBuf.ToByteArray(), sink, binOpts);
                else if (ElfBinaryImage.IsElf(binBuf.Span))
                    pe = ElfBinaryImage.Load(binBuf.VirtualPath, binBuf.ToByteArray(), sink, options: binOpts);
                else if (MachOBinaryImage.IsMachO(binBuf.Span))
                    pe = MachOBinaryImage.Load(binBuf.VirtualPath, binBuf.ToByteArray(), sink);
                else if (wantsRawDump)
                    pe = LoadRawDumpOrThrow(binBuf.VirtualPath, binBuf.ToByteArray(), binOpts, sink);
                else
                    sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatUnsupported,
                        "Unrecognized archived native binary format; metadata-only features remain available.", new() { File = binBuf.VirtualPath });
                files.Archive.ReleaseBinary();
            }
            else if (files.BinaryPath is { } bin && (bin.EndsWith(".dll", StringComparison.OrdinalIgnoreCase) || SafeIsPe(bin)))
                pe = PeBinaryImage.Load(bin, sink, binOpts);
            else if (files.BinaryPath is { } wasmPath && WasmFiles.IsWasmPath(wasmPath))
                pe = WasmBinaryImage.Load(wasmPath, sink);
            else if (files.BinaryPath is { } asmJsPath && WebDataExtractor.IsLegacyAsmJsPath(asmJsPath)
                && AsmJsBinaryImage.TryLoad(asmJsPath, sink) is { } asmJsImg)
                pe = asmJsImg;
            else if (files.BinaryPath is { } so && ElfBinaryImage.IsElf(so))
                pe = ElfBinaryImage.Load(so, sink, binOpts);
            else if (files.BinaryPath is { } macho && MachOBinaryImage.IsMachO(macho))
                pe = MachOBinaryImage.Load(macho, sink);
            else if (files.BinaryPath is { } pluginBin && ConsoleBinaryPluginRegistry.TryOpen(pluginBin, sink) is { } pluginImg)
                pe = pluginImg;
            else if (files.BinaryPath is { } rawBin && wantsRawDump)
                pe = LoadRawDumpOrThrow(rawBin, null, binOpts, sink);
            else if (files.BinaryPath is not null)
                sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatUnsupported,
                    "Unrecognized native binary format; metadata-only features remain available.", new() { File = files.BinaryPath });

            BuildBackupInfo? backup = null;
            if (options.UseBuildBackup)
            {
                var cv = (pe as PeBinaryImage)?.GetCodeView();
                backup = BuildBackupDetector.Detect(files.Root, cv is null ? null : new PdbIdentity(cv.Guid, cv.Age), sink);
            }
            else
            {
                sink.Info(DiagnosticCategory.BuildBackup, DiagnosticCodes.BackupNotPresent,
                    $"Build backup skipped. {BuildBackupDetector.BareModeLabel}", new() { File = files.Root });
            }

            var env = EnvironmentDetector.Detect(files.Root, files.DataFolder, files.BinaryPath, model, sink, files.Archive);
            var ws = new Il2CppWorkspace(files, options, sink, md, model, pe, backup, env);
            ws.InitializeNativePipeline();
            sink.Info(DiagnosticCategory.Workspace, DiagnosticCodes.WorkspaceLoadCompleted,
                $"{ws.ModeLabel} {model.Statistics.Types:N0} types, {model.Statistics.Methods:N0} methods loaded.", new() { File = files.Root });
            return ws;
        }
        catch
        {
            pe?.Dispose();
            md?.Dispose();
            files.Archive?.Dispose();
            throw;
        }
    }

    private static bool SafeIsPe(string path)
    {
        try
        {
            using var fs = File.OpenRead(path);
            Span<byte> buf = stackalloc byte[0x40];
            var n = fs.Read(buf);
            if (n < 0x40 || buf[0] != (byte)'M' || buf[1] != (byte)'Z') return false;
            var lfanew = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(buf.Slice(0x3C, 4));
            if (lfanew < 0 || lfanew > fs.Length - 4) return false;
            fs.Position = lfanew;
            Span<byte> sig = stackalloc byte[4];
            return fs.Read(sig) == 4 && sig is [(byte)'P', (byte)'E', 0, 0];
        }
        catch { return false; }
    }

    private static RawDumpBinaryImage LoadRawDumpOrThrow(string path, byte[]? bytes, BinaryLoadOptions opts, IDiagnosticSink sink)
    {
        if (opts.ImageBaseOverride is null || opts.ArchitectureOverride == CpuArchitecture.Unknown)
        {
            var msg = "Unrecognized or headerless raw memory dump requires both --image-base <hex> and --arch <x64|x86|arm64|arm>.";
            sink.Error(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatUnsupported, msg, new() { File = path });
            throw new MetadataLoadException(msg);
        }
        return bytes is not null
            ? RawDumpBinaryImage.Load(path, bytes, sink, opts)
            : RawDumpBinaryImage.Load(path, sink, opts);
    }

    /// <summary>Extension point for the native (registration / lifting) pipeline; see Il2CppWorkspace.Native.cs.</summary>
    partial void InitializeNativePipeline();

    partial void DisposeNativePipeline();

    partial void DisposeViews();

    /// <summary>Finds types by simple name, full name or "Namespace.Name" (case-insensitive fallback).</summary>
    public IReadOnlyList<TypeModel> FindTypes(string name)
    {
        var exact = Model.Types.Where(t => t.FullName == name || t.Name == name).ToList();
        return exact.Count > 0 ? exact : [.. Model.Types.Where(t =>
            t.FullName.Equals(name, StringComparison.OrdinalIgnoreCase) || t.Name.Equals(name, StringComparison.OrdinalIgnoreCase))];
    }

    public TypeModel? DeclaringTypeOf(MethodModel method) =>
        (uint)Metadata.Methods[method.Index].DeclaringType < (uint)Model.Types.Count ? Model.Types[Metadata.Methods[method.Index].DeclaringType] : null;

    public SerializationSummary ExportArtifacts(string outDir, bool includeRawSections = true) =>
        WorkspaceSerializer.ExportAll(Metadata, Model, ResourcesFolder, outDir, Sink, includeRawSections, Files.Archive);

    /// <summary>When held warm by the local CLI daemon, prevents per-command <c>using</c> blocks from disposing it.</summary>
    internal bool KeepAliveForDaemon { get; set; }

    internal void DisposeOwned()
    {
        KeepAliveForDaemon = false;
        Dispose();
    }

    public void Dispose()
    {
        if (KeepAliveForDaemon) return;
        DisposeViews();
        DisposeNativePipeline();
        Binary?.Dispose();
        Metadata.Dispose();
        Files.Archive?.Dispose();
    }
}
