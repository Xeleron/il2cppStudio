using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;

namespace Il2CppStudio.Core.Binary;

/// <summary>
/// Headerless flat memory-dump implementation of <see cref="IBinaryImage"/> for binaries whose PE/ELF/Mach-O headers
/// were wiped or corrupted at dump time. Requires an explicit image base and CPU architecture.
/// </summary>
public sealed class RawDumpBinaryImage : IBinaryImage
{
    private readonly MappedFile? _file;
    private readonly byte[]? _ownedBytes;

    public string Path { get; }
    public BinaryFormat Format => BinaryFormat.RawDump;
    public CpuArchitecture Architecture { get; }
    public bool Is64Bit { get; }
    public ulong ImageBase { get; }
    public IReadOnlyList<BinarySection> Sections { get; }
    public ReadOnlyMemory<byte> Data => _file is not null ? _file.Memory : _ownedBytes;

    private RawDumpBinaryImage(string path, MappedFile? file, byte[]? ownedBytes, long dataLength, CpuArchitecture arch, ulong imageBase)
    {
        if (arch is not (CpuArchitecture.X64 or CpuArchitecture.X86 or CpuArchitecture.Arm64 or CpuArchitecture.Arm))
            throw new ArgumentException($"Unsupported raw memory dump architecture '{arch}'. Specify x64, x86, arm64, or arm.", nameof(arch));

        Path = path;
        _file = file;
        _ownedBytes = ownedBytes;
        Architecture = arch;
        Is64Bit = arch is CpuArchitecture.X64 or CpuArchitecture.Arm64;
        ImageBase = imageBase;
        Sections =
        [
            new BinarySection(".dump", 0, (ulong)Math.Max(0, dataLength), 0, Math.Max(0, dataLength),
                IsExecutable: true, IsWritable: true, IsReadable: true),
        ];
    }

    public static RawDumpBinaryImage Load(string path, IDiagnosticSink sink, BinaryLoadOptions options)
    {
        ArgumentNullException.ThrowIfNull(options);
        if (options.ImageBaseOverride is not { } imageBase)
            throw new ArgumentException("Raw memory dump loading requires --image-base <hex>.", nameof(options));

        var file = MappedFile.Open(path);
        try
        {
            var image = new RawDumpBinaryImage(file.Path, file, null, file.Length, options.ArchitectureOverride, imageBase);
            sink.Info(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatDetected,
                $"Raw memory dump {image.Architecture}, image base 0x{image.ImageBase:X}, {file.Length:N0} bytes.",
                new() { File = path });
            return image;
        }
        catch
        {
            file.Dispose();
            throw;
        }
    }

    public static RawDumpBinaryImage Load(string path, byte[] data, IDiagnosticSink sink, BinaryLoadOptions options)
    {
        ArgumentNullException.ThrowIfNull(options);
        if (options.ImageBaseOverride is not { } imageBase)
            throw new ArgumentException("Raw memory dump loading requires --image-base <hex>.", nameof(options));

        var image = new RawDumpBinaryImage(path, null, data, data.Length, options.ArchitectureOverride, imageBase);
        sink.Info(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatDetected,
            $"Raw memory dump {image.Architecture}, image base 0x{image.ImageBase:X}, {data.Length:N0} bytes.",
            new() { File = path });
        return image;
    }

    public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(Sections, rva, out fileOffset);

    public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(Sections, fileOffset, out rva);

    public void Dispose() => _file?.Dispose();
}
