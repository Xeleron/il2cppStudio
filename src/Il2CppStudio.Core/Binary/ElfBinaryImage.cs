using System.Buffers.Binary;
using System.Text;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Binary;

/// <summary>
/// ELF32/ELF64 little-endian shared object (Linux GameAssembly.so, Android libil2cpp.so). Allocated sections are used
/// when the section table exists (finer data/code split), PT_LOAD segments otherwise. The image base is 0 (RVA = vaddr).
/// The file is loaded into memory and dynamic RELATIVE / ABS relocations are applied (<see cref="ElfRelocator"/>) so
/// pointer tables such as Il2CppCodeRegistration read exactly as they do at runtime with a load base of 0.
/// </summary>
public sealed class ElfBinaryImage : IBinaryImage
{
    private readonly byte[] _data;
    private readonly List<(string Name, ulong Rva)> _symbols = [];

    public string Path { get; }
    public BinaryFormat Format => BinaryFormat.Elf;
    public CpuArchitecture Architecture { get; }
    public bool Is64Bit { get; }
    public ulong ImageBase { get; }
    public bool IsMemoryMapped { get; }
    public IReadOnlyList<BinarySection> Sections { get; }
    public ReadOnlyMemory<byte> Data => _data;
    internal IReadOnlyList<(ulong VAddr, ulong FileSize, long Offset, uint Flags)> Segments { get; }
    internal ulong MinLoadVaddr { get; }
    internal (long Offset, ulong Size)? Dynamic { get; private set; }
    internal (long Offset, ulong Size)? DynLibData { get; private set; }
    public int AppliedRelocations { get; }

    private sealed record RawElfSegment(uint Type, uint Flags, long FileOffset, ulong VAddr, ulong FileSize, ulong MemSize);

    private ElfBinaryImage(string path, byte[] data, BinaryLoadOptions? options, IDiagnosticSink sink)
    {
        Path = path; _data = data;
        Is64Bit = data[4] == 2;
        Architecture = BinaryPrimitives.ReadUInt16LittleEndian(data.AsSpan(18)) switch
        {
            0x3E => CpuArchitecture.X64, 0xB7 => CpuArchitecture.Arm64, 0x28 => CpuArchitecture.Arm, 0x03 => CpuArchitecture.X86, _ => CpuArchitecture.Unknown,
        };
        var rawSegs = ReadRawSegments();
        var loadSegs = rawSegs.Where(s => s.Type is 1 or 0x61000010).ToList();
        MinLoadVaddr = loadSegs.Count > 0 ? loadSegs.Min(s => s.VAddr) : 0UL;
        IsMemoryMapped = options?.IsMemoryDump == true || DetectMemoryMappedElf(rawSegs, MinLoadVaddr);
        ImageBase = options?.ImageBaseOverride ?? (IsMemoryMapped ? MinLoadVaddr : 0UL);

        var segList = new List<(ulong, ulong, long, uint)>(loadSegs.Count);
        foreach (var s in loadSegs)
        {
            if (IsMemoryMapped)
            {
                var relOff = s.VAddr >= MinLoadVaddr ? (long)(s.VAddr - MinLoadVaddr) : -1L;
                var memSz = Math.Max(s.MemSize, s.FileSize);
                var avail = relOff >= 0 && relOff < _data.Length ? Math.Min(memSz, (ulong)(_data.Length - relOff)) : 0UL;
                segList.Add((s.VAddr - MinLoadVaddr, avail, Math.Max(0L, relOff), s.Flags));
            }
            else
            {
                segList.Add((s.VAddr, s.FileSize, s.FileOffset, s.Flags));
            }
        }
        Segments = segList;

        foreach (var s in rawSegs)
        {
            if (s.Type == 2)
            {
                Dynamic = IsMemoryMapped && s.VAddr >= MinLoadVaddr
                    ? ((long)(s.VAddr - MinLoadVaddr), Math.Max(s.MemSize, s.FileSize))
                    : (s.FileOffset, s.FileSize);
            }
            else if (s.Type == 0x61000000)
            {
                DynLibData = (s.FileOffset, s.FileSize);
            }
        }

        Sections = !IsMemoryMapped && ReadSections() is { Count: > 0 } secs ? secs
            : [.. Segments.Select((s, i) => new BinarySection($"LOAD{i}", s.VAddr, s.FileSize, s.Offset, (long)s.FileSize, (s.Flags & 1) != 0, (s.Flags & 2) != 0, true))];

        var reloc = new ElfRelocator(this, _data);
        if (IsMemoryMapped)
        {
            // Runtime loader already relocated pointers in memory-mapped dumps; parse .dynamic only.
            reloc.ReadDynamic();
            AppliedRelocations = 0;
        }
        else
        {
            AppliedRelocations = reloc.Apply(sink);
        }
        _symbols.AddRange(reloc.DynamicFunctionSymbols());
        var seenRvas = new HashSet<ulong>(_symbols.Select(s => s.Rva));
        foreach (var sym in reloc.PltImportSymbols())
            if (seenRvas.Add(sym.Rva))
                _symbols.Add(sym);
    }

    public static ElfBinaryImage Load(string path, IDiagnosticSink sink, BinaryLoadOptions? options = null) =>
        Load(path, File.ReadAllBytes(path), sink, formatLabel: null, options);

    public static ElfBinaryImage Load(string path, byte[] data, IDiagnosticSink sink, string? formatLabel = null, BinaryLoadOptions? options = null)
    {
        if (data.Length < 0x40 || data[0] != 0x7F || data[1] != (byte)'E' || data[2] != (byte)'L' || data[3] != (byte)'F' || data[5] != 1)
            throw new InvalidDataException("Not a little-endian ELF file.");
        var img = new ElfBinaryImage(path, data, options, sink);
        var label = formatLabel ?? $"ELF{(img.Is64Bit ? 64 : 32)}";
        sink.Info(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatDetected,
            $"{label} {img.Architecture}{(img.IsMemoryMapped ? $" (memory-mapped, base 0x{img.ImageBase:X})" : "")}, {img.Sections.Count} sections, {img.AppliedRelocations:N0} relocations applied, {img._symbols.Count:N0} exported functions.",
            new() { File = path });
        return img;
    }

    public static bool IsElf(string path)
    {
        using var f = File.OpenRead(path);
        Span<byte> m = stackalloc byte[4];
        return f.Read(m) == 4 && IsElf(m);
    }

    public static bool IsElf(ReadOnlySpan<byte> header) =>
        header.Length >= 4 && header[0] == 0x7F && header[1] == (byte)'E' && header[2] == (byte)'L' && header[3] == (byte)'F';

    public IReadOnlyList<(string Name, ulong Rva)> GetSymbols() => _symbols;

    public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(Sections, rva, out fileOffset);
    public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(Sections, fileOffset, out rva);

    internal ulong Word(long offset) => Is64Bit ? BinaryPrimitives.ReadUInt64LittleEndian(_data.AsSpan((int)offset)) : BinaryPrimitives.ReadUInt32LittleEndian(_data.AsSpan((int)offset));

    private List<RawElfSegment> ReadRawSegments()
    {
        var phoff = (long)Word(Is64Bit ? 0x20 : 0x1C);
        int entSize = BinaryPrimitives.ReadUInt16LittleEndian(_data.AsSpan(Is64Bit ? 0x36 : 0x2A));
        int count = BinaryPrimitives.ReadUInt16LittleEndian(_data.AsSpan(Is64Bit ? 0x38 : 0x2C));
        var minEntSize = Is64Bit ? 56 : 32;
        if (count > 0 && (phoff < 0 || entSize < minEntSize || phoff > _data.Length
                          || (long)count * entSize > _data.Length - phoff))
            throw new InvalidDataException("ELF program header table is outside the file.");
        var list = new List<RawElfSegment>();
