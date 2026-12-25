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
        for (var i = 0; i < count; i++)
        {
            var p = phoff + (long)i * entSize;
            var type = BinaryPrimitives.ReadUInt32LittleEndian(_data.AsSpan((int)p));
            uint flags = Is64Bit ? BinaryPrimitives.ReadUInt32LittleEndian(_data.AsSpan((int)p + 4)) : BinaryPrimitives.ReadUInt32LittleEndian(_data.AsSpan((int)p + 24));
            long off = Is64Bit ? (long)Word(p + 8) : (long)Word(p + 4);
            ulong vaddr = Is64Bit ? Word(p + 16) : Word(p + 8);
            ulong filesz = Is64Bit ? Word(p + 32) : Word(p + 16);
            ulong memsz = Is64Bit ? Word(p + 40) : Word(p + 20);
            list.Add(new RawElfSegment(type, flags, off, vaddr, filesz, memsz));
        }
        // Segment bounds: fail fast on segments outside the file, unless the
        // segment is plausible as a memory-mapped dump region (its virtual
        // span relative to the lowest load address fits inside the dump).
        var loadSegs = list.Where(s => s.Type is 1 or 0x61000010).ToList();
        var minLoadVaddr = loadSegs.Count > 0 ? loadSegs.Min(s => s.VAddr) : 0UL;
        foreach (var s in list)
        {
            if (s.Type is not (1 or 2 or 0x61000000 or 0x61000010)) continue;
            if (s.FileOffset >= 0 && s.FileSize <= (ulong)_data.Length
                && s.FileOffset <= _data.Length - (long)s.FileSize) continue;
            var mmapPlausible = s.VAddr >= minLoadVaddr
                && s.VAddr - minLoadVaddr <= (ulong)_data.Length
                && s.FileSize <= (ulong)_data.Length - (s.VAddr - minLoadVaddr);
            if (!mmapPlausible)
                throw new InvalidDataException("ELF segment extends outside the file.");
        }
        return list;
    }

    private bool DetectMemoryMappedElf(List<RawElfSegment> rawSegs, ulong minLoadVaddr)
    {
        var loadSegs = rawSegs.Where(s => s.Type is 1 or 0x61000010).ToList();
        if (loadSegs.Count == 0) return false;
        if (!loadSegs.Any(s => s.VAddr - minLoadVaddr != (ulong)Math.Max(0, s.FileOffset) && s.MemSize > 0))
            return false;

        var maxVirtSpan = loadSegs.Max(s => (s.VAddr - minLoadVaddr) + Math.Max(s.MemSize, s.FileSize));
        if ((ulong)_data.Length < maxVirtSpan) return false;

        var dyn = rawSegs.FirstOrDefault(s => s.Type == 2);
        if (dyn is not null && dyn.VAddr >= minLoadVaddr)
        {
            var dynVirtOff = (long)(dyn.VAddr - minLoadVaddr);
            var dynVirtOk = HasPlausibleDynamicEntries(dynVirtOff, Math.Max(dyn.MemSize, dyn.FileSize));
            var dynFileOk = HasPlausibleDynamicEntries(dyn.FileOffset, dyn.FileSize);
            if (dynVirtOk && !dynFileOk) return true;
            if (dynFileOk && !dynVirtOk) return false;
        }

        var shoff = (long)Word(Is64Bit ? 0x28 : 0x20);
        if (shoff >= _data.Length && dyn is not null && dyn.VAddr >= minLoadVaddr
            && HasPlausibleDynamicEntries((long)(dyn.VAddr - minLoadVaddr), Math.Max(dyn.MemSize, dyn.FileSize)))
            return true;

        return false;
    }

    private bool HasPlausibleDynamicEntries(long off, ulong size)
    {
        var ptr = Is64Bit ? 8 : 4;
        var ent = 2 * ptr;
        if (off < 0 || size < (ulong)ent || off + (long)size > _data.Length) return false;
        bool sawStrTab = false, sawSymTab = false, sawNull = false;
        var maxEntries = (int)Math.Min(size / (ulong)ent, 256UL);
        for (var i = 0; i < maxEntries; i++)
        {
            var p = off + i * ent;
            var tag = (long)Word(p);
            if (tag == 0) { sawNull = true; break; }
            if (tag == 5) sawStrTab = true;
            else if (tag == 6) sawSymTab = true;
        }
        return sawNull && sawStrTab && sawSymTab;
    }

    private List<BinarySection> ReadSections()
    {
        var shoff = (long)Word(Is64Bit ? 0x28 : 0x20);
        int entSize = BinaryPrimitives.ReadUInt16LittleEndian(_data.AsSpan(Is64Bit ? 0x3A : 0x2E));
        int count = BinaryPrimitives.ReadUInt16LittleEndian(_data.AsSpan(Is64Bit ? 0x3C : 0x30));
        int strIdx = BinaryPrimitives.ReadUInt16LittleEndian(_data.AsSpan(Is64Bit ? 0x3E : 0x32));
        var result = new List<BinarySection>();
        var minEntSize = Is64Bit ? 64 : 40;
        if (shoff <= 0 || count == 0 || entSize < minEntSize || shoff > _data.Length
            || (long)count * entSize > _data.Length - shoff || strIdx >= count) return result;
        long Field(int i, int off64, int off32) => shoff + (long)i * entSize + (Is64Bit ? off64 : off32);
        var strOff = (long)Word(Field(strIdx, 0x18, 0x10));
        for (var i = 0; i < count; i++)
        {
            var type = BinaryPrimitives.ReadUInt32LittleEndian(_data.AsSpan((int)Field(i, 4, 4)));
            var flags = Word(Field(i, 8, 8));
            if ((flags & 2) == 0) continue;   // SHF_ALLOC
            var addr = Word(Field(i, 0x10, 0x0C));
            var off = (long)Word(Field(i, 0x18, 0x10));
            var size = Word(Field(i, 0x20, 0x14));
            var nameOff = BinaryPrimitives.ReadUInt32LittleEndian(_data.AsSpan((int)Field(i, 0, 0)));
            var nameStart = strOff + nameOff;
            var nameEnd = nameStart >= 0 && nameStart < _data.Length ? Array.IndexOf(_data, (byte)0, (int)nameStart) : -1;
            var name = nameEnd > nameStart ? Encoding.ASCII.GetString(_data, (int)nameStart, nameEnd - (int)nameStart) : $"sec{i}";
            var raw = type == 8 ? 0 : (long)size;   // SHT_NOBITS (.bss) has no file data
            result.Add(new BinarySection(name, addr, size, off, raw, (flags & 4) != 0, (flags & 1) != 0, true));
        }
        return result;
    }

    public void Dispose() { }
}
