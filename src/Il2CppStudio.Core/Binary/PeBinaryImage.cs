using System.Buffers.Binary;
using System.Text;
using AsmResolver.PE;
using AsmResolver.PE.Debug;
using AsmResolver.PE.File;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;

namespace Il2CppStudio.Core.Binary;

public sealed record PeExport(string? Name, uint Ordinal, uint Rva);

public sealed record PeImportModule(string Name, int SymbolCount);

public sealed record PeCodeViewInfo(Guid Guid, uint Age, string? PdbPath);

/// <summary>Summary of PE header fields, as reported by AsmResolver.</summary>
public sealed record PeHeaderInfo(
    string Machine,
    uint TimeDateStamp,
    string LinkerVersion,
    string Subsystem,
    ulong ImageBase,
    uint SizeOfImage,
    uint SizeOfCode);

/// <summary>
/// Windows PE implementation of <see cref="IBinaryImage"/>. All header, section, export, import and
/// debug-directory interpretation is delegated to AsmResolver.PE. The memory-mapped view is kept only
/// so later phases can slice raw bytes at an RVA without copying.
/// </summary>
public sealed class PeBinaryImage : IBinaryImage
{
    private readonly MappedFile? _file;
    private readonly byte[]? _ownedBytes;
    private readonly IDiagnosticSink _sink;
    private readonly Lazy<PEImage?> _image;
    private readonly uint _exportDirRva;
    private readonly uint _exportDirSize;

    public string Path { get; }
    public BinaryFormat Format => BinaryFormat.PE;
    public CpuArchitecture Architecture { get; }
    public bool Is64Bit { get; }
    public ulong ImageBase { get; }
    public bool IsMemoryMapped { get; }
    public IReadOnlyList<BinarySection> Sections { get; }
    public ReadOnlyMemory<byte> Data => _file is not null ? _file.Memory : _ownedBytes;
    private long DataLength => _file?.Length ?? _ownedBytes?.Length ?? 0;

    public PEFile? PeFile { get; }
    public PeHeaderInfo Headers { get; }

    private sealed record RawPeInfo(
        MachineType Machine,
        uint TimeDateStamp,
        byte MajorLinkerVersion,
        byte MinorLinkerVersion,
        ushort Subsystem,
        bool Is64Bit,
        ulong ImageBase,
        uint SizeOfImage,
        uint SizeOfCode,
        uint ExportDirRva,
        uint ExportDirSize,
        uint DebugDirRva,
        uint DebugDirSize,
        List<(string Name, uint Rva, uint VirtualSize, uint RawOffset, uint RawSize, uint Characteristics)> Sections);

    private PeBinaryImage(string path, MappedFile? file, byte[]? ownedBytes, PEFile peFile, BinaryLoadOptions? options, IDiagnosticSink sink)
    {
        Path = path;
        _file = file;
        _ownedBytes = ownedBytes;
        _sink = sink;
        PeFile = peFile;
        IsMemoryMapped = false;

        var fh = peFile.FileHeader;
        var oh = peFile.OptionalHeader;

        Architecture = MapMachine(fh.Machine);
        Is64Bit = oh.Magic == OptionalHeaderMagic.PE32Plus;
        ImageBase = options?.ImageBaseOverride ?? oh.ImageBase;

        Sections = [.. peFile.Sections.Select(s => new BinarySection(
            s.Name.ToString(), s.Rva, s.GetVirtualSize(), (long)s.Offset, s.GetPhysicalSize(),
            s.IsMemoryExecute, s.IsMemoryWrite, s.IsMemoryRead))];

        // Sections that reach past the readable bytes make every pointer table read as empty, which surfaces as
        // "registration not found"; say what is actually wrong instead.
        var requiredBytes = Sections.Select(s => s.FileOffset + s.RawSize).DefaultIfEmpty(0).Max();
        if (requiredBytes > DataLength)
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.BinaryTruncated,
                $"Only {DataLength:N0} of {requiredBytes:N0} bytes described by the section table are readable; " +
                "registration tables cannot be located in a truncated image.", new() { File = Path });

        Headers = new PeHeaderInfo(
            fh.Machine.ToString(),
            fh.TimeDateStamp,
            $"{oh.MajorLinkerVersion}.{oh.MinorLinkerVersion:D2}",
            oh.SubSystem.ToString(),
            ImageBase,
            oh.SizeOfImage,
            oh.SizeOfCode);

        _image = new Lazy<PEImage?>(() =>
        {
            try { return PEImage.FromFile(PeFile); }
            catch (Exception ex)
            {
                _sink.Error(DiagnosticCategory.Binary, DiagnosticCodes.PeParseFailed,
                    $"AsmResolver could not read the PE data directories: {ex.Message}", new() { File = Path }, ex);
                return null;
            }
        });
    }

    private PeBinaryImage(string path, MappedFile? file, byte[]? ownedBytes, RawPeInfo raw, BinaryLoadOptions? options, IDiagnosticSink sink)
    {
        Path = path;
        _file = file;
        _ownedBytes = ownedBytes;
        _sink = sink;
        PeFile = null;
        IsMemoryMapped = true;
        _exportDirRva = raw.ExportDirRva;
        _exportDirSize = raw.ExportDirSize;

        Architecture = MapMachine(raw.Machine);
        Is64Bit = raw.Is64Bit;
        ImageBase = options?.ImageBaseOverride ?? raw.ImageBase;

        var len = DataLength;
        Sections = [.. raw.Sections.Select(s =>
        {
            var vsize = Math.Max(s.VirtualSize, s.RawSize);
            var rawAvail = s.Rva < len ? Math.Min((long)vsize, len - s.Rva) : 0L;
            return new BinarySection(
                s.Name,
                s.Rva,
                vsize,
                s.Rva,
                Math.Max(0L, rawAvail),
                (s.Characteristics & 0x20000000u) != 0,
                (s.Characteristics & 0x80000000u) != 0,
                (s.Characteristics & 0x40000000u) != 0);
        })];

        Headers = new PeHeaderInfo(
            raw.Machine.ToString(),
            raw.TimeDateStamp,
            $"{raw.MajorLinkerVersion}.{raw.MinorLinkerVersion:D2}",
            ((SubSystem)raw.Subsystem).ToString(),
            ImageBase,
            raw.SizeOfImage,
            raw.SizeOfCode);

        _image = new Lazy<PEImage?>(() => null);
    }

    private static CpuArchitecture MapMachine(MachineType machine) => machine switch
    {
        MachineType.I386 => CpuArchitecture.X86,
        MachineType.Amd64 => CpuArchitecture.X64,
        MachineType.Arm64 => CpuArchitecture.Arm64,
        MachineType.Arm or MachineType.ArmNt or MachineType.Thumb => CpuArchitecture.Arm,
        _ => CpuArchitecture.Unknown,
    };

    public static PeBinaryImage Load(string path, IDiagnosticSink sink, BinaryLoadOptions? options = null)
    {
        var file = MappedFile.Open(path);
        try
        {
            var span = file.Memory.Span;
            var useMemoryMap = TryParseRawHeaders(span, out var raw)
                && (options?.IsMemoryDump == true || LooksMemoryMapped(span, raw!));
            PeBinaryImage image;
            if (useMemoryMap && raw is not null)
            {
                image = new PeBinaryImage(file.Path, file, null, raw, options, sink);
            }
            else
            {
                var pe = PEFile.FromFile(file.Path);
                image = new PeBinaryImage(file.Path, file, null, pe, options, sink);
            }
            sink.Info(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatDetected,
                $"PE {image.Architecture}{(image.IsMemoryMapped ? " (memory-mapped)" : "")}, image base 0x{image.ImageBase:X}, {image.Sections.Count} sections.", new() { File = path });
            return image;
        }
        catch (Exception ex)
        {
            file.Dispose();
            sink.Error(DiagnosticCategory.Binary, DiagnosticCodes.PeParseFailed, $"Not a valid PE file: {ex.Message}", new() { File = path }, ex);
            throw;
        }
    }

    public static PeBinaryImage Load(string path, byte[] data, IDiagnosticSink sink, BinaryLoadOptions? options = null)
    {
        try
        {
            var useMemoryMap = TryParseRawHeaders(data, out var raw)
                && (options?.IsMemoryDump == true || LooksMemoryMapped(data, raw!));
            PeBinaryImage image;
            if (useMemoryMap && raw is not null)
            {
                image = new PeBinaryImage(path, null, data, raw, options, sink);
            }
            else
            {
                var pe = PEFile.FromBytes(data);
                image = new PeBinaryImage(path, null, data, pe, options, sink);
            }
            sink.Info(DiagnosticCategory.Binary, DiagnosticCodes.BinaryFormatDetected,
                $"PE {image.Architecture}{(image.IsMemoryMapped ? " (memory-mapped)" : "")}, image base 0x{image.ImageBase:X}, {image.Sections.Count} sections.", new() { File = path });
            return image;
        }
        catch (Exception ex)
        {
            sink.Error(DiagnosticCategory.Binary, DiagnosticCodes.PeParseFailed, $"Not a valid PE file: {ex.Message}", new() { File = path }, ex);
            throw;
        }
    }

    public static bool IsPe(ReadOnlySpan<byte> data)
    {
        if (data.Length < 0x40 || data[0] != (byte)'M' || data[1] != (byte)'Z')
            return false;
        var lfanew = System.Buffers.Binary.BinaryPrimitives.ReadInt32LittleEndian(data.Slice(0x3C, 4));
        return lfanew >= 0 && lfanew + 4 <= data.Length
            && data[lfanew] == (byte)'P' && data[lfanew + 1] == (byte)'E'
            && data[lfanew + 2] == 0 && data[lfanew + 3] == 0;
    }

    public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(Sections, rva, out fileOffset);

    public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(Sections, fileOffset, out rva);

    public IReadOnlyList<PeExport> GetExports()
    {
        if (IsMemoryMapped)
            return ReadMemoryMappedExports();
        try
        {
            var exports = _image.Value?.Exports;
            return exports is null ? [] : [.. exports.Entries.Select(e => new PeExport(e.Name, e.Ordinal, e.Address.Rva))];
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.ExportsParseFailed, $"Export directory unreadable: {ex.Message}", new() { File = Path }, ex);
            return [];
        }
    }

    private List<PeExport> ReadMemoryMappedExports()
    {
        var list = new List<PeExport>();
        if (_exportDirRva == 0 || _exportDirSize < 40) return list;
        var span = Data.Span;
        if ((ulong)_exportDirRva + 40 > (ulong)span.Length) return list;

        var ordinalBase = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)_exportDirRva + 16, 4));
        var numFunctions = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)_exportDirRva + 20, 4));
        var numNames = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)_exportDirRva + 24, 4));
        var addrOfFuncs = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)_exportDirRva + 28, 4));
        var addrOfNames = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)_exportDirRva + 32, 4));
        var addrOfOrds = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)_exportDirRva + 36, 4));
        if (numFunctions > 200_000 || numNames > 200_000) return list;
        if ((ulong)addrOfFuncs + (ulong)numFunctions * 4 > (ulong)span.Length) return list;

        var namesByIndex = new Dictionary<uint, string>();
        if (numNames > 0
            && (ulong)addrOfNames + (ulong)numNames * 4 <= (ulong)span.Length
            && (ulong)addrOfOrds + (ulong)numNames * 2 <= (ulong)span.Length)
        {
            for (uint i = 0; i < numNames; i++)
            {
                var nameRva = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)(addrOfNames + i * 4), 4));
                var ordIdx = BinaryPrimitives.ReadUInt16LittleEndian(span.Slice((int)(addrOfOrds + i * 2), 2));
                var name = ReadAsciiZ(span, nameRva);
                if (name is not null)
                    namesByIndex[ordIdx] = name;
            }
        }

        for (uint i = 0; i < numFunctions; i++)
        {
            var rva = BinaryPrimitives.ReadUInt32LittleEndian(span.Slice((int)(addrOfFuncs + i * 4), 4));
            if (rva == 0) continue;
            namesByIndex.TryGetValue(i, out var name);
            list.Add(new PeExport(name, ordinalBase + i, rva));
        }
        return list;
    }

    private static bool TryParseRawHeaders(ReadOnlySpan<byte> data, out RawPeInfo? info)
    {
        info = null;
        if (!IsPe(data)) return false;
        var lfanew = BinaryPrimitives.ReadInt32LittleEndian(data.Slice(0x3C, 4));
        if (lfanew + 24 > data.Length) return false;

        var machine = (MachineType)BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(lfanew + 4, 2));
        var numSections = BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(lfanew + 6, 2));
        var timeStamp = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(lfanew + 8, 4));
        var optSize = BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(lfanew + 20, 2));
        var optOff = lfanew + 24;
        if (optSize < 2 || optOff + optSize > data.Length) return false;

        var magic = BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(optOff, 2));
        var is64 = magic == 0x20B;
        if (!is64 && magic != 0x10B) return false;
        if (optOff + (is64 ? 112 : 96) > data.Length) return false;

        var majorLinker = data[optOff + 2];
        var minorLinker = data[optOff + 3];
        var sizeOfCode = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(optOff + 4, 4));
        var imageBase = is64
            ? BinaryPrimitives.ReadUInt64LittleEndian(data.Slice(optOff + 24, 8))
            : BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(optOff + 28, 4));
        var sizeOfImage = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(optOff + 56, 4));
        var subsystem = BinaryPrimitives.ReadUInt16LittleEndian(data.Slice(optOff + 68, 2));
        var numDataDirs = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(optOff + (is64 ? 108 : 92), 4));
        var ddOff = optOff + (is64 ? 112 : 96);

        uint exportRva = 0, exportSize = 0, debugRva = 0, debugSize = 0;
        if (numDataDirs > 0 && ddOff + 8 <= data.Length)
        {
            exportRva = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(ddOff, 4));
            exportSize = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(ddOff + 4, 4));
        }
        if (numDataDirs > 6 && ddOff + 6 * 8 + 8 <= data.Length)
        {
            debugRva = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(ddOff + 6 * 8, 4));
            debugSize = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(ddOff + 6 * 8 + 4, 4));
        }

        var secOff = optOff + optSize;
        if (numSections > 256 || secOff + numSections * 40 > data.Length) return false;
        var sections = new List<(string, uint, uint, uint, uint, uint)>(numSections);
        for (var i = 0; i < numSections; i++)
        {
            var s = secOff + i * 40;
            var nameSpan = data.Slice(s, 8);
            var nul = nameSpan.IndexOf((byte)0);
            var name = Encoding.ASCII.GetString(nul >= 0 ? nameSpan[..nul] : nameSpan);
            var vsize = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(s + 8, 4));
            var rva = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(s + 12, 4));
            var rawSize = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(s + 16, 4));
            var rawOff = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(s + 20, 4));
            var chars = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice(s + 36, 4));
            sections.Add((name, rva, vsize, rawOff, rawSize, chars));
        }

        info = new RawPeInfo(machine, timeStamp, majorLinker, minorLinker, subsystem, is64,
            imageBase, sizeOfImage, sizeOfCode, exportRva, exportSize, debugRva, debugSize, sections);
        return true;
    }

    private static bool LooksMemoryMapped(ReadOnlySpan<byte> data, RawPeInfo raw)
    {
        if (raw.Sections.Count == 0) return false;
        var anyShifted = raw.Sections.Any(s => s.VirtualSize > 0 && s.Rva != s.RawOffset);
        if (!anyShifted) return false;

        var maxVirtEnd = raw.Sections.Select(s => (ulong)s.Rva + Math.Max(s.VirtualSize, s.RawSize)).DefaultIfEmpty(0UL).Max();
        var minRequired = Math.Max((ulong)raw.SizeOfImage, maxVirtEnd);
        if ((ulong)data.Length < minRequired) return false;

        long? RvaToRaw(uint rva)
        {
            foreach (var s in raw.Sections)
                if (rva >= s.Rva && rva < s.Rva + s.RawSize)
                    return s.RawOffset + (long)(rva - s.Rva);
            return null;
        }

        // Strong positive evidence #1: Export directory name resolves cleanly at VA offset, not at raw offset.
        if (raw.ExportDirRva != 0 && raw.ExportDirSize >= 40)
        {
            var vaOk = (ulong)raw.ExportDirRva + 40 <= (ulong)data.Length
                && IsPlausibleExportName(ReadAsciiZ(data, BinaryPrimitives.ReadUInt32LittleEndian(data.Slice((int)raw.ExportDirRva + 12, 4))));
            var rawOff = RvaToRaw(raw.ExportDirRva);
            var rawOk = rawOff is { } ro && ro >= 0 && ro + 40 <= data.Length
                && RvaToRaw(BinaryPrimitives.ReadUInt32LittleEndian(data.Slice((int)ro + 12, 4))) is { } nameRo
                && IsPlausibleExportName(ReadAsciiZ(data, (uint)nameRo));
            if (vaOk && !rawOk) return true;
            if (rawOk && !vaOk) return false;
        }

        // Strong positive evidence #2: CodeView RSDS magic resolves at VA offset only.
        if (raw.DebugDirRva != 0 && raw.DebugDirSize >= 28 && (ulong)raw.DebugDirRva + 28 <= (ulong)data.Length)
        {
            var vaType = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice((int)raw.DebugDirRva + 12, 4));
            var vaPtr = BinaryPrimitives.ReadUInt32LittleEndian(data.Slice((int)raw.DebugDirRva + 20, 4));
            var vaRsds = vaType == 2 && (ulong)vaPtr + 4 <= (ulong)data.Length
                && data.Slice((int)vaPtr, 4) is [(byte)'R', (byte)'S', (byte)'D', (byte)'S'];
            var rawOff = RvaToRaw(raw.DebugDirRva);
            var rawRsds = rawOff is { } ro && ro >= 0 && ro + 28 <= data.Length
                && BinaryPrimitives.ReadUInt32LittleEndian(data.Slice((int)ro + 12, 4)) == 2
                && BinaryPrimitives.ReadUInt32LittleEndian(data.Slice((int)ro + 24, 4)) is var rawPtr
                && (ulong)rawPtr + 4 <= (ulong)data.Length
                && data.Slice((int)rawPtr, 4) is [(byte)'R', (byte)'S', (byte)'D', (byte)'S'];
            if (vaRsds && !rawRsds) return true;
            if (rawRsds && !vaRsds) return false;
        }

        // Evidence #3: Exact SizeOfImage dump where file size exceeds raw section end and first shifted section has bytes at VA only.
        var maxRawEnd = raw.Sections.Select(s => (long)s.RawOffset + s.RawSize).DefaultIfEmpty(0L).Max();
        if (data.Length == raw.SizeOfImage && maxRawEnd < data.Length)
        {
            var first = raw.Sections.FirstOrDefault(s => s.VirtualSize > 0 && s.Rva != s.RawOffset);
            if (first.VirtualSize > 0 && first.Rva < data.Length && data[(int)first.Rva] != 0)
            {
                if (first.RawOffset >= data.Length || data[(int)first.RawOffset] == 0)
                    return true;
            }
        }

        return false;
    }

    private static bool IsPlausibleExportName(string? name) =>
        name is { Length: >= 5 and <= 128 }
        && name.All(c => c >= 0x20 && c <= 0x7E)
        && (name.EndsWith(".dll", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".exe", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".prx", StringComparison.OrdinalIgnoreCase));

    private static string? ReadAsciiZ(ReadOnlySpan<byte> data, uint offset, int maxLen = 256)
    {
        if (offset >= data.Length) return null;
        var span = data[(int)offset..];
        if (span.Length > maxLen) span = span[..maxLen];
        var nul = span.IndexOf((byte)0);
        if (nul <= 0) return null;
        return Encoding.ASCII.GetString(span[..nul]);
    }

    public IReadOnlyList<PeImportModule> GetImports()
    {
        try
        {
            var imports = _image.Value?.Imports;
            return imports is null ? [] : [.. imports.Select(m => new PeImportModule(m.Name ?? "<unnamed>", m.Symbols.Count))];
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.ImportsParseFailed, $"Import directory unreadable: {ex.Message}", new() { File = Path }, ex);
            return [];
        }
    }

    public IReadOnlyDictionary<ulong, string> GetImportSlotNames()
    {
        var map = new Dictionary<ulong, string>();
        try
        {
            var imports = _image.Value?.Imports;
            if (imports is null) return map;
            var imageBase = ImageBase;
            foreach (var mod in imports)
            {
                foreach (var sym in mod.Symbols)
                {
                    if (sym.AddressTableEntry is { Rva: > 0 } entry && !string.IsNullOrEmpty(sym.Name))
                        map[imageBase + entry.Rva] = sym.Name;
                }
            }
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.ImportsParseFailed, $"Import directory unreadable: {ex.Message}", new() { File = Path }, ex);
        }
        return map;
    }

    public PeCodeViewInfo? GetCodeView()
    {
        try
        {
            var debug = _image.Value?.DebugData;
            if (debug is null) return null;
            foreach (var entry in debug)
                if (entry.Contents is RsdsDataSegment rsds)
                    return new PeCodeViewInfo(rsds.Guid, rsds.Age, rsds.Path);
            return null;
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.DebugDirectoryParseFailed, $"Debug directory unreadable: {ex.Message}", new() { File = Path }, ex);
            return null;
        }
    }

    /// <summary>
    /// x64 RUNTIME_FUNCTION entries from the exception directory (.pdata): exact [begin, end) RVA ranges of
    /// every non-leaf function, which gives precise method boundaries without heuristics.
    /// </summary>
    public IReadOnlyList<(uint Begin, uint End)> GetRuntimeFunctions()
    {
        try
        {
            var dir = _image.Value?.Exceptions;
            if (dir is null) return [];
            var raw = new List<(uint Begin, uint End, uint ParentBegin)>();
            foreach (var f in dir.GetFunctions())
                if (f is AsmResolver.PE.Exceptions.X64RuntimeFunction x)
                {
                    var parent = x.UnwindInfo is { IsChained: true, ChainedFunction: { } c } ? c.Begin.Rva : x.Begin.Rva;
                    raw.Add((x.Begin.Rva, x.End.Rva, parent));
                }
            raw.Sort();
            // MSVC splits large functions into chained fragments (one RUNTIME_FUNCTION per prolog-less region, e.g.
            // shrink-wrapped saves). A fragment may chain to another fragment, so follow the chain to its root entry,
            // then merge every fragment of the same root into one extent.
            var parentOf = new Dictionary<uint, uint>();
            foreach (var (begin, _, parent) in raw) parentOf.TryAdd(begin, parent);
            uint Root(uint b)
            {
                for (var guard = 0; guard < 64 && parentOf.TryGetValue(b, out var p) && p != b; guard++) b = p;
                return b;
            }
            var extents = new Dictionary<uint, (uint Begin, uint End)>();
            foreach (var (begin, end, _) in raw)   // sorted by begin
            {
                var root = Root(begin);
                if (!extents.TryGetValue(root, out var e)) { extents[root] = (begin, end); continue; }
                // Adjacent fragment (allowing int3/alignment padding) extends the function; a distant cold fragment
                // is left out so the extent never swallows unrelated functions.
                if (begin <= e.End + 0x40) extents[root] = (e.Begin, Math.Max(e.End, end));
            }
            var list = extents.Values.Select(e => (e.Begin, e.End)).OrderBy(e => e.Begin).ToList();
            return list;
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.PeParseFailed, $"Exception directory unreadable: {ex.Message}", new() { File = Path }, ex);
            return [];
        }
    }

    private Dictionary<uint, uint>? _handlerDataByBegin;

    /// <summary>
    /// MSVC C++ exception metadata for the function starting at <paramref name="beginRva"/>,
    /// or null when the function has no exception handler, its handler data is not a
    /// classic FuncInfo, or any table fails bounds validation. Attribution only:
    /// catch funclet ranges and protected states, no managed catch typing.
    /// </summary>
    public X64ExceptionInfo? GetExceptionInfo(uint beginRva)
    {
        try
        {
            _handlerDataByBegin ??= BuildHandlerDataMap();
            if (!_handlerDataByBegin.TryGetValue(beginRva, out var dataRva) || dataRva == 0)
            {
                Diagnostics.ShapeCounters.Hit("eh-stage:no-handler-entry");
                return null;
            }
            // Handler data's first dword is the FuncInfo RVA (classic or
            // compressed layout); structured-exception scope tables store a
            // small count there instead and decline inside the parser.
            var parsed = X64ExceptionInfoParser.TryParseLanguageData(ReadRva, dataRva, beginRva);
            if (parsed is null && Diagnostics.ShapeCounters.Enabled
                && ReadRva(dataRva, 4) is { } firstBytes)
            {
                var first = System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(firstBytes);
                Diagnostics.ShapeCounters.Hit(
                    $"eh-stage:parse-decline:{(first < 0x100 ? "scope-table" : "funcinfo-invalid")}");
                var atFirst = first >= 0x100 ? ReadRva(first, 4) : null;
                var atClass = atFirst is null ? "unmapped"
                    : System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(atFirst) is var magic
                        && (magic & 0x1FFFFFFF) is 0x19930520 or 0x19930521 or 0x19930522 ? "classic"
                    : atFirst[0] is 0x38 or 0x68 or 0x60 or 0x48 or 0x39 or 0x28 or 0x18 or 0x08 ? "compressed"
                    : "other";
                Diagnostics.ShapeCounters.Hit(
                    $"eh-decline-detail:direct-byte{firstBytes[0]:X2}:at-first={atClass}");
            }
            Diagnostics.ShapeCounters.Hit(parsed is null ? "eh-stage:parse-decline" : "eh-stage:parsed");
            return parsed;
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.Binary, DiagnosticCodes.PeParseFailed,
                $"Exception metadata unreadable: {ex.Message}", new() { File = Path }, ex);
            return null;
        }
    }

    private Dictionary<uint, uint> BuildHandlerDataMap()
    {
        var map = new Dictionary<uint, uint>();
        var dir = _image.Value?.Exceptions;
        if (dir is null) return map;
        var functions = 0;
        var withHandler = 0;
        foreach (var f in dir.GetFunctions())
        {
            functions++;
            if (f is AsmResolver.PE.Exceptions.X64RuntimeFunction x
                && x.UnwindInfo is { IsExceptionHandler: true } unwind)
            {
                withHandler++;
                map.TryAdd(x.Begin.Rva, unwind.ExceptionHandlerData?.Rva ?? 0);
            }
        }
        Diagnostics.ShapeCounters.Hit(
            $"eh-map:functions{(functions > 0 ? "some" : "none")}:handler{(withHandler > 0 ? "some" : "none")}");
        if (Diagnostics.ShapeCounters.Enabled)
            Console.Error.WriteLine($"eh-map: {functions} runtime functions, {withHandler} with exception handler");
        return map;
    }

    private byte[]? ReadRva(uint rva, int count)
    {
        if (count < 0 || !TryRvaToFileOffset(rva, out var offset)) return null;
        var data = Data;
        if (offset < 0 || offset + count > data.Length) return null;
        return data.Slice((int)offset, count).ToArray();
    }

    public void Dispose() => _file?.Dispose();

    public IReadOnlyList<(string Name, ulong Rva)> GetSymbols() => [.. GetExports().Where(e => e.Name is not null).Select(e => (e.Name!, (ulong)e.Rva))];

    public IReadOnlyList<(uint Begin, uint End)> GetFunctionTable() => GetRuntimeFunctions();
}
