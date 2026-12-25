using System.Buffers.Binary;
using System.Text;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class MemoryDumpAndRegistrationOverrideTests
{
    private static byte[] BuildMinimalV29Metadata(string imageName = "TestAsm.dll")
    {
        var ver = new MetadataVersion(29);
        var hdrSize = MetadataHeader.SizeFor(ver);
        var sections = MetadataHeader.SectionNames(ver);
        var bytes = new List<byte>(new byte[hdrSize]);

        void Pad4()
        {
            while ((bytes.Count & 3) != 0) bytes.Add(0);
        }
        void WriteI32(int val)
        {
            Span<byte> b = stackalloc byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(b, val);
            bytes.AddRange(b.ToArray());
        }
        void WriteU32(uint val) => WriteI32(unchecked((int)val));
        void WriteU16(ushort val)
        {
            Span<byte> b = stackalloc byte[2];
            BinaryPrimitives.WriteUInt16LittleEndian(b, val);
            bytes.AddRange(b.ToArray());
        }

        var map = new Dictionary<string, (int Offset, int Size)>(StringComparer.Ordinal);
        int AddString(Dictionary<string, int> pool, string s)
        {
            if (pool.TryGetValue(s, out var idx)) return idx;
            var start = map["string"].Size;
            var raw = Encoding.UTF8.GetBytes(s);
            bytes.AddRange(raw);
            bytes.Add(0);
            map["string"] = (map["string"].Offset, start + raw.Length + 1);
            pool[s] = start;
            return start;
        }

        var strPool = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var (name, _) in sections)
        {
            Pad4();
            var off = bytes.Count;
            switch (name)
            {
                case "string":
                    map[name] = (off, 0);
                    AddString(strPool, "");
                    AddString(strPool, imageName);
                    AddString(strPool, "TestAsm");
                    AddString(strPool, "MyType");
                    AddString(strPool, "MyMethod");
                    AddString(strPool, "myField");
                    break;
                case "methods":
                    // 1 method (32 bytes in v29)
                    WriteI32(strPool["MyMethod"]); // name
                    WriteI32(0); // declaringType
                    WriteI32(0); // returnType
                    WriteI32(0); // parameterStart
                    WriteI32(-1); // genericContainerIndex
                    WriteU32(0x06000001u); // token
                    WriteU16(0x0086); // flags (public)
                    WriteU16(0); // iflags
                    WriteU16(ushort.MaxValue); // slot
                    WriteU16(0); // paramCount
                    map[name] = (off, bytes.Count - off);
                    break;
                case "fields":
                    // 1 field (12 bytes in v29)
                    WriteI32(strPool["myField"]); // name
                    WriteI32(1); // typeIndex
                    WriteU32(0x04000001u); // token
                    map[name] = (off, bytes.Count - off);
                    break;
                case "typeDefinitions":
                    // 1 type (88 bytes in v29)
                    WriteI32(strPool["MyType"]);
                    WriteI32(strPool[""]);
                    WriteI32(0); // byvalTypeIndex
                    WriteI32(-1); // declaring
                    WriteI32(-1); // parent
                    WriteI32(-1); // element
                    WriteI32(-1); // genericContainer
                    WriteU32(0x00100001u); // flags (public class)
                    WriteI32(0); // fieldStart
                    WriteI32(0); // methodStart
                    WriteI32(0); // eventStart
                    WriteI32(0); // propStart
                    WriteI32(0); // nestedStart
                    WriteI32(0); // ifStart
                    WriteI32(0); // vtableStart
                    WriteI32(0); // ifOffStart
                    WriteU16(1); // methodCount
                    WriteU16(0); // propCount
                    WriteU16(1); // fieldCount
                    WriteU16(0); // eventCount
                    WriteU16(0); // nestedCount
                    WriteU16(0); // vtableCount
                    WriteU16(0); // ifCount
                    WriteU16(0); // ifOffCount
                    WriteU32(0); // bitfield
                    WriteU32(0x02000001u); // token
                    map[name] = (off, bytes.Count - off);
                    break;
                case "images":
                    // 1 image (40 bytes in v29)
                    WriteI32(strPool[imageName]);
                    WriteI32(0); // assemblyIndex
                    WriteI32(0); // typeStart
                    WriteU32(1); // typeCount
                    WriteI32(0); // exportedTypeStart
                    WriteU32(0); // exportedTypeCount
                    WriteI32(-1); // entryPoint
                    WriteU32(1); // token
                    WriteI32(0); // caStart
                    WriteU32(0); // caCount
                    map[name] = (off, bytes.Count - off);
                    break;
                case "assemblies":
                    // 1 assembly (64 bytes in v29)
                    WriteI32(0); // imageIndex
                    WriteU32(0x20000001u); // token
                    WriteI32(0); // refStart
                    WriteI32(0); // refCount
                    WriteI32(strPool["TestAsm"]);
                    WriteI32(strPool[""]);
                    WriteI32(0); // pkIndex
                    WriteU32(0); // hashAlg
                    WriteI32(0); // hashLen
                    WriteU32(0); // flags
                    WriteI32(1); WriteI32(0); WriteI32(0); WriteI32(0);
                    WriteI32(0); WriteI32(0); // pkToken (8 bytes)
                    map[name] = (off, bytes.Count - off);
                    break;
                default:
                    map[name] = (off, 0);
                    break;
            }
        }

        var result = bytes.ToArray();
        BinaryPrimitives.WriteUInt32LittleEndian(result.AsSpan(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(4, 4), 29);
        var pos = 8;
        foreach (var (name, _) in sections)
        {
            var (off, sz) = map[name];
            BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(pos, 4), off);
            BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(pos + 4, 4), sz);
            pos += 8;
        }
        return result;
    }

    private static (ulong MetaRegVa, ulong CodeRegVa, ulong MethodRva, ulong ExportRva) PopulateV29Registration(
        byte[] buf, ulong imageBase, int textRva, int dataRva, int dataWriteBaseOff, string imageName = "TestAsm.dll")
    {
        var cursor = dataWriteBaseOff;
        int Alloc(int len)
        {
            cursor = (cursor + 15) & ~15;
            var off = cursor;
            cursor += len;
            return off;
        }
        void WriteU64(int off, ulong v) => BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(off, 8), v);
        void WriteU32(int off, uint v) => BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(off, 4), v);
        void WriteI32(int off, int v) => BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(off, 4), v);
        ulong Va(int off) => imageBase + (ulong)(dataRva + (off - dataWriteBaseOff));

        var methodRva = (ulong)textRva + 0x40;

        // Il2CppType[2] (Class #0, I4)
        var t0 = Alloc(16);
        WriteU64(t0, 0UL);
        WriteU32(t0 + 8, (uint)Il2CppTypeEnum.Class << 16);
        var t1 = Alloc(16);
        WriteU64(t1, 0UL);
        WriteU32(t1 + 8, (uint)Il2CppTypeEnum.I4 << 16);
        var typesArr = Alloc(16);
        WriteU64(typesArr, Va(t0));
        WriteU64(typesArr + 8, Va(t1));

        // fieldOffsets[1] -> { 0x10 }
        var foEntry = Alloc(8);
        WriteI32(foEntry, 0x10);
        var foArr = Alloc(8);
        WriteU64(foArr, Va(foEntry));

        // typeDefinitionsSizes[1] -> { instance_size = 0x18, native_size = -1 }
        var tsEntry = Alloc(16);
        WriteI32(tsEntry, 0x18);
        WriteI32(tsEntry + 4, -1);
        var tsArr = Alloc(8);
        WriteU64(tsArr, Va(tsEntry));

        // MetadataRegistration (14 words in v29: types@6, fieldOffsets@10, typeSizes@12)
        var metaOff = Alloc(14 * 8);
        WriteU64(metaOff + 6 * 8, 2UL);
        WriteU64(metaOff + 7 * 8, Va(typesArr));
        WriteU64(metaOff + 10 * 8, 1UL);
        WriteU64(metaOff + 11 * 8, Va(foArr));
        WriteU64(metaOff + 12 * 8, 1UL);
        WriteU64(metaOff + 13 * 8, Va(tsArr));

        // CodeGenModule name + methodPointers[1]
        var modNameBytes = Encoding.ASCII.GetBytes(imageName + "\0");
        var modNameOff = Alloc(modNameBytes.Length);
        modNameBytes.CopyTo(buf, modNameOff);
        var mPtrsOff = Alloc(8);
        WriteU64(mPtrsOff, imageBase + methodRva);
        var modOff = Alloc(0x80);
        WriteU64(modOff, Va(modNameOff));
        WriteU32(modOff + 8, 1u);
        WriteU64(modOff + 16, Va(mPtrsOff));
        var modsArr = Alloc(8);
        WriteU64(modsArr, Va(modOff));

        // CodeRegistration (v29: codeGenModulesCount@13)
        var codeOff = Alloc(16 * 8);
        WriteU64(codeOff + 13 * 8, 1UL);
        WriteU64(codeOff + 14 * 8, Va(modsArr));

        return (Va(metaOff), Va(codeOff), methodRva, (ulong)textRva + 0x80);
    }

    private static (byte[] Bytes, ulong MetaVa, ulong CodeVa, ulong ExportRva) BuildSyntheticMemoryMappedPe(ulong imageBase)
    {
        const int textRva = 0x1000, textVSize = 0x1000, textRawOff = 0x200;
        const int rdataRva = 0x2000, rdataVSize = 0x1000, rdataRawOff = 0x400;
        const int dataRva = 0x3000, dataVSize = 0x2000, dataRawOff = 0x600;
        const int sizeOfImage = 0x5000;

        var buf = new byte[sizeOfImage];
        // DOS + PE signature
        buf[0] = (byte)'M'; buf[1] = (byte)'Z';
        const int lfanew = 0x80;
        BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(0x3C, 4), lfanew);
        buf[lfanew] = (byte)'P'; buf[lfanew + 1] = (byte)'E';
        var fh = lfanew + 4;
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh, 2), 0x8664); // AMD64
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh + 2, 2), 3); // 3 sections
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh + 16, 2), 240); // SizeOfOptionalHeader
        var oh = fh + 20;
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(oh, 2), 0x20B); // PE32+
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 4, 4), textVSize);
        BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(oh + 24, 8), imageBase);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 56, 4), sizeOfImage);
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(oh + 68, 2), 2); // GUI subsystem
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 108, 4), 16); // NumberOfRvaAndSizes

        // Export directory at rdataRva (in memory-mapped layout, sits at file offset rdataRva)
        const int expDirRva = rdataRva;
        const int expNameRva = rdataRva + 0x40;
        const int expFuncsRva = rdataRva + 0x60;
        const int expNamesRva = rdataRva + 0x70;
        const int expOrdsRva = rdataRva + 0x80;
        const int expFnNameRva = rdataRva + 0x90;
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 112, 4), expDirRva);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 116, 4), 0x100);

        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 12, 4), expNameRva);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 16, 4), 1); // OrdinalBase
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 20, 4), 1); // NumberOfFunctions
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 24, 4), 1); // NumberOfNames
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 28, 4), expFuncsRva);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 32, 4), expNamesRva);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDirRva + 36, 4), expOrdsRva);
        Encoding.ASCII.GetBytes("GameAssembly.dll\0").CopyTo(buf, expNameRva);
        const uint exportedRva = textRva + 0x80;
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expFuncsRva, 4), exportedRva);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expNamesRva, 4), expFnNameRva);
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(expOrdsRva, 2), 0);
        Encoding.ASCII.GetBytes("il2cpp_init\0").CopyTo(buf, expFnNameRva);

        // Sections (PointerToRawData differs from VirtualAddress!)
        void WriteSec(int idx, string name, uint vsize, uint rva, uint rawSize, uint rawOff, uint chars)
        {
            var s = oh + 240 + idx * 40;
            Encoding.ASCII.GetBytes(name).CopyTo(buf, s);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 8, 4), vsize);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 12, 4), rva);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 16, 4), rawSize);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 20, 4), rawOff);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 36, 4), chars);
        }
        WriteSec(0, ".text", textVSize, textRva, 0x200, textRawOff, 0x60000020u);
        WriteSec(1, ".rdata", rdataVSize, rdataRva, 0x200, rdataRawOff, 0x40000040u);
        WriteSec(2, ".data", dataVSize, dataRva, 0x200, dataRawOff, 0xC0000040u);

        buf[textRva + 0x40] = 0xC3;
        buf[textRva + 0x80] = 0xC3;

        var (metaVa, codeVa, _, expRva) = PopulateV29Registration(buf, imageBase, textRva, dataRva, dataRva);
        return (buf, metaVa, codeVa, expRva);
    }

    private static (byte[] Bytes, ulong MetaVa, ulong CodeVa, ulong ExportRva) BuildSyntheticMemoryMappedElf(ulong runtimeBase)
    {
        const int textVaddr = 0x1000, textRawOff = 0x400, textSize = 0x1000;
        const int dataVaddr = 0x2000, dataRawOff = 0x800, dataSize = 0x2000;
        const int totalSize = 0x4000;
        var buf = new byte[totalSize];

        // ELF64 LE header
        buf[0] = 0x7F; buf[1] = (byte)'E'; buf[2] = (byte)'L'; buf[3] = (byte)'F';
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(18, 2), 0x3E); // EM_X86_64
        BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(0x20, 8), 0x40); // e_phoff
        BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(0x28, 8), 0x999999); // wiped/out-of-bounds shoff
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x36, 2), 56); // e_phentsize
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x38, 2), 3); // e_phnum

        void WritePh(int idx, uint type, uint flags, ulong off, ulong vaddr, ulong filesz, ulong memsz)
        {
            var p = 0x40 + idx * 56;
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p, 4), type);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4, 4), flags);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 8, 8), off);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 16, 8), vaddr);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 24, 8), vaddr);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 32, 8), filesz);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 40, 8), memsz);
        }

        const int dynVaddr = dataVaddr + 0x100;
        const int symVaddr = dataVaddr + 0x200;
        const int strVaddr = dataVaddr + 0x300;
        WritePh(0, 1, 5, textRawOff, textVaddr, 0x200, textSize); // PT_LOAD RX
        WritePh(1, 1, 6, dataRawOff, dataVaddr, 0x200, dataSize); // PT_LOAD RW
        WritePh(2, 2, 6, dataRawOff + 0x100, dynVaddr, 0x60, 0x60); // PT_DYNAMIC

        // Dynamic table at virtual offset dynVaddr (relative to MinLoadVaddr = textVaddr)
        int VirtOff(int vaddr) => vaddr - textVaddr;
        var dynOff = VirtOff(dynVaddr);
        void WriteDyn(int idx, long tag, ulong val)
        {
            BinaryPrimitives.WriteInt64LittleEndian(buf.AsSpan(dynOff + idx * 16, 8), tag);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(dynOff + idx * 16 + 8, 8), val);
        }
        WriteDyn(0, 5, (ulong)strVaddr); // DT_STRTAB
        WriteDyn(1, 6, (ulong)symVaddr); // DT_SYMTAB
        WriteDyn(2, 0, 0); // DT_NULL

        var strOff = VirtOff(strVaddr);
        Encoding.ASCII.GetBytes("\0il2cpp_init\0").CopyTo(buf, strOff);
        var symOff = VirtOff(symVaddr);
        // Entry #1 (24 bytes): STT_FUNC = 2, st_value = textVaddr + 0x80
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(symOff + 24, 4), 1);
        buf[symOff + 24 + 4] = 0x12; // STB_GLOBAL | STT_FUNC
        BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(symOff + 24 + 8, 8), textVaddr + 0x80);

        buf[VirtOff(textVaddr + 0x400)] = 0xC3;
        buf[VirtOff(textVaddr + 0x480)] = 0xC3;
        // Entry #1 st_value points to textVaddr + 0x480 (well past ELF/program headers at 0x00..0xE8).
        BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(symOff + 24 + 8, 8), textVaddr + 0x480);

        // Place registration at virtual offset dataVaddr + 0x400 (note ElfBinaryImage RVA = vaddr - MinLoadVaddr).
        var regWriteOff = VirtOff(dataVaddr + 0x400);
        var regRva = dataVaddr + 0x400 - textVaddr;
        var (metaVa, codeVa, _, _) = PopulateV29Registration(buf, runtimeBase, 0x3C0, regRva, regWriteOff);
        return (buf, metaVa, codeVa, 0x480UL);
    }

    [Fact]
    public void MemoryMappedPe_AutoDetectsAndMatchesRegistrationAndExports()
    {
        const ulong imageBase = 0x180000000UL;
        var (peBytes, expectedMetaVa, expectedCodeVa, expectedExportRva) = BuildSyntheticMemoryMappedPe(imageBase);
        var mdBytes = BuildMinimalV29Metadata();
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());

        using var pe = PeBinaryImage.Load("dump.dll", peBytes, sink);
        Assert.True(pe.IsMemoryMapped);
        Assert.Equal(imageBase, pe.ImageBase);
        Assert.Equal(CpuArchitecture.X64, pe.Architecture);
        Assert.Contains(pe.GetSymbols(), s => s.Name == "il2cpp_init" && s.Rva == expectedExportRva);

        var reader = new VirtualReader(pe);
        Assert.Equal(0xC3, reader.Slice(imageBase + 0x1040, 1)[0]);

        var metaPath = Path.Combine(Path.GetTempPath(), $"il2cpp_mm_pe_{Guid.NewGuid():N}.dat");
        File.WriteAllBytes(metaPath, mdBytes);
        try
        {
            using var md = GlobalMetadata.Load(metaPath, sink);
            var reg = Il2CppRegistration.Load(pe, md, sink);
            Assert.True(reg.IsComplete);
            Assert.Equal(expectedMetaVa, reg.MetadataRegistrationVa);
            Assert.Equal(expectedCodeVa, reg.CodeRegistrationVa);
            Assert.Equal(0x10, reg.GetFieldOffset(0, 0));
            Assert.Equal(0x18, reg.GetInstanceSize(0));
            Assert.Equal(imageBase + 0x1040, reg.CodeGenModules[0].MethodPointers[0]);
        }
        finally
        {
            if (File.Exists(metaPath)) File.Delete(metaPath);
        }
    }

    [Fact]
    public void MemoryMappedElf_PreservesRuntimeRelocatedPointersAndExports()
    {
        const ulong runtimeBase = 0x7000_0000_0000UL;
        var (elfBytes, expectedMetaVa, expectedCodeVa, expectedExportRva) = BuildSyntheticMemoryMappedElf(runtimeBase);
        var mdBytes = BuildMinimalV29Metadata();
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());

        using var elf = ElfBinaryImage.Load("libil2cpp_dump.so", elfBytes, sink,
            options: new BinaryLoadOptions(IsMemoryDump: true, ImageBaseOverride: runtimeBase));
        Assert.True(elf.IsMemoryMapped);
        Assert.Equal(0, elf.AppliedRelocations);
        Assert.Equal(runtimeBase, elf.ImageBase);
        Assert.Contains(elf.GetSymbols(), s => s.Name == "il2cpp_init" && s.Rva == expectedExportRva);

        var reader = new VirtualReader(elf);
        Assert.Equal(0xC3, reader.Slice(runtimeBase + 0x400, 1)[0]);

        var metaPath = Path.Combine(Path.GetTempPath(), $"il2cpp_mm_elf_{Guid.NewGuid():N}.dat");
        File.WriteAllBytes(metaPath, mdBytes);
        try
        {
            using var md = GlobalMetadata.Load(metaPath, sink);
            var reg = Il2CppRegistration.Load(elf, md, sink);
            Assert.True(reg.IsComplete);
            Assert.Equal(expectedMetaVa, reg.MetadataRegistrationVa);
            Assert.Equal(expectedCodeVa, reg.CodeRegistrationVa);
            Assert.Equal(0x10, reg.GetFieldOffset(0, 0));
        }
        finally
        {
            if (File.Exists(metaPath)) File.Delete(metaPath);
        }
    }

    [Theory]
    [InlineData(CpuArchitecture.X64)]
    [InlineData(CpuArchitecture.Arm64)]
    public void RawDumpBinaryImage_SupportsAutoScanAndManualRegistrationOverrides(CpuArchitecture arch)
    {
        const ulong imageBase = 0x4000_0000UL;
        var buf = new byte[0x4000];
        buf[0x40] = 0xC3;
        var (metaVa, codeVa, methodRva, _) = PopulateV29Registration(buf, imageBase, 0, 0x1000, 0x1000);
        var mdBytes = BuildMinimalV29Metadata();
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());

        using var raw = RawDumpBinaryImage.Load("wiped.bin", buf, sink,
            new BinaryLoadOptions(IsMemoryDump: true, ImageBaseOverride: imageBase, ArchitectureOverride: arch));
        Assert.Equal(BinaryFormat.RawDump, raw.Format);
        Assert.Equal(arch, raw.Architecture);
        Assert.True(raw.Is64Bit);

        var metaPath = Path.Combine(Path.GetTempPath(), $"il2cpp_raw_{Guid.NewGuid():N}.dat");
        File.WriteAllBytes(metaPath, mdBytes);
        try
        {
            using var md = GlobalMetadata.Load(metaPath, sink);
            var autoReg = Il2CppRegistration.Load(raw, md, sink);
            Assert.True(autoReg.IsComplete);
            Assert.Equal(metaVa, autoReg.MetadataRegistrationVa);
            Assert.Equal(codeVa, autoReg.CodeRegistrationVa);
            Assert.Equal(imageBase + methodRva, autoReg.CodeGenModules[0].MethodPointers[0]);

            var manualReg = Il2CppRegistration.Load(raw, md, sink,
                new RegistrationOptions(CodeRegistrationVa: codeVa, MetadataRegistrationVa: metaVa));
            Assert.True(manualReg.IsComplete);
            Assert.Equal(metaVa, manualReg.MetadataRegistrationVa);
            Assert.Equal(codeVa, manualReg.CodeRegistrationVa);
        }
        finally
        {
            if (File.Exists(metaPath)) File.Delete(metaPath);
        }
    }

    [Fact]
    public void InvalidManualOverrides_LogAddressUnmappedWithoutCrashing()
    {
        const ulong imageBase = 0x180000000UL;
        var (peBytes, _, _, _) = BuildSyntheticMemoryMappedPe(imageBase);
        var mdBytes = BuildMinimalV29Metadata();
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        var metaPath = Path.Combine(Path.GetTempPath(), $"il2cpp_badov_{Guid.NewGuid():N}.dat");
        File.WriteAllBytes(metaPath, mdBytes);
        try
        {
            using var pe = PeBinaryImage.Load("dump.dll", peBytes, sink);
            using var md = GlobalMetadata.Load(metaPath, sink);
            var reg = Il2CppRegistration.Load(pe, md, sink,
                new RegistrationOptions(CodeRegistrationVa: 0xDEAD_BEEF_0000UL, MetadataRegistrationVa: 0xBAD0_0000_0000UL));
            Assert.False(reg.IsComplete);
            Assert.Equal(0UL, reg.CodeRegistrationVa);
            Assert.Equal(0UL, reg.MetadataRegistrationVa);
            Assert.Equal(2, sink.Snapshot().Count(d => d.Code == DiagnosticCodes.AddressUnmapped));
        }
        finally
        {
            if (File.Exists(metaPath)) File.Delete(metaPath);
        }
    }

    [Fact]
    public void HeaderlessRawDumpViaWorkspace_RequiresImageBaseAndArch()
    {
        var dir = Path.Combine(Path.GetTempPath(), $"il2cpp_ws_raw_{Guid.NewGuid():N}");
        Directory.CreateDirectory(dir);
        try
        {
            var metaPath = Path.Combine(dir, "global-metadata.dat");
            var binPath = Path.Combine(dir, "wiped.bin");
            File.WriteAllBytes(metaPath, BuildMinimalV29Metadata());
            File.WriteAllBytes(binPath, new byte[0x2000]);

            var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            Assert.Throws<MetadataLoadException>(() => Il2CppWorkspace.Load(binPath, sink, new WorkspaceOptions
            {
                ExplicitMetadataPath = metaPath,
                IsMemoryDump = true,
            }));

            Assert.True(Il2CppWorkspace.TryParseHexAddress("0x18000_0000", out var addr));
            Assert.Equal(0x180000000UL, addr);
            Assert.False(Il2CppWorkspace.TryParseHexAddress("not-hex", out _));
            Assert.True(Il2CppWorkspace.TryParseArchitecture("aarch64", out var arm64));
            Assert.Equal(CpuArchitecture.Arm64, arm64);
            Assert.False(Il2CppWorkspace.TryParseArchitecture("mips", out _));
        }
        finally
        {
            if (Directory.Exists(dir)) Directory.Delete(dir, recursive: true);
        }
    }
}
