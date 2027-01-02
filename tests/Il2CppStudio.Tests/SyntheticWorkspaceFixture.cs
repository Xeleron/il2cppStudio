using System.Buffers.Binary;
using System.IO.Compression;
using System.Text;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic IL2CPP build generator: minimal metadata (v16-v31 layouts) plus a
/// native image (PE / ELF / Mach-O) carrying a complete, discoverable
/// registration, built in-test from the format definitions. Generic shapes
/// only: two images (Assembly-CSharp with Game.Player, mscorlib with a dummy),
/// exact counts and addresses are known by construction, so tests converted
/// from fixture-gated real builds assert exact values instead of presence.
/// Layout shared by every binary kind: code at RVA 0x1000 (Run at +0x40,
/// CallRun at +0x80), read-only tables at 0x2000, writable registration data
/// at 0x3000. File offset equals RVA in every generated image.
/// </summary>
public static class SyntheticWorkspaceFixture
{
    public const int TextRva = 0x1000;
    public const int RunRva = TextRva + 0x40;
    public const int CallRunRva = TextRva + 0x80;
    public const int DataRva = 0x3000;
    public const string Literal = "synthetic_literal";

    public enum BinaryKind { PeX64, PeX86, PeArm64, ElfX64, ElfArm64, ElfArm32, MachOArm64 }

    public static bool Is64Bit(BinaryKind kind) => kind is not (BinaryKind.PeX86 or BinaryKind.ElfArm32);

    public static ulong ImageBase(BinaryKind kind) => kind switch
    {
        BinaryKind.PeX86 => 0x10000000UL,
        BinaryKind.MachOArm64 => 0x100000000UL,
        BinaryKind.ElfX64 or BinaryKind.ElfArm64 or BinaryKind.ElfArm32 => 0UL,
        _ => 0x180000000UL,
    };

    public static CpuArchitecture Architecture(BinaryKind kind) => kind switch
    {
        BinaryKind.PeX64 or BinaryKind.ElfX64 => CpuArchitecture.X64,
        BinaryKind.PeX86 => CpuArchitecture.X86,
        BinaryKind.ElfArm32 => CpuArchitecture.Arm,
        _ => CpuArchitecture.Arm64,
    };

    public static string BinaryFileName(BinaryKind kind) => kind switch
    {
        BinaryKind.PeX64 or BinaryKind.PeX86 or BinaryKind.PeArm64 => "GameAssembly.dll",
        BinaryKind.MachOArm64 => "GameAssembly.dylib",
        _ => "GameAssembly.so",
    };

    // ------------------------------------------------------------ metadata

    /// <summary>
    /// Metadata bytes for <paramref name="v"/>: Game.Player (Run(int), CallRun,
    /// hp/lane fields, Score property, OnHit event) plus
    /// <paramref name="extraTypes"/> Game.WidgetNN types with one method each in
    /// Assembly-CSharp, and one dummy type in mscorlib.
    /// </summary>
    public static byte[] MetadataBytes(MetadataVersion v, int extraTypes = 0) =>
        MetadataBytes(v, extraTypes, null);

    internal static byte[] MetadataBytes(MetadataVersion v, int extraTypes,
        Action<Dictionary<string, byte[]>, Func<string, int>>? customize)
    {
        var strStream = new MemoryStream();
        int AddStr(string s)
        {
            var off = (int)strStream.Position;
            strStream.Write(Encoding.UTF8.GetBytes(s));
            strStream.WriteByte(0);
            return off;
        }
        var sEmpty = AddStr("");
        var sGameImg = AddStr("Assembly-CSharp.dll");
        var sGameAsm = AddStr("Assembly-CSharp");
        var sCoreImg = AddStr("mscorlib.dll");
        var sCoreAsm = AddStr("mscorlib");
        var sNs = AddStr("Game");
        var sPlayer = AddStr("Player");
        var sRun = AddStr("Run");
        var sCallRun = AddStr("CallRun");
        var sParamX = AddStr("x");
        var sHp = AddStr("hp");
        var sLane = AddStr("lane");
        var sScore = AddStr("Score");
        var sOnHit = AddStr("OnHit");
        var sDummy = AddStr("Dummy");
        var sTick = AddStr("Tick");
        var widgetNames = Enumerable.Range(0, extraTypes).Select(i => AddStr($"Widget{i:D2}")).ToArray();
        var litData = Encoding.UTF8.GetBytes(Literal);

        var methodCount = 2 + extraTypes;
        var typeCount = 2 + extraTypes;
        var sections = new Dictionary<string, byte[]>(StringComparer.Ordinal);

        var stringLitTable = new byte[8];
        BinaryPrimitives.WriteUInt32LittleEndian(stringLitTable.AsSpan(0, 4), (uint)litData.Length);
        sections["stringLiteral"] = stringLitTable;
        sections["stringLiteralData"] = litData;

        sections["events"] = Record(Il2CppEventDefinition.SizeOf(v), w =>
        {
            w.Write(sOnHit); w.Write(2); w.Write(-1); w.Write(-1); w.Write(-1);
            if (v.HasCustomAttributeIndex) w.Write(0);
            if (v.HasTokens) w.Write(0x14000001u);
        });
        sections["properties"] = Record(Il2CppPropertyDefinition.SizeOf(v), w =>
        {
            w.Write(sScore); w.Write(-1); w.Write(-1); w.Write(0u);
            if (v.HasCustomAttributeIndex) w.Write(0);
            if (v.HasTokens) w.Write(0x17000001u);
        });

        byte[] MethodRecord(int ordinal, int nameIdx, int declaring, int paramStart, ushort paramCount) =>
            Record(Il2CppMethodDefinition.SizeOf(v), w =>
            {
                w.Write(nameIdx); w.Write(declaring); w.Write(ordinal == 0 ? 3 : 0); // Run returns string, others void
                if (v.HasReturnParameterToken) w.Write(0u);
                w.Write(paramStart);
                if (v.HasCustomAttributeIndex) w.Write(0);
                w.Write(-1); // genericContainerIndex
                if (v.HasCodegenIndices)
                {
                    w.Write(ordinal); // methodIndex
                    w.Write(0);       // invokerIndex
                    w.Write(-1);      // delegateWrapperIndex
                    w.Write(-1);      // rgctxStartIndex
                    w.Write(0);       // rgctxCount
                }
                w.Write(0x06000001u + (uint)ordinal); // token
                w.Write((ushort)0x0086); // public static
                w.Write((ushort)0);      // impl flags
                w.Write(ushort.MaxValue); // slot
                w.Write(paramCount);
            });
        var methods = new List<byte[]>
        {
            MethodRecord(0, sRun, 0, paramStart: 0, paramCount: 1),
            MethodRecord(1, sCallRun, 0, paramStart: 1, paramCount: 0),
        };
        for (var i = 0; i < extraTypes; i++)
            methods.Add(MethodRecord(2 + i, sTick, 1 + i, paramStart: 1, paramCount: 0));
        sections["methods"] = [.. methods.SelectMany(m => m)];

        sections["parameters"] = Record(Il2CppParameterDefinition.SizeOf(v), w =>
        {
            w.Write(sParamX);
            w.Write(0x08000001u);
            if (v.HasCustomAttributeIndex) w.Write(0);
            w.Write(1); // type index: int
        });
        byte[] FieldRecord(int name, uint token) => Record(Il2CppFieldDefinition.SizeOf(v), w =>
        {
            w.Write(name);
            w.Write(1); // type index: int
            if (v.HasCustomAttributeIndex) w.Write(0);
            if (v.HasTokens) w.Write(token);
        });
        sections["fields"] = [.. FieldRecord(sHp, 0x04000001u), .. FieldRecord(sLane, 0x04000002u)];

        var tdSize = Il2CppTypeDefinition.SizeOf(v);
        var tdBytes = new byte[tdSize * typeCount];
        WriteTypeDef(tdBytes.AsSpan(0, tdSize), v, sPlayer, sNs,
            methodStart: 0, methodCount: 2, fieldStart: 0, fieldCount: 2, propCount: 1, eventCount: 1, token: 0x02000001u);
        for (var i = 0; i < extraTypes; i++)
            WriteTypeDef(tdBytes.AsSpan((1 + i) * tdSize, tdSize), v, widgetNames[i], sNs,
                methodStart: 2 + i, methodCount: 1, fieldStart: 0, fieldCount: 0, propCount: 0, eventCount: 0,
                token: 0x02000002u + (uint)i);
        WriteTypeDef(tdBytes.AsSpan((typeCount - 1) * tdSize, tdSize), v, sDummy, sNs,
            methodStart: methodCount, methodCount: 0, fieldStart: 0, fieldCount: 0, propCount: 0, eventCount: 0,
            token: 0x02000002u + (uint)extraTypes);
        sections["typeDefinitions"] = tdBytes;

        var imgSize = Il2CppImageDefinition.SizeOf(v);
        var imgBytes = new byte[imgSize * 2];
        WriteImage(imgBytes.AsSpan(0, imgSize), v, sGameImg, asmIdx: 0, typeStart: 0, typeCount: (uint)(1 + extraTypes));
        WriteImage(imgBytes.AsSpan(imgSize, imgSize), v, sCoreImg, asmIdx: 1, typeStart: 1 + extraTypes, typeCount: 1);
        sections["images"] = imgBytes;

        var asmSize = Il2CppAssemblyDefinition.SizeOf(v);
        var asmBytes = new byte[asmSize * 2];
        WriteAssembly(asmBytes.AsSpan(0, asmSize), v, imageIdx: 0, refStart: 0,
            refCount: v.HasReferencedAssemblies ? 1 : 0, nameIdx: sGameAsm, cultureIdx: sEmpty);
        WriteAssembly(asmBytes.AsSpan(asmSize, asmSize), v, imageIdx: 1, refStart: 0, refCount: 0,
            nameIdx: sCoreAsm, cultureIdx: sEmpty);
        sections["assemblies"] = asmBytes;

        if (v.HasReferencedAssemblies)
        {
            var refBytes = new byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(refBytes, 1);
            sections["referencedAssemblies"] = refBytes;
        }
        if (v.HasMetadataUsageTables)
        {
            var list = new byte[8];
            BinaryPrimitives.WriteUInt32LittleEndian(list.AsSpan(4, 4), 1u);
            sections["metadataUsageLists"] = list;
            var pair = new byte[8];
            BinaryPrimitives.WriteUInt32LittleEndian(pair.AsSpan(4, 4), (5u << 29) | 0u); // StringLiteral #0
            sections["metadataUsagePairs"] = pair;
        }
        if (v.HasCustomAttributeTables)
        {
            var range = new byte[Il2CppCustomAttributeTypeRange.SizeOf(v)];
            BinaryPrimitives.WriteInt32LittleEndian(range.AsSpan(4, 4), 1);
            sections["attributesInfo"] = range;
            sections["attributeTypes"] = new byte[4];
        }

        customize?.Invoke(sections, AddStr);
        sections["string"] = strStream.ToArray();
        var sectionDefs = MetadataHeader.SectionNames(v);
        var headerSize = MetadataHeader.SizeFor(v);
        using var file = new MemoryStream();
        file.Write(new byte[headerSize]);
        Span<byte> hdr = new byte[headerSize];
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.Slice(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(hdr.Slice(4, 4), v.Major);
        for (var idx = 0; idx < sectionDefs.Count; idx++)
        {
            var payload = sections.GetValueOrDefault(sectionDefs[idx].Name, []);
            var offset = (int)file.Position;
            if (payload.Length > 0) file.Write(payload);
            BinaryPrimitives.WriteInt32LittleEndian(hdr.Slice(8 + idx * 8, 4), offset);
            BinaryPrimitives.WriteInt32LittleEndian(hdr.Slice(8 + idx * 8 + 4, 4), payload.Length);
        }
        var result = file.ToArray();
        hdr.CopyTo(result.AsSpan(0, headerSize));
        return result;
    }

    private static byte[] Record(int expectedSize, Action<BinaryWriter> write)
    {
        using var ms = new MemoryStream();
        using var bw = new BinaryWriter(ms, Encoding.UTF8, leaveOpen: true);
        write(bw);
        bw.Flush();
        var bytes = ms.ToArray();
        Assert.Equal(expectedSize, bytes.Length);
        return bytes;
    }

    private static void W32(Span<byte> d, ref int pos, int val) { BinaryPrimitives.WriteInt32LittleEndian(d.Slice(pos, 4), val); pos += 4; }
    private static void WU32(Span<byte> d, ref int pos, uint val) { BinaryPrimitives.WriteUInt32LittleEndian(d.Slice(pos, 4), val); pos += 4; }
    private static void WU16(Span<byte> d, ref int pos, ushort val) { BinaryPrimitives.WriteUInt16LittleEndian(d.Slice(pos, 2), val); pos += 2; }

    private static void WriteTypeDef(Span<byte> dst, MetadataVersion v, int nameIdx, int nsIdx,
        int methodStart, ushort methodCount, int fieldStart, ushort fieldCount, ushort propCount, ushort eventCount, uint token)
    {
        var pos = 0;
        W32(dst, ref pos, nameIdx);
        W32(dst, ref pos, nsIdx);
        if (v.HasCustomAttributeIndex) W32(dst, ref pos, 0);
        W32(dst, ref pos, 2); // byvalTypeIndex: Game.Player class type
        if (v.HasByrefTypeIndex) W32(dst, ref pos, -1);
        W32(dst, ref pos, -1); W32(dst, ref pos, -1); W32(dst, ref pos, -1); // declaring, parent, element
        if (v.HasCodegenIndices) { W32(dst, ref pos, -1); W32(dst, ref pos, 0); }
        W32(dst, ref pos, -1); // genericContainerIndex
        if (v.HasTypeDelegateAndMarshalingIndices) { W32(dst, ref pos, -1); W32(dst, ref pos, -1); }
        if (v.HasTypeCcwAndGuidIndices) { W32(dst, ref pos, -1); W32(dst, ref pos, -1); }
        WU32(dst, ref pos, 0x00100001u); // public class
        W32(dst, ref pos, fieldStart);
        W32(dst, ref pos, methodStart);
        W32(dst, ref pos, 0); // eventStart
        W32(dst, ref pos, 0); // propertyStart
        W32(dst, ref pos, 0); // nestedTypesStart
        W32(dst, ref pos, 0); // interfacesStart
        W32(dst, ref pos, 0); // vtableStart
        W32(dst, ref pos, 0); // interfaceOffsetsStart
        WU16(dst, ref pos, methodCount);
        WU16(dst, ref pos, propCount);
        WU16(dst, ref pos, fieldCount);
        WU16(dst, ref pos, eventCount);
        WU16(dst, ref pos, 0); WU16(dst, ref pos, 0); WU16(dst, ref pos, 0); WU16(dst, ref pos, 0);
        WU32(dst, ref pos, 0); // bitfield
        if (v.HasTokens) WU32(dst, ref pos, token);
        Assert.Equal(dst.Length, pos);
    }

    private static void WriteImage(Span<byte> dst, MetadataVersion v, int nameIdx, int asmIdx, int typeStart, uint typeCount)
    {
        var pos = 0;
        W32(dst, ref pos, nameIdx); W32(dst, ref pos, asmIdx); W32(dst, ref pos, typeStart); WU32(dst, ref pos, typeCount);
        if (v.HasExportedTypeDefinitions) { W32(dst, ref pos, 0); WU32(dst, ref pos, 0); }
        W32(dst, ref pos, -1); // entryPointIndex
        if (v.HasTokens) WU32(dst, ref pos, 1u);
        if (v.HasImageAttributeRanges) { W32(dst, ref pos, 0); WU32(dst, ref pos, 0); }
        Assert.Equal(dst.Length, pos);
    }

    private static void WriteAssembly(Span<byte> dst, MetadataVersion v, int imageIdx, int refStart, int refCount,
        int nameIdx, int cultureIdx)
    {
        var pos = 0;
        W32(dst, ref pos, imageIdx);
        W32(dst, ref pos, 0); // customAttributeIndex / token
        if (v.HasReferencedAssemblies) { W32(dst, ref pos, refStart); W32(dst, ref pos, refCount); }
        W32(dst, ref pos, nameIdx); W32(dst, ref pos, cultureIdx);
        if (v.HasHashValueIndex) W32(dst, ref pos, 0);
        W32(dst, ref pos, 0); // publicKeyIndex
        for (var i = 0; i < 7; i++) W32(dst, ref pos, 0); // version + flags
        BinaryPrimitives.WriteUInt64LittleEndian(dst[pos..], 0UL); // publicKeyToken
        pos += 8;
        Assert.Equal(dst.Length, pos);
    }

    // ------------------------------------------------------------ native image

    /// <summary>Native image bytes with a complete registration for the metadata shape above.</summary>
    public static byte[] BinaryBytes(BinaryKind kind, MetadataVersion v, int extraTypes = 0, bool encryptedMachO = false)
    {
        var buf = new byte[0x8000];
        WriteCode(buf, kind);
        WriteRegistration(buf, kind, v, extraTypes);
        switch (kind)
        {
            case BinaryKind.PeX64: WritePeHeader(buf, machine: 0x8664, is64: true, ImageBase(kind)); break;
            case BinaryKind.PeX86: WritePeHeader(buf, machine: 0x014C, is64: false, ImageBase(kind)); break;
            case BinaryKind.PeArm64: WritePeHeader(buf, machine: 0xAA64, is64: true, ImageBase(kind)); break;
            case BinaryKind.ElfX64: WriteElfHeader(buf, machine: 0x3E, is64: true); break;
            case BinaryKind.ElfArm64: WriteElfHeader(buf, machine: 0xB7, is64: true); break;
            case BinaryKind.ElfArm32: WriteElfHeader(buf, machine: 0x28, is64: false); break;
            case BinaryKind.MachOArm64: WriteMachOHeader(buf, encryptedMachO); break;
        }
        return buf;
    }

    private static void WriteCode(byte[] buf, BinaryKind kind)
    {
        void W32(int off, uint val) => BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(off, 4), val);
        switch (Architecture(kind))
        {
            case CpuArchitecture.X64:
            case CpuArchitecture.X86:
                // Run: push rbp/ebp; mov rbp, rsp/esp; pop; ret
                if (Architecture(kind) == CpuArchitecture.X64)
                {
                    // push rbp; mov rbp, rsp; mov eax, [rcx+0x10]; mov [rcx+0x18], eax;
                    // mov rax, [rip+usage]; pop rbp; ret
                    // this is rcx on Windows x64, rdi under the SysV ABI (ELF).
                    var thisReg = kind == BinaryKind.ElfX64 ? (byte)0x47 : (byte)0x41;
                    byte[] run = [0x55, 0x48, 0x89, 0xE5, 0x8B, thisReg, 0x10, 0x89, thisReg, 0x18,
                        0x48, 0x8B, 0x05, 0, 0, 0, 0, 0x5D, 0xC3];
                    run.CopyTo(buf, RunRva);
                    BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(RunRva + 13, 4),
                        DataRva + 0xF00 - (RunRva + 17));
                }
                else
                {
                    // push ebp; mov ebp, esp; mov eax, [ecx+0x10]; mov [ecx+0x18], eax; pop ebp; ret
                    byte[] run = [0x55, 0x89, 0xE5, 0x8B, 0x41, 0x10, 0x89, 0x41, 0x18, 0x5D, 0xC3];
                    run.CopyTo(buf, RunRva);
                }
                if (Architecture(kind) == CpuArchitecture.X64)
                {
                    // CallRun: arg 7 + null MethodInfo, then call Run; ret.
                    // Windows: edx/r8d. SysV: esi/edx.
                    byte[] call = kind == BinaryKind.ElfX64
                        ? [0xBE, 7, 0, 0, 0, 0x31, 0xD2, 0x90, 0xE8, 0, 0, 0, 0, 0xC3]
                        : [0xBA, 7, 0, 0, 0, 0x45, 0x31, 0xC0, 0xE8, 0, 0, 0, 0, 0xC3];
                    call.CopyTo(buf, CallRunRva);
                    BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(CallRunRva + 9, 4),
                        RunRva - (CallRunRva + 13));
                }
                else
                {
                    // CallRun: push 7; call Run; add esp, 4; ret  (this already in ecx)
                    byte[] call = [0x6A, 7, 0xE8, 0, 0, 0, 0, 0x83, 0xC4, 4, 0xC3];
                    call.CopyTo(buf, CallRunRva);
                    BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(CallRunRva + 3, 4),
                        RunRva - (CallRunRva + 7));
                    // Run returns the string-literal global: mov eax, [usage]; pop ebp; ret
                    buf[RunRva + 9] = 0xA1;
                    BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(RunRva + 10, 4),
                        (uint)(ImageBase(kind) + DataRva + 0xF00));
                    buf[RunRva + 14] = 0x5D; buf[RunRva + 15] = 0xC3;
                }
                buf[TextRva + 0x100] = 0xC3; // il2cpp_object_new export stub
                buf[TextRva + 0x110] = 0xC3; // il2cpp_init export stub
                break;
            case CpuArchitecture.Arm64:
                W32(RunRva, 0xA9BF7BFD);     // stp x29, x30, [sp, #-16]!
                W32(RunRva + 4, 0x910003FD); // mov x29, sp
                W32(RunRva + 8, 0xF9400801);  // ldr x1, [x0, #0x10]
                W32(RunRva + 12, 0xF9000C01); // str x1, [x0, #0x18]
                W32(RunRva + 16, 0xD0000000); // adrp x0, usage page
                W32(RunRva + 20, 0xF9478000); // ldr x0, [x0, #0xF00] (string literal global)
                W32(RunRva + 24, 0xA8C17BFD); // ldp x29, x30, [sp], #16
                W32(RunRva + 28, 0xD65F03C0); // ret
                W32(CallRunRva, 0x528000E1);     // mov w1, #7
                W32(CallRunRva + 4, 0xAA1F03E2); // mov x2, xzr (MethodInfo)
                W32(CallRunRva + 8, 0x94000000u | (uint)((RunRva - (CallRunRva + 8)) / 4 & 0x3FFFFFF)); // bl Run
                W32(CallRunRva + 12, 0xD65F03C0); // ret
                W32(TextRva + 0x100, 0xD65F03C0);
                W32(TextRva + 0x110, 0xD65F03C0);
                break;
            case CpuArchitecture.Arm:
                W32(RunRva, 0xE92D4800);     // push {fp, lr}
                W32(RunRva + 4, 0xE5901010); // ldr r1, [r0, #0x10]
                W32(RunRva + 8, 0xE5801018); // str r1, [r0, #0x18]
                W32(RunRva + 12, 0xE3030F00); // movw r0, #0x3F00 (string literal global)
                W32(RunRva + 16, 0xE3400000); // movt r0, #0
                W32(RunRva + 20, 0xE5900000); // ldr r0, [r0]
                W32(RunRva + 24, 0xE8BD8800); // pop {fp, pc}
                W32(CallRunRva, 0xE3A01007); // mov r1, #7
                var blOffset = (RunRva - (CallRunRva + 4 + 8)) / 4;
                W32(CallRunRva + 4, 0xEB000000u | (uint)(blOffset & 0xFFFFFF)); // bl Run
                W32(CallRunRva + 8, 0xE12FFF1E); // bx lr
                W32(TextRva + 0x100, 0xE12FFF1E);
                W32(TextRva + 0x110, 0xE12FFF1E);
                break;
        }
    }

    private static void WriteRegistration(byte[] buf, BinaryKind kind, MetadataVersion v, int extraTypes)
    {
        var ptr = Is64Bit(kind) ? 8 : 4;
        var imageBase = ImageBase(kind);
        var typeDefCount = 2 + extraTypes;
        var methodCount = 2 + extraTypes;
        var cursor = DataRva + 0x100;
        int Alloc(int size)
        {
            cursor = (cursor + 15) & ~15;
            var off = cursor;
            cursor += size;
            Assert.True(cursor < DataRva + 0x3000, "synthetic registration overflow");
            return off;
        }
        ulong Va(int rva) => imageBase + (ulong)rva;
        void WritePtr(int off, ulong val)
        {
            if (ptr == 8) BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(off, 8), val);
            else BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(off, 4), checked((uint)val));
        }
        void WriteI32(int off, int val) => BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(off, 4), val);
        void WriteU32(int off, uint val) => BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(off, 4), val);

        // Il2CppType[5]: void, int, Game.Player class, string, object.
        (ulong Data, Il2CppTypeEnum Kind)[] typeSpecs =
        [
            (0, Il2CppTypeEnum.Void), (0, Il2CppTypeEnum.I4), (0, Il2CppTypeEnum.Class),
            (0, Il2CppTypeEnum.String), (0, Il2CppTypeEnum.Object),
        ];
        var typesArr = Alloc(ptr * typeSpecs.Length);
        for (var i = 0; i < typeSpecs.Length; i++)
        {
            var t = Alloc(ptr + 8);
            WritePtr(t, typeSpecs[i].Data);
            WriteU32(t + ptr, (uint)typeSpecs[i].Kind << 16);
            WritePtr(typesArr + i * ptr, Va(t));
        }

        // Field offsets / type sizes. Flat tables up to v20, pointer tables after.
        var flat = v.Major <= 20;
        int fieldOffsetsOff, typeSizesOff;
        ulong fieldOffsetsCount;
        if (flat)
        {
            fieldOffsetsCount = 2; // Fields.Length
            fieldOffsetsOff = Alloc(8);
            WriteI32(fieldOffsetsOff, 0x10);
            WriteI32(fieldOffsetsOff + 4, 0x18);
            typeSizesOff = Alloc(16 * typeDefCount);
            for (var i = 0; i < typeDefCount; i++)
            {
                WriteI32(typeSizesOff + i * 16, 0x20);
                WriteI32(typeSizesOff + i * 16 + 4, -1);
            }
        }
        else
        {
            fieldOffsetsCount = (ulong)typeDefCount;
            var foEntry = Alloc(8);
            WriteI32(foEntry, 0x10);
            WriteI32(foEntry + 4, 0x18);
            fieldOffsetsOff = Alloc(ptr * typeDefCount);
            WritePtr(fieldOffsetsOff, Va(foEntry));
            var tsEntry = Alloc(16);
            WriteI32(tsEntry, 0x20);
            WriteI32(tsEntry + 4, -1);
            typeSizesOff = Alloc(ptr * typeDefCount);
            for (var i = 0; i < typeDefCount; i++)
                WritePtr(typeSizesOff + i * ptr, Va(tsEntry));
        }

        // Runtime-metadata usage globals (encoded tokens, resolved at runtime)
        // at a fixed RVA so generated code can load them RIP-relative.
        var usageGlobals = DataRva + 0xF00;
        WritePtr(usageGlobals, (5UL << 29) | 1UL);            // StringLiteral #0
        WritePtr(usageGlobals + ptr, (1UL << 29) | 1UL);      // TypeInfo #0
        WritePtr(usageGlobals + 2 * ptr, (3UL << 29) | 1UL);  // MethodDef #0

        // MetadataRegistration (16 words in every layout used here).
        var fieldOffIdx = v.Major <= 16 ? 12 : 10;
        var metaReg = Alloc(16 * ptr);
        WritePtr(metaReg + 6 * ptr, (ulong)typeSpecs.Length);
        WritePtr(metaReg + 7 * ptr, Va(typesArr));
        if (v.Major <= 16)
        {
            WritePtr(metaReg + 10 * ptr, 0); // methodReferencesCount
            WritePtr(metaReg + 11 * ptr, Va(usageGlobals));
        }
        WritePtr(metaReg + fieldOffIdx * ptr, fieldOffsetsCount);
        WritePtr(metaReg + (fieldOffIdx + 1) * ptr, Va(fieldOffsetsOff));
        WritePtr(metaReg + (fieldOffIdx + 2) * ptr, (ulong)typeDefCount);
        WritePtr(metaReg + (fieldOffIdx + 3) * ptr, Va(typeSizesOff));
        if (v.HasMetadataUsageTables)
        {
            WritePtr(metaReg + 14 * ptr, 1);
            WritePtr(metaReg + 15 * ptr, Va(usageGlobals));
        }

        // Method pointers: Run, CallRun, then Run for every extra method.
        var methodPtrs = Alloc(ptr * methodCount);
        WritePtr(methodPtrs, Va(RunRva));
        WritePtr(methodPtrs + ptr, Va(CallRunRva));
        for (var i = 2; i < methodCount; i++)
            WritePtr(methodPtrs + i * ptr, Va(RunRva));
        var invokerPtrs = Alloc(ptr);
        WritePtr(invokerPtrs, Va(RunRva));
        var attrGenPtrs = Alloc(ptr);
        WritePtr(attrGenPtrs, Va(RunRva));

        if (v.HasCodegenIndices)
        {
            var (gmpIdx, invIdx, attrIdx, totalWords) = v.Major switch
            {
                <= 20 => (8, 10, 12, 14),
                21 => (10, 12, 14, 18),
                22 => (10, 12, 14, 20),
                _ => (4, 6, 8, 14),
            };
            var codeReg = Alloc(totalWords * ptr);
            WritePtr(codeReg, (ulong)methodCount);
            WritePtr(codeReg + ptr, Va(methodPtrs));
            WritePtr(codeReg + gmpIdx * ptr, 0);
            WritePtr(codeReg + invIdx * ptr, 1);
            WritePtr(codeReg + (invIdx + 1) * ptr, Va(invokerPtrs));
            WritePtr(codeReg + attrIdx * ptr, v.HasCustomAttributeTables ? 1UL : 0UL);
            WritePtr(codeReg + (attrIdx + 1) * ptr, Va(attrGenPtrs));
        }
        else
        {
            // CodeGenModules[2] with image names; module 0 owns every method.
            var modulesArr = Alloc(ptr * 2);
            string[] moduleNames = ["Assembly-CSharp.dll", "mscorlib.dll"];
            for (var i = 0; i < 2; i++)
            {
                var nameBytes = Encoding.ASCII.GetBytes(moduleNames[i] + "\0");
                var nameOff = Alloc(nameBytes.Length);
                nameBytes.CopyTo(buf, nameOff);
                var mod = Alloc(0x80);
                WritePtr(mod, Va(nameOff));
                WriteU32(mod + ptr, i == 0 ? (uint)methodCount : 0u);
                WritePtr(mod + 2 * ptr, Va(methodPtrs));
                WritePtr(modulesArr + i * ptr, Va(mod));
            }
            var moduleSlot = v.Major >= 31 ? 15 : v.IsV24 ? 14 : 13;
            var codeReg = Alloc((moduleSlot + 2) * ptr);
            WritePtr(codeReg + moduleSlot * ptr, 2);
            WritePtr(codeReg + (moduleSlot + 1) * ptr, Va(modulesArr));
        }
    }

    private static void WritePeHeader(byte[] buf, ushort machine, bool is64, ulong imageBase)
    {
        buf[0] = (byte)'M'; buf[1] = (byte)'Z';
        const int lfanew = 0x80;
        BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(0x3C, 4), lfanew);
        buf[lfanew] = (byte)'P'; buf[lfanew + 1] = (byte)'E';
        var fh = lfanew + 4;
        var optSize = is64 ? 240 : 224;
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh), machine);
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh + 2), 3); // sections
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh + 16), (ushort)optSize);
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(fh + 18), 0x2022);
        var oh = fh + 20;
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(oh), (ushort)(is64 ? 0x20B : 0x10B));
        if (is64) BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(oh + 24), imageBase);
        else BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 28), (uint)imageBase);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + (is64 ? 32 : 32)), 0x1000); // section alignment
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 36), 0x200); // file alignment
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 56), 0x7000); // size of image
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + 60), 0x1000); // size of headers
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(oh + (is64 ? 108 : 92)), 16); // directories

        // Export directory in .rdata: il2cpp_object_new, il2cpp_init.
        const int expDir = 0x2000, expName = 0x2040, expFuncs = 0x2060, expNames = 0x2070, expOrds = 0x2080;
        const int fn0 = 0x2090, fn1 = 0x20B0;
        var dirBase = oh + (is64 ? 112 : 96);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(dirBase), expDir);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(dirBase + 4), 0x100);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 12), expName);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 16), 1); // ordinal base
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 20), 2); // functions
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 24), 2); // names
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 28), expFuncs);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 32), expNames);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expDir + 36), expOrds);
        Encoding.ASCII.GetBytes("GameAssembly.dll\0").CopyTo(buf, expName);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expFuncs), TextRva + 0x100);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expFuncs + 4), TextRva + 0x110);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expNames), fn0);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(expNames + 4), fn1);
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(expOrds), 0);
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(expOrds + 2), 1);
        Encoding.ASCII.GetBytes("il2cpp_object_new\0").CopyTo(buf, fn0);
        Encoding.ASCII.GetBytes("il2cpp_init\0").CopyTo(buf, fn1);

        void Section(int idx, string name, uint rva, uint size, uint chars)
        {
            var s = oh + optSize + idx * 40;
            Encoding.ASCII.GetBytes(name).CopyTo(buf, s);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 8), size);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 12), rva);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 16), size);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 20), rva); // raw == virtual
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 36), chars);
        }
        Section(0, ".text", TextRva, 0x1000, 0x60000020);
        Section(1, ".rdata", 0x2000, 0x1000, 0x40000040);
        Section(2, ".data", DataRva, 0x4000, 0xC0000040);
    }

    private static void WriteElfHeader(byte[] buf, ushort machine, bool is64)
    {
        var ptr = is64 ? 8 : 4;
        buf[0] = 0x7F; buf[1] = (byte)'E'; buf[2] = (byte)'L'; buf[3] = (byte)'F';
        buf[4] = (byte)(is64 ? 2 : 1);
        buf[5] = 1; // little-endian
        buf[6] = 1; // version
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(16), 3); // ET_DYN
        BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(18), machine);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(20), 1);
        var phoff = is64 ? 0x40 : 0x34;
        var phEnt = is64 ? 56 : 32;
        const int phNum = 4;
        var shoff = 0x7100;
        var shEnt = is64 ? 64 : 40;
        // Sections: null, .text, .plt, .dynsym, .dynstr, .rela.plt/.rel.plt, .dynamic, .rodata, .data, .shstrtab
        const int shNum = 10;
        if (is64)
        {
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(0x20), (ulong)phoff);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(0x28), (ulong)shoff);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x34), 64);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x36), (ushort)phEnt);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x38), phNum);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x3A), (ushort)shEnt);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x3C), shNum);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x3E), shNum - 1);
        }
        else
        {
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x1C), (uint)phoff);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x20), (uint)shoff);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x28), 52);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x2A), (ushort)phEnt);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x2C), phNum);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x2E), (ushort)shEnt);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x30), shNum);
            BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(0x32), shNum - 1);
        }

        void Ph(int idx, uint type, uint flags, ulong off, ulong vaddr, ulong size)
        {
            var p = phoff + idx * phEnt;
            if (is64)
            {
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p), type);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4), flags);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 8), off);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 16), vaddr);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 24), vaddr);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 32), size);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 40), size);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 48), 0x1000);
            }
            else
            {
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p), type);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4), (uint)off);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 8), (uint)vaddr);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 12), (uint)vaddr);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 16), (uint)size);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 20), (uint)size);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 24), flags);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 28), 0x1000);
            }
        }
        Ph(0, 1, 5, 0, 0, 0x2000);          // PT_LOAD RX (headers + .text + .plt)
        Ph(1, 1, 4, 0x2000, 0x2000, 0x1000); // PT_LOAD R
        Ph(2, 1, 6, DataRva, DataRva, 0x4000); // PT_LOAD RW
        Ph(3, 2, 4, 0x2300, 0x2300, 0x100);  // PT_DYNAMIC

        // .dynstr / .dynsym: defined exports + undefined PLT imports.
        string[] symNames = ["", "il2cpp_object_new", "il2cpp_init", "sinf", "cosf", "fmodf"];
        var dynstr = new MemoryStream();
        dynstr.WriteByte(0);
        var nameOffs = new int[symNames.Length];
        for (var i = 1; i < symNames.Length; i++)
        {
            nameOffs[i] = (int)dynstr.Position;
            dynstr.Write(Encoding.ASCII.GetBytes(symNames[i]));
            dynstr.WriteByte(0);
        }
        var dynstrBytes = dynstr.ToArray();
        dynstrBytes.CopyTo(buf, 0x2100);
        var symEnt = is64 ? 24 : 16;
        for (var i = 1; i < symNames.Length; i++)
        {
            var p = 0x2000 + i * symEnt;
            var value = i == 1 ? (ulong)(TextRva + 0x100) : i == 2 ? (ulong)(TextRva + 0x110) : 0UL;
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p), (uint)nameOffs[i]);
            if (is64)
            {
                buf[p + 4] = 0x12; // GLOBAL FUNC
                BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(p + 6), (ushort)(value != 0 ? 1 : 0));
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 8), value);
            }
            else
            {
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4), (uint)value);
                buf[p + 12] = 0x12;
                BinaryPrimitives.WriteUInt16LittleEndian(buf.AsSpan(p + 14), (ushort)(value != 0 ? 1 : 0));
            }
        }

        // PLT relocations + stubs for the three imports (GOT slots in .data).
        var relEnt = is64 ? 24 : 8;
        var jumpType = machine switch { 0xB7 => 1026u, 0x28 => 22u, _ => 7u };
        for (var i = 0; i < 3; i++)
        {
            var got = (ulong)(DataRva + 0x3F00 + i * ptr);
            var p = 0x2200 + i * relEnt;
            if (is64)
            {
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p), got);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 8), ((ulong)(3 + i) << 32) | jumpType);
            }
            else
            {
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p), (uint)got);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4), ((uint)(3 + i) << 8) | jumpType);
            }
            var stub = 0x1800 + 0x10 + i * 0x10;
            if (machine == 0x3E)
            {
                buf[stub] = 0xFF; buf[stub + 1] = 0x25; // jmp *got(%rip)
                BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(stub + 2, 4), (int)got - (stub + 6));
            }
        }

        // .dynamic
        (long Tag, ulong Val)[] dyn =
        [
            (5, 0x2100), (6, 0x2000), (10, (ulong)dynstrBytes.Length), (11, (ulong)symEnt),
            (23, 0x2200), (2, (ulong)(3 * relEnt)), (20, is64 ? 7UL : 17UL), (0, 0),
        ];
        for (var i = 0; i < dyn.Length; i++)
        {
            var p = 0x2300 + i * 2 * ptr;
            if (is64)
            {
                BinaryPrimitives.WriteInt64LittleEndian(buf.AsSpan(p), dyn[i].Tag);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 8), dyn[i].Val);
            }
            else
            {
                BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(p), (int)dyn[i].Tag);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4), (uint)dyn[i].Val);
            }
        }

        // Section headers + .shstrtab at 0x7000.
        var shstr = new MemoryStream();
        shstr.WriteByte(0);
        int ShName(string s)
        {
            var off = (int)shstr.Position;
            shstr.Write(Encoding.ASCII.GetBytes(s));
            shstr.WriteByte(0);
            return off;
        }
        (string Name, uint Type, ulong Flags, ulong Addr, ulong Off, ulong Size)[] secs =
        [
            ("", 0, 0, 0, 0, 0),
            (".text", 1, 0x6, TextRva, TextRva, 0x800),
            (".plt", 1, 0x6, 0x1800, 0x1800, 0x100),
            (".dynsym", 11, 0x2, 0x2000, 0x2000, (ulong)(symNames.Length * symEnt)),
            (".dynstr", 3, 0x2, 0x2100, 0x2100, (ulong)dynstrBytes.Length),
            (is64 ? ".rela.plt" : ".rel.plt", is64 ? 4u : 9u, 0x2, 0x2200, 0x2200, (ulong)(3 * relEnt)),
            (".dynamic", 6, 0x2, 0x2300, 0x2300, (ulong)(dyn.Length * 2 * ptr)),
            (".rodata", 1, 0x2, 0x2400, 0x2400, 0xC00),
            (".data", 1, 0x3, DataRva, DataRva, 0x4000),
            (".shstrtab", 3, 0, 0, 0x7000, 0),
        ];
        var nameIdx = secs.Select(s => s.Name.Length == 0 ? 0 : ShName(s.Name)).ToArray();
        var shstrBytes = shstr.ToArray();
        shstrBytes.CopyTo(buf, 0x7000);
        for (var i = 0; i < secs.Length; i++)
        {
            var p = shoff + i * shEnt;
            var size = i == secs.Length - 1 ? (ulong)shstrBytes.Length : secs[i].Size;
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p), (uint)nameIdx[i]);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 4), secs[i].Type);
            if (is64)
            {
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 8), secs[i].Flags);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 16), secs[i].Addr);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 24), secs[i].Off);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(p + 32), size);
            }
            else
            {
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 8), (uint)secs[i].Flags);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 12), (uint)secs[i].Addr);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 16), (uint)secs[i].Off);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(p + 20), (uint)size);
            }
        }
    }

    private static void WriteMachOHeader(byte[] buf, bool encrypted)
    {
        var imageBase = ImageBase(BinaryKind.MachOArm64);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x00), 0xFEEDFACF); // MH_MAGIC_64
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x04), 0x0100000C); // CPU_TYPE_ARM64
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x08), 0);          // cpu subtype
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x0C), 6);          // MH_DYLIB
        var ncmds = encrypted ? 4 : 3;
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x10), (uint)ncmds);

        var pos = 0x20;
        void Segment(string name, ulong vmaddr, ulong vmsize, ulong fileoff, ulong filesize,
            uint maxprot, uint initprot, (string Name, ulong Addr, ulong Size, uint Offset, uint Flags)[] sections)
        {
            var cmdSize = 72 + sections.Length * 80;
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos), 0x19); // LC_SEGMENT_64
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 4), (uint)cmdSize);
            Encoding.ASCII.GetBytes(name).CopyTo(buf, pos + 8);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(pos + 24), vmaddr);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(pos + 32), vmsize);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(pos + 40), fileoff);
            BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(pos + 48), filesize);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 56), maxprot);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 60), initprot);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 64), (uint)sections.Length);
            for (var i = 0; i < sections.Length; i++)
            {
                var s = pos + 72 + i * 80;
                Encoding.ASCII.GetBytes(sections[i].Name).CopyTo(buf, s);
                Encoding.ASCII.GetBytes(name).CopyTo(buf, s + 16);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(s + 32), sections[i].Addr);
                BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(s + 40), sections[i].Size);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 48), sections[i].Offset);
                BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(s + 64), sections[i].Flags);
            }
            pos += cmdSize;
        }
        Segment("__TEXT", imageBase, 0x2000, 0, 0x2000, 5, 5,
            [("__text", imageBase + TextRva, 0x800, TextRva, 0x80000400)]);
        Segment("__DATA_CONST", imageBase + 0x2000, 0x1000, 0x2000, 0x1000, 3, 3,
            [("__const", imageBase + 0x2000, 0x1000, 0x2000, 0)]);
        Segment("__DATA", imageBase + DataRva, 0x4000, DataRva, 0x4000, 3, 3,
            [("__data", imageBase + DataRva, 0x4000, DataRva, 0)]);
        if (encrypted)
        {
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos), 0x2C); // LC_ENCRYPTION_INFO_64
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 4), 24);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 8), 0x1000);  // cryptoff
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 12), 0x1000); // cryptsize
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(pos + 16), 1);      // cryptid
            pos += 24;
        }
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x14), (uint)(pos - 0x20)); // sizeofcmds
    }

    // ------------------------------------------------------------ on-disk builds

    /// <summary>A synthetic build in a temp directory; dispose deletes it.</summary>
    public sealed class SyntheticBuild : IDisposable
    {
        public required string Root { get; init; }
        public required string BinaryPath { get; init; }
        public required string MetadataPath { get; init; }
        public void Dispose()
        {
            try { Directory.Delete(Root, recursive: true); } catch { /* temp cleanup */ }
        }
    }

    private static string TempRoot(string tag) =>
        Path.Combine(Path.GetTempPath(), $"il2cppstudio-synth-{tag}-{Guid.NewGuid():N}");

    /// <summary>Folder layout: binary at root, metadata under Game_Data, optional UnityFS version file.</summary>
    public static SyntheticBuild WriteFolder(BinaryKind kind, MetadataVersion v,
        string? unityVersion = null, int extraTypes = 0)
    {
        var root = TempRoot("folder");
        var metaDir = Path.Combine(root, "Game_Data", "il2cpp_data", "Metadata");
        Directory.CreateDirectory(metaDir);
        var binaryPath = Path.Combine(root, BinaryFileName(kind));
        var metadataPath = Path.Combine(metaDir, "global-metadata.dat");
        File.WriteAllBytes(binaryPath, BinaryBytes(kind, v, extraTypes));
        File.WriteAllBytes(metadataPath, MetadataBytes(v, extraTypes));
        if (unityVersion is not null)
            File.WriteAllBytes(Path.Combine(root, "Game_Data", "data.unity3d"), UnityFsBundle(unityVersion));
        return new SyntheticBuild { Root = root, BinaryPath = binaryPath, MetadataPath = metadataPath };
    }

    public static byte[] UnityFsBundle(string unityVersion)
    {
        using var ms = new MemoryStream();
        ms.Write("UnityFS\0"u8);
        ms.Write([0, 0, 0, 8]);
        ms.Write("5.x.x\0"u8);
        ms.Write(Encoding.ASCII.GetBytes(unityVersion));
        ms.WriteByte(0);
        ms.Write(new byte[32]);
        return ms.ToArray();
    }

    private static SyntheticBuild WriteZip(string tag, string extension,
        (string Entry, byte[] Bytes)[] entries, string binaryEntry, string metadataEntry)
    {
        var root = TempRoot(tag);
        Directory.CreateDirectory(root);
        var packagePath = Path.Combine(root, $"synthetic{extension}");
        using (var zip = ZipFile.Open(packagePath, ZipArchiveMode.Create))
        {
            foreach (var (entry, bytes) in entries)
            {
                var e = zip.CreateEntry(entry, CompressionLevel.NoCompression);
                using var s = e.Open();
                s.Write(bytes);
            }
        }
        return new SyntheticBuild
        {
            Root = root,
            BinaryPath = Path.Combine(packagePath, binaryEntry),
            MetadataPath = Path.Combine(packagePath, metadataEntry),
        };
    }

    /// <summary>APK (stored entries, zero-copy) with an ELF native library.</summary>
    public static SyntheticBuild WriteApk(BinaryKind kind, MetadataVersion v, int extraTypes = 0)
    {
        var abi = kind == BinaryKind.ElfArm32 ? "armeabi-v7a" : "arm64-v8a";
        var binaryEntry = $"lib/{abi}/libil2cpp.so";
        const string metadataEntry = "assets/bin/Data/Managed/Metadata/global-metadata.dat";
        var root = TempRoot("apk");
        Directory.CreateDirectory(root);
        var apkPath = Path.Combine(root, "synthetic.apk");
        using (var zip = ZipFile.Open(apkPath, ZipArchiveMode.Create))
        {
            var me = zip.CreateEntry(metadataEntry, CompressionLevel.NoCompression);
            using (var s = me.Open()) s.Write(MetadataBytes(v, extraTypes));
            var be = zip.CreateEntry(binaryEntry, CompressionLevel.NoCompression);
            using (var s = be.Open()) s.Write(BinaryBytes(kind, v, extraTypes));
        }
        return new SyntheticBuild { Root = root, BinaryPath = apkPath, MetadataPath = apkPath };
    }

    /// <summary>UWP .appx package with a PE binary and metadata.</summary>
    public static SyntheticBuild WriteAppx(MetadataVersion v)
    {
        const string binaryEntry = "GameAssembly.dll";
        const string metadataEntry = "Data/il2cpp_data/Metadata/global-metadata.dat";
        var build = WriteZip("appx", ".appx",
        [
            (binaryEntry, BinaryBytes(BinaryKind.PeX64, v)),
            (metadataEntry, MetadataBytes(v)),
            ("AppxManifest.xml", Encoding.UTF8.GetBytes("<Package/>")),
        ], binaryEntry, metadataEntry);
        return new SyntheticBuild
        {
            Root = build.Root,
            BinaryPath = Path.Combine(build.Root, "synthetic.appx"),
            MetadataPath = Path.Combine(build.Root, "synthetic.appx"),
        };
    }

    /// <summary>IPA with a Mach-O UnityFramework (optionally FairPlay-encrypted) and metadata.</summary>
    public static SyntheticBuild WriteIpa(MetadataVersion v, bool encrypted)
    {
        const string binaryEntry = "Payload/Synthetic.app/Frameworks/UnityFramework.framework/UnityFramework";
        const string metadataEntry = "Payload/Synthetic.app/Data/Managed/Metadata/global-metadata.dat";
        var build = WriteZip("ipa", ".ipa",
        [
            (binaryEntry, BinaryBytes(BinaryKind.MachOArm64, v, encryptedMachO: encrypted)),
            (metadataEntry, MetadataBytes(v)),
        ], binaryEntry, metadataEntry);
        return new SyntheticBuild
        {
            Root = build.Root,
            BinaryPath = Path.Combine(build.Root, "synthetic.ipa"),
            MetadataPath = Path.Combine(build.Root, "synthetic.ipa"),
        };
    }
}
