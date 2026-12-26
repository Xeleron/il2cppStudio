using System.Buffers.Binary;
using System.Text;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class RegistrationRecoveryTests
{
    private sealed class SyntheticBinaryImage : IBinaryImage
    {
        private readonly byte[] _bytes;
        private readonly List<BinarySection> _sections;

        public SyntheticBinaryImage(string path, ulong imageBase, byte[] bytes, List<BinarySection> sections)
        {
            Path = path;
            ImageBase = imageBase;
            _bytes = bytes;
            _sections = sections;
        }

        public string Path { get; }
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase { get; }
        public IReadOnlyList<BinarySection> Sections => _sections;
        public ReadOnlyMemory<byte> Data => _bytes;

        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(_sections, rva, out fileOffset);
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(_sections, fileOffset, out rva);
        public void Dispose() { }
    }

    [Fact]
    public void RecoverPermutedCodeAndMetadataRegistration_FromSyntheticShuffledBinary()
    {
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(
            VirtualFileBuffer.FromArray("global-metadata.dat",
                SyntheticWorkspaceFixture.MetadataBytes(new MetadataVersion(31))), sink);
        Assert.Equal(2, md.TypeDefinitions.Length);
        Assert.Equal(2, md.Images.Length);

        const ulong imageBase = 0x180000000UL;
        const int textOff = 0x1000;
        const int textSize = 0x2000;
        const int dataOff = 0x3000;
        const int dataSize = 0x40000;
        var raw = new byte[dataOff + dataSize];
        // Fill .text with non-zero ret opcodes so code pointers look clean.
        Array.Fill(raw, (byte)0xC3, textOff, textSize);

        var cursor = dataOff + 0x100;
        int Alloc(int byteLen)
        {
            cursor = (cursor + 15) & ~15;
            var off = cursor;
            cursor += byteLen;
            return off;
        }
        ulong Va(int fileOff) => imageBase + (ulong)fileOff;
        void WriteU64(int fileOff, ulong val) => BinaryPrimitives.WriteUInt64LittleEndian(raw.AsSpan(fileOff, 8), val);
        void WriteI32(int fileOff, int val) => BinaryPrimitives.WriteInt32LittleEndian(raw.AsSpan(fileOff, 4), val);
        void WriteU32(int fileOff, uint val) => BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(fileOff, 4), val);

        // 1. Il2CppType[3] + Il2CppType* typesPtr[3]
        var typeCount = 3;
        var typePtrsOff = Alloc(typeCount * 8);
        uint[] typeBits =
        [
            ((uint)Il2CppTypeEnum.Void << 16),
            ((uint)Il2CppTypeEnum.Object << 16),
            ((uint)Il2CppTypeEnum.I4 << 16),
        ];
        for (var i = 0; i < typeCount; i++)
        {
            var tOff = Alloc(16);
            WriteU64(tOff, (ulong)i);
            WriteU32(tOff + 8, typeBits[i]);
            WriteU64(typePtrsOff + i * 8, Va(tOff));
        }

        // 2. Il2CppGenericInst[1] pointing to Il2CppType*[1]
        var giArgvOff = Alloc(8);
        WriteU64(giArgvOff, BinaryPrimitives.ReadUInt64LittleEndian(raw.AsSpan(typePtrsOff + 16, 8)));
        var giStructOff = Alloc(16);
        WriteU64(giStructOff, 1UL);
        WriteU64(giStructOff + 8, Va(giArgvOff));
        var giPtrsOff = Alloc(8);
        WriteU64(giPtrsOff, Va(giStructOff));

        // 3. Il2CppMethodSpec[2] (methodDefIdx = 0, classInst = 0, methodInst = -1)
        var msCount = 2;
        var msOff = Alloc(msCount * 12);
        for (var i = 0; i < msCount; i++)
        {
            WriteI32(msOff + i * 12, 0);
            WriteI32(msOff + i * 12 + 4, 0);
            WriteI32(msOff + i * 12 + 8, -1);
        }

        // 4. Il2CppGenericMethodIndices[2] (gmIdx, methodIdx -> GenericMethodPointers[0..1], invokerIdx, adjustorIdx)
        var gmStride = md.Version.IsPreV27 ? 12 : 16;
        var gmCount = 2;
        var gmOff = Alloc(gmCount * gmStride);
        for (var i = 0; i < gmCount; i++)
        {
            WriteI32(gmOff + i * gmStride, i);
            WriteI32(gmOff + i * gmStride + 4, i);
            WriteI32(gmOff + i * gmStride + 8, 0);
            if (gmStride >= 16) WriteI32(gmOff + i * gmStride + 12, -1);
        }

        // 5. TypeDefinitionsSizes[TypeDefinitions.Length] & FieldOffsets[TypeDefinitions.Length]
        var tdCount = md.TypeDefinitions.Length;
        var tdsSampleOff = Alloc(16);
        WriteI32(tdsSampleOff, 16);
        WriteI32(tdsSampleOff + 4, -1);
        var tdsPtrsOff = Alloc(tdCount * 8);
        for (var i = 0; i < tdCount; i++)
            WriteU64(tdsPtrsOff + i * 8, Va(tdsSampleOff));

        var foSampleOff = Alloc(8);
        WriteI32(foSampleOff, 16);
        var foPtrsOff = Alloc(tdCount * 8);
        // Leave entry 0 null and entry 1+ populated so FieldOffsets stays distinct from TypeDefsSizes.
        for (var i = 1; i < tdCount; i++)
            WriteU64(foPtrsOff + i * 8, Va(foSampleOff));

        // 6. Permuted Il2CppMetadataRegistration (reversed/shuffled field order -> standard fixed offsets fail)
        var metaRegOff = Alloc(12 * 8);
        WriteU64(metaRegOff + 0 * 8, (ulong)tdCount);
        WriteU64(metaRegOff + 1 * 8, Va(tdsPtrsOff));
        WriteU64(metaRegOff + 2 * 8, (ulong)tdCount);
        WriteU64(metaRegOff + 3 * 8, Va(foPtrsOff));
        WriteU64(metaRegOff + 4 * 8, (ulong)msCount);
        WriteU64(metaRegOff + 5 * 8, Va(msOff));
        WriteU64(metaRegOff + 6 * 8, (ulong)typeCount);
        WriteU64(metaRegOff + 7 * 8, Va(typePtrsOff));
        WriteU64(metaRegOff + 8 * 8, (ulong)gmCount);
        WriteU64(metaRegOff + 9 * 8, Va(gmOff));
        WriteU64(metaRegOff + 10 * 8, 1UL);
        WriteU64(metaRegOff + 11 * 8, Va(giPtrsOff));

        // 7. CodeGenModules[Images.Length] + GenericMethodPointers[2] inside permuted Il2CppCodeRegistration
        var imgCount = md.Images.Length;
        var modPtrsArrayOff = Alloc(imgCount * 8);
        var methodPtrSampleOff = Alloc(8);
        WriteU64(methodPtrSampleOff, imageBase + (ulong)textOff + 0x10);
        for (var i = 0; i < imgCount; i++)
        {
            var imgNameBytes = Encoding.UTF8.GetBytes(md.GetString(md.Images[i].NameIndex) + "\0");
            var strOff = Alloc(imgNameBytes.Length);
            imgNameBytes.CopyTo(raw, strOff);

            var modOff = Alloc(24);
            WriteU64(modOff, Va(strOff));
            WriteU32(modOff + 8, 1);
            WriteU64(modOff + 16, Va(methodPtrSampleOff));
            WriteU64(modPtrsArrayOff + i * 8, Va(modOff));
        }

        var gmpOff = Alloc(2 * 8);
        WriteU64(gmpOff, imageBase + (ulong)textOff + 0x20);
        WriteU64(gmpOff + 8, imageBase + (ulong)textOff + 0x40);

        // Permuted CodeRegistration: put codeGenModules at word 0 instead of word 13/15!
        var codeRegOff = Alloc(16 * 8);
        WriteU64(codeRegOff + 0 * 8, (ulong)imgCount);
        WriteU64(codeRegOff + 1 * 8, Va(modPtrsArrayOff));
        WriteU64(codeRegOff + 4 * 8, 2UL);
        WriteU64(codeRegOff + 5 * 8, Va(gmpOff));

        var sections = new List<BinarySection>
        {
            new(".text", (ulong)textOff, (ulong)textSize, textOff, textSize, IsExecutable: true, IsWritable: false, IsReadable: true),
            new(".data", (ulong)dataOff, (ulong)dataSize, dataOff, dataSize, IsExecutable: false, IsWritable: true, IsReadable: true),
        };
        using var image = new SyntheticBinaryImage($"synthetic_{Guid.NewGuid():N}.dll", imageBase, raw, sections);
        var reg = Il2CppRegistration.Load(image, md, sink);

        Assert.True(reg.IsComplete);
        Assert.True(reg.UsedPermutedFallback);
        Assert.Equal(typeCount, reg.TypeCount);
        Assert.Single(reg.GenericInstVas);
        Assert.Equal(msCount, reg.MethodSpecs.Count);
        Assert.Equal(gmCount, reg.GenericMethodTable.Count);
        Assert.Equal(tdCount, reg.FieldOffsetTableVas.Count);
        Assert.Equal(tdCount, reg.TypeSizeTableVas.Count);
        Assert.Equal(imgCount, reg.CodeGenModules.Count);
        Assert.Equal(md.GetString(md.Images[0].NameIndex), reg.CodeGenModules[0].Name);
        Assert.Equal(2, reg.GenericMethodPointers.Count);
        Assert.Equal(imageBase + (ulong)textOff + 0x20, reg.GenericMethodPointers[0]);
        Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.RegistrationPermutedFallback);
        Assert.False(sink.HasErrors);
    }
}
