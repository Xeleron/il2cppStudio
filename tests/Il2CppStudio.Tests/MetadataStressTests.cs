using System.Buffers.Binary;
using System.Text;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class MetadataStressTests
{
    private sealed class DummyBinary(bool is64) : IBinaryImage
    {
        private readonly byte[] _data = new byte[0x2000];
        public string Path => "dummy.bin";
        public BinaryFormat Format => BinaryFormat.RawDump;
        public CpuArchitecture Architecture => is64 ? CpuArchitecture.X64 : CpuArchitecture.X86;
        public bool Is64Bit => is64;
        public ulong ImageBase => 0x10000;
        public IReadOnlyList<BinarySection> Sections { get; } = [new(".dump", 0, 0x2000, 0, 0x2000, true, true, true)];
        public ReadOnlyMemory<byte> Data => _data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(Sections, rva, out fileOffset);
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(Sections, fileOffset, out rva);
        public void Dispose() { }
    }

    private static byte[] BuildSyntheticMetadata(
        MetadataVersion version,
        uint? sanityOverride = null,
        bool emptyStringLiterals = false,
        int[]? nestedTypes = null,
        int typeCount = 2,
        bool unicodeNames = false,
        bool corruptHugeIndices = false,
        Action<Dictionary<string, (int Offset, int Size, int Count)>, byte[]>? patchHeader = null)
    {
        var hdrSize = MetadataHeader.SizeFor(version);
        var sections = MetadataHeader.SectionNames(version);
        var bytes = new List<byte>(new byte[hdrSize]);

        void Pad4() { while ((bytes.Count & 3) != 0) bytes.Add(0); }
        void WriteI32(int v) { Span<byte> b = stackalloc byte[4]; BinaryPrimitives.WriteInt32LittleEndian(b, v); bytes.AddRange(b.ToArray()); }
        void WriteU32(uint v) => WriteI32(unchecked((int)v));
        void WriteI16(short v) { Span<byte> b = stackalloc byte[2]; BinaryPrimitives.WriteInt16LittleEndian(b, v); bytes.AddRange(b.ToArray()); }
        void WriteU16(ushort v) { Span<byte> b = stackalloc byte[2]; BinaryPrimitives.WriteUInt16LittleEndian(b, v); bytes.AddRange(b.ToArray()); }
        void WriteIdx(int v, int width)
        {
            if (width == 1) bytes.Add(v < 0 ? (byte)0xFF : (byte)v);
            else if (width == 2) WriteU16(v < 0 ? ushort.MaxValue : (ushort)v);
            else WriteI32(v);
        }

        var map = new Dictionary<string, (int Offset, int Size, int Count)>(StringComparer.Ordinal);
        var strPool = new Dictionary<string, int>(StringComparer.Ordinal);
        int AddStr(string s)
        {
            if (strPool.TryGetValue(s, out var idx)) return idx;
            var start = map["string"].Size;
            var utf8 = Encoding.UTF8.GetBytes(s);
            bytes.AddRange(utf8);
            bytes.Add(0);
            map["string"] = (map["string"].Offset, start + utf8.Length + 1, start + utf8.Length + 1);
            strPool[s] = start;
            return start;
        }

        var nestedList = nestedTypes ?? [];
        var typeWidth = version.HasCompactIndices ? 1 : 4;
        var paramWidth = version.HasCompactParameterIndex ? SerializedIndexSizes.GetIndexSize(0) : 4;
        var tdWidth = version.HasCompactIndices ? 1 : 4;
        var gcWidth = version.HasCompactIndices ? 1 : 4;
        var ifWidth = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(0) : 4;
        var evWidth = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(0) : 4;
        var prWidth = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(0) : 4;
        var ntWidth = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(nestedList.Length) : 4;
        var mWidth = version.HasCompactMethodIndex ? 1 : 4;
        var fWidth = version.HasCompactV106Indices ? SerializedIndexSizes.GetIndexSize(0) : 4;
        var gpWidth = version.HasCompactV106Indices ? 1 : 4;

        var litData = Encoding.UTF8.GetBytes("hello");
        var name0 = unicodeNames ? "\u30C6\u30B9\u30C8\u578B" : "TypeA";
        var name1 = unicodeNames ? "\u30C6\u30B9\u30C8\u578B" : "TypeB"; // intentional duplicate when unicode

        foreach (var (name, _) in sections)
        {
            Pad4();
            var off = bytes.Count;
            switch (name)
            {
                case "stringLiteral":
                    if (emptyStringLiterals)
                    {
                        map[name] = (0, 0, 0);
                    }
                    else if (version.HasV39StringLiterals)
                    {
                        WriteI32(0);
                        WriteI32(litData.Length);
                        map[name] = (off, 8, 2);
                    }
                    else
                    {
                        WriteU32((uint)litData.Length);
                        WriteI32(0);
                        map[name] = (off, 8, 1);
                    }
                    break;
                case "stringLiteralData":
                    if (emptyStringLiterals)
                    {
                        map[name] = (off, 0, 0);
                    }
                    else
                    {
                        bytes.AddRange(litData);
                        map[name] = (off, litData.Length, litData.Length);
                    }
                    break;
                case "string":
                    map[name] = (off, 0, 0);
                    AddStr("");
                    AddStr("Test.dll");
                    AddStr("Test");
                    AddStr(name0);
                    AddStr(name1);
                    AddStr("Method0");
                    AddStr("T");
                    break;
                case "methodSigs":
                    // retType=0, paramCount=0
                    WriteIdx(0, typeWidth);
                    bytes.Add(0);
                    map[name] = (off, bytes.Count - off, bytes.Count - off);
                    break;
                case "methods":
                    if (version.HasV112CompactMetadata)
                    {
                        WriteI32(strPool["Method0"]);
                        WriteIdx(0, tdWidth);
                        WriteIdx(0, paramWidth);
                        WriteIdx(-1, gcWidth);
                        WriteU16(6); // flags
                        WriteU16(0); // rawIFlags
                        WriteU16(ushort.MaxValue); // slot
                        WriteI32(0); // methodSigOffset
                    }
                    else if (version.HasCompactIndices)
                    {
                        WriteI32(strPool["Method0"]);
                        WriteIdx(0, tdWidth);
                        WriteIdx(0, typeWidth);
                        WriteU32(0x08000000u);
                        WriteIdx(0, paramWidth);
                        WriteIdx(-1, gcWidth);
                        WriteU32(0x06000001u);
                        WriteU16(6);
                        WriteU16(0);
                        WriteU16(ushort.MaxValue);
                        WriteU16(0);
                    }
                    else
                    {
                        WriteI32(strPool["Method0"]);
                        WriteI32(0);
                        WriteI32(0);
                        if (version.HasReturnParameterToken) WriteU32(0x08000000u);
                        WriteI32(0);
                        if (version.HasCustomAttributeIndex) WriteI32(-1);
                        WriteI32(-1);
                        if (version.HasCodegenIndices)
                        {
                            WriteI32(0); WriteI32(0); WriteI32(-1); WriteI32(-1); WriteI32(0);
                        }
                        WriteU32(0x06000001u);
                        WriteU16(6);
                        WriteU16(0);
                        WriteU16(ushort.MaxValue);
                        WriteU16(0);
                    }
                    map[name] = (off, bytes.Count - off, 1);
                    break;
                case "genericParameters":
                    if (version.HasCompactIndices)
                    {
                        WriteIdx(0, gcWidth);
                        WriteI32(strPool["T"]);
                        WriteI16(0); WriteI16(0); WriteU16(0); WriteU16(0);
                    }
                    else
                    {
                        WriteI32(0); WriteI32(strPool["T"]);
                        WriteI16(0); WriteI16(0); WriteU16(0); WriteU16(0);
                    }
                    map[name] = (off, bytes.Count - off, 1);
                    break;
                case "genericContainers":
                    if (version.HasCompactV106Indices)
                    {
                        WriteI32(0);
                        WriteU16(corruptHugeIndices ? ushort.MaxValue : (ushort)1);
                        bytes.Add(0);
                        WriteIdx(corruptHugeIndices ? -1 : 0, gpWidth);
                    }
                    else
                    {
                        WriteI32(0);
                        WriteI32(corruptHugeIndices ? int.MaxValue : 1);
                        WriteI32(0);
                        WriteI32(corruptHugeIndices ? -5 : 0);
                    }
                    map[name] = (off, bytes.Count - off, 1);
                    break;
                case "interfaces":
                    WriteIdx(0, typeWidth);
                    map[name] = (off, bytes.Count - off, 1);
                    break;
                case "nestedTypes":
                    foreach (var nt in nestedList) WriteI32(nt);
                    map[name] = (off, bytes.Count - off, nestedList.Length);
                    break;
                case "typeDefinitions":
                    for (var ti = 0; ti < typeCount; ti++)
                    {
                        var tName = ti == 0 ? name0 : name1;
                        var nStart = ti == 0 ? 0 : (nestedList.Length > 1 ? 1 : 0);
                        var nCount = ti == 0 ? (nestedList.Length > 0 ? 1 : 0) : (nestedList.Length > 1 ? 1 : 0);
                        if (version.HasCompactIndices)
                        {
                            WriteI32(strPool[tName]);
                            WriteI32(strPool[""]);
                            WriteIdx(ti, typeWidth);
                            WriteIdx(-1, typeWidth);
                            WriteIdx(-1, typeWidth);
                            WriteIdx(ti == 0 ? 0 : -1, gcWidth);
                            WriteU32(0x00100001u);
                            WriteIdx(corruptHugeIndices ? -10 : 0, fWidth);
                            WriteIdx(ti == 0 ? 0 : -1, mWidth);
                            WriteIdx(0, evWidth);
                            WriteIdx(0, prWidth);
                            WriteIdx(nStart, ntWidth);
                            WriteIdx(0, ifWidth);
                            WriteI32(0);
                            WriteIdx(0, ifWidth);
                            WriteU16((ushort)(ti == 0 ? 1 : 0)); // methodCount
                            WriteU16(0); WriteU16((ushort)(corruptHugeIndices ? 500 : 0)); WriteU16(0);
                            WriteU16((ushort)nCount); WriteU16(0); WriteU16(0); WriteU16(0);
                            WriteU32(0);
                            if (!version.HasV112CompactMetadata) WriteU32(0x02000001u + (uint)ti);
                        }
                        else
                        {
                            WriteI32(strPool[tName]);
                            WriteI32(strPool[""]);
                            if (version.HasCustomAttributeIndex) WriteI32(-1);
                            WriteI32(ti);
                            if (version.HasByrefTypeIndex) WriteI32(-1);
                            WriteI32(-1); WriteI32(-1);
                            if (version.HasElementTypeIndex) WriteI32(-1);
                            if (version.HasCodegenIndices) { WriteI32(-1); WriteI32(0); }
                            WriteI32(ti == 0 ? 0 : -1);
                            if (version.HasTypeDelegateAndMarshalingIndices) { WriteI32(-1); WriteI32(-1); }
                            if (version.HasTypeCcwAndGuidIndices) { WriteI32(-1); WriteI32(-1); }
                            WriteU32(0x00100001u);
                            WriteI32(corruptHugeIndices ? -10 : 0);
                            WriteI32(ti == 0 ? 0 : -1);
                            WriteI32(0); WriteI32(0); WriteI32(nStart); WriteI32(0); WriteI32(0); WriteI32(0);
                            WriteU16((ushort)(ti == 0 ? 1 : 0));
                            WriteU16(0); WriteU16((ushort)(corruptHugeIndices ? 500 : 0)); WriteU16(0);
                            WriteU16((ushort)nCount); WriteU16(0); WriteU16(0); WriteU16(0);
                            WriteU32(0);
                            if (version.HasTokens) WriteU32(0x02000001u + (uint)ti);
                        }
                    }
                    map[name] = (off, bytes.Count - off, typeCount);
                    break;
                case "images":
                    if (version.HasCompactIndices)
                    {
                        WriteI32(strPool["Test.dll"]);
                        WriteI32(0);
                        WriteIdx(0, tdWidth);
                        WriteU32((uint)typeCount);
                        WriteIdx(0, tdWidth);
                        WriteU32(0);
                        WriteIdx(-1, mWidth);
                        WriteU32(1);
                        WriteI32(0);
                        WriteU32(0);
                        if (version.HasV108EmbeddedGenerics)
                        {
                            WriteU32(0); WriteU32(0); WriteU32(0);
                            WriteIdx(0, tdWidth); WriteU32(0);
                        }
                        if (version.HasV112CompactMetadata)
                        {
                            WriteI32(0); WriteI32(0); WriteI32(0);
                            WriteIdx(0, mWidth);
                        }
                    }
                    else
                    {
                        WriteI32(strPool["Test.dll"]);
                        WriteI32(0);
                        WriteI32(0);
                        WriteU32((uint)typeCount);
                        if (version.HasExportedTypeDefinitions) { WriteI32(0); WriteU32(0); }
                        WriteI32(-1);
                        if (version.HasTokens) WriteU32(version.Major == 24 && version.Minor == 1 ? 0x01000001u : 1u);
                        if (version.HasImageAttributeRanges) { WriteI32(0); WriteU32(0); }
                    }
                    map[name] = (off, bytes.Count - off, 1);
                    break;
                case "assemblies":
                    WriteI32(0);
                    WriteU32(version.HasImageAttributeRanges ? 0x20000001u : 0u);
                    if (version.HasAssemblyModuleToken) WriteU32(0x00000001u);
                    if (version.HasReferencedAssemblies)
                    {
                        WriteI32(corruptHugeIndices ? -1 : 0);
                        WriteI32(corruptHugeIndices ? int.MaxValue : 0);
                    }
                    WriteI32(strPool["Test"]);
                    WriteI32(strPool[""]);
                    if (version.HasHashValueIndex) WriteI32(0);
                    WriteI32(0); WriteU32(0); WriteI32(0); WriteU32(0);
                    WriteI32(1); WriteI32(0); WriteI32(0); WriteI32(0);
                    WriteI32(0); WriteI32(0);
                    map[name] = (off, bytes.Count - off, 1);
                    break;
                default:
                    map[name] = (off, 0, 0);
                    break;
            }
        }

        var result = bytes.ToArray();
        patchHeader?.Invoke(map, result);

        BinaryPrimitives.WriteUInt32LittleEndian(result.AsSpan(0, 4), sanityOverride ?? MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(4, 4), version.Major);
        var pos = 8;
        foreach (var (name, _) in sections)
        {
            var (off, sz, cnt) = map[name];
            BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(pos, 4), off);
            BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(pos + 4, 4), sz);
            pos += 8;
            if (version.HasSectionCounts)
            {
                BinaryPrimitives.WriteInt32LittleEndian(result.AsSpan(pos, 4), cnt);
                pos += 4;
            }
        }
        return result;
    }

    private static (GlobalMetadata Md, MetadataModel Model, DiagnosticCollector Sink) LoadBytes(byte[] bytes)
    {
        var path = Path.Combine(Path.GetTempPath(), $"il2cpp_stress_{Guid.NewGuid():N}.dat");
        File.WriteAllBytes(path, bytes);
        try
        {
            var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            var md = GlobalMetadata.Load(path, sink);
            var model = MetadataModel.Build(md, sink);
            return (md, model, sink);
        }
        finally
        {
            // The returned metadata keeps the file memory-mapped; on Windows a
            // mapped file cannot be deleted until it is disposed, so cleanup
            // is best-effort and the temp file is left for the OS to reclaim.
            try { if (File.Exists(path)) File.Delete(path); }
            catch (Exception ex) when (ex is IOException or UnauthorizedAccessException) { }
        }
    }

    [Theory]
    [InlineData(16, 0)]
    [InlineData(19, 0)]
    [InlineData(20, 0)]
    [InlineData(21, 0)]
    [InlineData(22, 0)]
    [InlineData(23, 0)]
    [InlineData(24, 0)]
    [InlineData(24, 1)]
    [InlineData(24, 2)]
    [InlineData(24, 4)]
    [InlineData(27, 0)]
    [InlineData(29, 0)]
    [InlineData(31, 0)]
    [InlineData(38, 0)]
    [InlineData(39, 0)]
    [InlineData(104, 0)]
    [InlineData(105, 0)]
    [InlineData(106, 0)]
    [InlineData(107, 0)]
    [InlineData(108, 0)]
    [InlineData(112, 0)]
    public void AllSupportedVersions_ParseCleanly(int major, int minor)
    {
        var ver = new MetadataVersion(major, minor);
        var bytes = BuildSyntheticMetadata(ver, unicodeNames: true, corruptHugeIndices: false);
        var (md, model, sink) = LoadBytes(bytes);
        using (md)
        {
            Assert.Equal(major, md.Version.Major);
            Assert.Equal(2, model.Types.Count);
            Assert.Equal("\u30C6\u30B9\u30C8\u578B", model.Types[0].Name);
            Assert.Equal("\u30C6\u30B9\u30C8\u578B", model.Types[1].Name);
            Assert.False(sink.HasErrors);
        }
    }

    [Fact]
    public void PatchedMagic_ValidLayoutAccepted_ZeroedCorruptRejected()
    {
        var validCustom = BuildSyntheticMetadata(new MetadataVersion(31), sanityOverride: 0x12345678u);
        var (md, _, sink) = LoadBytes(validCustom);
        using (md)
        {
            Assert.True(md.Recovery?.CustomMagicAccepted);
            Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataCustomMagic);
        }

        var zeroedGarbage = new byte[512];
        Assert.Throws<MetadataLoadException>(() => LoadBytes(zeroedGarbage));
    }

    [Theory]
    [InlineData(16)]
    [InlineData(24)]
    [InlineData(27)]
    [InlineData(31)]
    [InlineData(38)]
    [InlineData(39)]
    [InlineData(108)]
    [InlineData(112)]
    public void TruncationsAcrossBoundaries_NeverCrashWithUnhandledException(int major)
    {
        var full = BuildSyntheticMetadata(new MetadataVersion(major));
        var hdr = MetadataHeader.SizeFor(new MetadataVersion(major));
        int[] cuts = [0, 4, 7, 8, 12, 64, hdr - 4, hdr + 8];
        foreach (var len in cuts)
        {
            var sliced = full[..Math.Clamp(len, 0, full.Length)];
            try
            {
                var (md, _, _) = LoadBytes(sliced);
                md.Dispose();
            }
            catch (MetadataLoadException)
            {
                // Expected graceful failure on truncated headers.
            }
        }
    }

    [Fact]
    public void BogusHugeCounts_CompactTablesAndV39Strings_DoNotOom()
    {
        var v39 = BuildSyntheticMetadata(new MetadataVersion(39), patchHeader: (map, _) =>
        {
            var lit = map["stringLiteral"];
            map["stringLiteral"] = (lit.Offset, lit.Size, int.MaxValue);
            var m = map["methods"];
            map["methods"] = (m.Offset, m.Size, int.MaxValue);
        });
        var (md, _, sink) = LoadBytes(v39);
        using (md)
        {
            Assert.Empty(md.Methods);
            Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataSectionMisaligned);
        }
    }

    [Fact]
    public void OverlappingNegativeAndOutOfBoundsSections_ReportDiagnosticsSafely()
    {
        var bytes = BuildSyntheticMetadata(new MetadataVersion(31), patchHeader: (map, _) =>
        {
            var s = map["string"];
            var m = map["methods"];
            map["methods"] = (s.Offset, m.Size, m.Count); // overlaps string
            map["events"] = (-16, 32, 0); // negative offset
            map["stringLiteralData"] = (999999, 100, 0); // out of bounds
        });
        var (md, _, sink) = LoadBytes(bytes);
        using (md)
        {
            Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataSectionsOverlap);
            Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataSectionOutOfBounds);
            Assert.StartsWith("<bad-literal-", md.GetStringLiteral(0));
            Assert.StartsWith("<bad-string-", md.GetString(-1));
        }
    }

    [Fact]
    public void HugeNegativeIndicesAndNestedTypeCycles_TerminateSafely()
    {
        // Self-cycle (0 -> 0) and 2-node cycle (1 -> 0 while 0 -> 1)
        var bytes = BuildSyntheticMetadata(new MetadataVersion(31), nestedTypes: [1, 0], typeCount: 2, corruptHugeIndices: true);
        var (md, model, sink) = LoadBytes(bytes);
        using (md)
        {
            Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataIndexOutOfRange);
            var names = new TypeNameService(md, model, null);
            foreach (var t in model.Types)
            {
                Assert.False(string.IsNullOrEmpty(t.FullName));
                Assert.False(string.IsNullOrEmpty(names.TypeDefName(t.Index, includeNamespace: true)));
            }
        }
    }

    [Fact]
    public void V24EmptyStringLiteral_AndV38CompactDetection_ResolveCorrectly()
    {
        var v242 = BuildSyntheticMetadata(new MetadataVersion(24, 2), emptyStringLiterals: true);
        var (md242, _, _) = LoadBytes(v242);
        using (md242)
        {
            Assert.Equal(24, md242.Version.Major);
            Assert.True(md242.Version.Minor >= 2);
        }

        var v38 = BuildSyntheticMetadata(new MetadataVersion(38));
        var (md38, _, _) = LoadBytes(v38);
        using (md38)
        {
            Assert.Equal(38, md38.Version.Major);
            Assert.False(md38.Version.HasCompactParameterIndex);
            Assert.Equal(4, md38.IndexSizes.ParameterIndex);
        }
    }

    [Fact]
    public void EmptyTypeDefsAndImages_RegistrationScan_StopsCleanly()
    {
        var bytes = BuildSyntheticMetadata(new MetadataVersion(31), typeCount: 0, patchHeader: (map, _) =>
        {
            map["images"] = (map["images"].Offset, 0, 0);
            map["assemblies"] = (map["assemblies"].Offset, 0, 0);
            map["methods"] = (map["methods"].Offset, 0, 0);
        });
        var (md, _, _) = LoadBytes(bytes);
        using (md)
        {
            foreach (var is64 in new[] { false, true })
            {
                var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
                using var bin = new DummyBinary(is64);
                var reg = Il2CppRegistration.Load(bin, md, sink);
                Assert.False(reg.IsComplete);
                Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.RegistrationNotFound);
            }
        }
    }

    [Fact]
    public void TruncatedCompressedIntegersAndMalformedAttrBlobs_NeverThrowOutOfRange()
    {
        Assert.False(DefaultValueReader.TryReadCompressedUInt32([], out _, out _));
        Assert.False(DefaultValueReader.TryReadCompressedUInt32([0x80], out _, out _));
        Assert.False(DefaultValueReader.TryReadCompressedUInt32([0xC0, 0x01], out _, out _));
        Assert.False(DefaultValueReader.TryReadCompressedUInt32([0xF0, 0x01, 0x02], out _, out _));
        Assert.Throws<InvalidDataException>(() => DefaultValueReader.ReadCompressedUInt32([0xF0, 0x01], out _));

        // Build v29 metadata with malformed truncated attributeData blob.
        var bytes = BuildSyntheticMetadata(new MetadataVersion(29), patchHeader: (map, _) =>
        {
            map["attributeData"] = (map["string"].Offset, 4, 4);
        });
        var (md, _, _) = LoadBytes(bytes);
        using (md)
        {
            var ca = new CustomAttributeReader(md, null);
            Assert.Empty(ca.ReadForToken(0, 0x02000001u));
        }
    }

    [Fact]
    public void SeededMutationFuzz_AcrossV24V31V39V112_NeverThrowsUnexpectedExceptions()
    {
        var rng = new Random(1337);
        int[] majors = [24, 31, 39, 112];
        foreach (var major in majors)
        {
            var baseBytes = BuildSyntheticMetadata(new MetadataVersion(major));
            for (var trial = 0; trial < 15; trial++)
            {
                var mutated = (byte[])baseBytes.Clone();
                var flips = 1 + rng.Next(4);
                for (var f = 0; f < flips; f++)
                {
                    var idx = rng.Next(8, mutated.Length);
                    mutated[idx] = (byte)rng.Next(256);
                }
                try
                {
                    var (md, model, _) = LoadBytes(mutated);
                    using (md)
                    {
                        foreach (var t in model.Types) _ = t.FullName;
                        if (md.StringLiterals.Length > 0) _ = md.GetStringLiteral(0);
                    }
                }
                catch (MetadataLoadException)
                {
                    // Expected graceful rejection.
                }
                catch (Exception ex) when (ex is IndexOutOfRangeException or ArgumentOutOfRangeException
                    or OutOfMemoryException or OverflowException or DivideByZeroException)
                {
                    Assert.Fail($"Fuzz crash on v{major} trial {trial}: {ex.GetType().Name}: {ex.Message}");
                }
            }
        }
    }
}
