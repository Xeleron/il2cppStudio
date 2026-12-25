using System.Collections.Concurrent;
using System.Text;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;

namespace Il2CppStudio.Core.Metadata;

public sealed class MetadataLoadException(string message, Exception? inner = null) : Exception(message, inner);

/// <summary>Validation result for one header section.</summary>
public sealed record MetadataSectionReport(
    string Name, int Offset, int Size, int ElementSize, int ElementCount, bool InBounds, bool Aligned, string Description);

/// <summary>
/// Parser for global-metadata.dat, versions 16 to 31. Tables are decoded eagerly into arrays of small
/// structs; string tables stay in the memory-mapped file and are decoded on demand with a cache.
/// </summary>
public sealed class GlobalMetadata : IDisposable
{
    private readonly struct BackingStore : IDisposable
    {
        private readonly IDisposable? _owner;
        public string Path { get; }
        public int Length { get; }
        public ReadOnlyMemory<byte> Memory { get; }
        public ReadOnlySpan<byte> Span => Memory.Span;

        public BackingStore(MappedFile mapped)
        {
            Path = mapped.Path;
            Length = mapped.Length;
            Memory = mapped.Memory;
            _owner = mapped;
        }

        public BackingStore(VirtualFileBuffer buffer)
        {
            Path = buffer.VirtualPath;
            Length = buffer.Length;
            Memory = buffer.Memory;
            _owner = null; // Owned by the enclosing VirtualArchiveSession.
        }

        public BackingStore(string path, byte[] ownedBytes)
        {
            Path = path;
            Length = ownedBytes.Length;
            Memory = ownedBytes;
            _owner = null;
        }

        public void Dispose() => _owner?.Dispose();
    }

    private readonly BackingStore _file;
    private readonly IDiagnosticSink _sink;
    private readonly ConcurrentDictionary<int, string> _stringCache = new();
    private readonly List<MetadataSectionReport> _sectionReports = [];

    public string Path => _file.Path;
    public int FileSize => _file.Length;
    public MetadataRecoveryResult? Recovery { get; }
    public MetadataHeader Header { get; }
    public MetadataVersion Version => Header.Version;
    public IReadOnlyList<MetadataSectionReport> SectionReports => _sectionReports;

    public Il2CppStringLiteral[] StringLiterals { get; }
    public Il2CppEventDefinition[] Events { get; }
    public Il2CppPropertyDefinition[] Properties { get; }
    public Il2CppMethodDefinition[] Methods { get; }
    public Il2CppDefaultValue[] ParameterDefaultValues { get; }
    public Il2CppDefaultValue[] FieldDefaultValues { get; }
    public Il2CppFieldMarshaledSize[] FieldMarshaledSizes { get; }
    public Il2CppParameterDefinition[] Parameters { get; }
    public Il2CppFieldDefinition[] Fields { get; }
    public Il2CppGenericParameter[] GenericParameters { get; }
    public int[] GenericParameterConstraints { get; }
    public Il2CppGenericContainer[] GenericContainers { get; }
    public int[] NestedTypes { get; }
    public int[] Interfaces { get; }
    public uint[] VTableMethods { get; }
    public Il2CppInterfaceOffsetPair[] InterfaceOffsets { get; }
    public Il2CppTypeDefinition[] TypeDefinitions { get; }
    public Il2CppImageDefinition[] Images { get; }
    public Il2CppAssemblyDefinition[] Assemblies { get; }
    public Il2CppFieldRef[] FieldRefs { get; }
    public int[] ReferencedAssemblies { get; }
    public Registration.Il2CppRgctxEntry[] RgctxEntries { get; } = [];
    public Il2CppCustomAttributeTypeRange[] AttributeTypeRanges { get; } = [];   // v27
    public int[] AttributeTypes { get; } = [];                                   // v27
    public Il2CppCustomAttributeDataRange[] AttributeDataRanges { get; } = [];   // v29+
    public int[] UnresolvedIndirectCallParameterTypes { get; }
    public Il2CppMetadataRange[] UnresolvedIndirectCallParameterRanges { get; }
    public Il2CppWindowsRuntimeTypeNamePair[] WindowsRuntimeTypeNames { get; }
    public int[] ExportedTypeDefinitions { get; }

    /// <summary>v24 only: per-method runtime-metadata usage ranges and (destination global, encoded source) pairs.</summary>
    public Il2CppMetadataUsageList[] MetadataUsageLists { get; } = [];
    public Il2CppMetadataUsagePair[] MetadataUsagePairs { get; } = [];

    /// <summary>v108+: methodSpecs and genericMethodTable live directly inside global-metadata.dat.</summary>
    public Registration.Il2CppMethodSpecRecord[] EmbeddedMethodSpecs { get; } = [];
    public Registration.Il2CppGenericMethodFunction[] EmbeddedGenericMethodTable { get; } = [];
    public SerializedIndexSizes IndexSizes { get; }

    private GlobalMetadata(BackingStore file, IDiagnosticSink sink, MetadataRecoveryResult? recovery)
    {
        _file = file;
        _sink = sink;
        Recovery = recovery;
        var data = file.Span;

        if (data.Length < 8)
            throw Fail(DiagnosticCodes.MetadataBadMagic, $"File is only {data.Length} bytes; not a metadata file.");

        var sanity = BitConverter.ToUInt32(data);
        var rawVersion = BitConverter.ToInt32(data[4..]);
        if (sanity != MetadataHeader.ExpectedSanity && recovery?.CustomMagicAccepted != true)
        {
            _sink.Error(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataPossiblyEncrypted,
                $"Magic is 0x{sanity:X8}, expected 0x{MetadataHeader.ExpectedSanity:X8}. The file is either not IL2CPP metadata, " +
                "or it has been encrypted/obfuscated by the game developer. Pass --metadata-xor-key <hex> if it uses a custom key.", Loc());
            throw new MetadataLoadException("Invalid metadata magic.");
        }

        var version = ResolveVersion(rawVersion);
        if (data.Length < MetadataHeader.SizeFor(version))
            throw Fail(DiagnosticCodes.MetadataSectionOutOfBounds, "File is shorter than the metadata header.");

        Header = MetadataHeader.Read(data, version);
        _sink.Info(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataVersionResolved,
            $"Metadata v{version} ({version.UnityRange}), header {Header.HeaderSize} bytes, file {data.Length:N0} bytes.", Loc());

        ValidateHeaderLayout(data.Length);
        CrossCheckMethodLayout();
        IndexSizes = version.HasCompactIndices ? DeriveIndexSizes(version) : SerializedIndexSizes.Fixed4;
        var sz = IndexSizes;

        StringLiterals = version.HasV39StringLiterals ? ReadV39StringLiterals() : ReadTable<Il2CppStringLiteral>("stringLiteral");
        if (version.HasCompactIndices)
        {
            Events = ReadCompact("events", (ref r) => Il2CppEventDefinition.ReadCompact(ref r, version, sz));
            Properties = ReadCompact("properties", (ref r) => Il2CppPropertyDefinition.ReadCompact(ref r, version, sz));
            int[]? methodSigOffsets = null;
            if (version.HasV112CompactMetadata)
            {
                ReportBlob("methodSigs");
                var methSec = Header["methods"];
                var safeSigCount = methSec.Offset >= 0 && methSec.Size >= 0 && methSec.End <= _file.Length
                    ? Math.Clamp(methSec.Count, 0, methSec.Size)
                    : 0;
                var sigOffsets = new int[safeSigCount];
                var mIdx = 0;
                Methods = ReadCompact("methods", (ref r) =>
                {
                    var m = Il2CppMethodDefinition.ReadCompactV112(ref r, sz, out var sigOff);
                    if (mIdx < sigOffsets.Length) sigOffsets[mIdx++] = sigOff;
                    return m;
                });
                methodSigOffsets = sigOffsets;
            }
            else
            {
                Methods = ReadCompact("methods", (ref r) => Il2CppMethodDefinition.ReadCompact(ref r, sz));
            }
            ParameterDefaultValues = ReadCompact("parameterDefaultValues", (ref r) => Il2CppDefaultValue.ReadParamCompact(ref r, version, sz));
            FieldDefaultValues = ReadCompact("fieldDefaultValues", (ref r) => Il2CppDefaultValue.ReadFieldCompact(ref r, version, sz));
            FieldMarshaledSizes = ReadCompact("fieldMarshaledSizes", (ref r) => Il2CppFieldMarshaledSize.ReadCompact(ref r, version, sz));
            var parameters = ReadCompact("parameters", (ref r) => Il2CppParameterDefinition.ReadCompact(ref r, version, sz));
            Fields = ReadCompact("fields", (ref r) => Il2CppFieldDefinition.ReadCompact(ref r, version, sz));
            GenericParameters = ReadCompact("genericParameters", (ref r) => Il2CppGenericParameter.ReadCompact(ref r, sz));
            GenericParameterConstraints = ReadCompactInts("genericParameterConstraints", sz.TypeIndex);
            GenericContainers = ReadCompact("genericContainers", (ref r) => Il2CppGenericContainer.ReadCompact(ref r, version, sz));
            NestedTypes = ReadInts("nestedTypes");
            Interfaces = ReadCompactInts("interfaces", sz.TypeIndex);
            VTableMethods = [.. ReadInts("vtableMethods").Select(i => unchecked((uint)i))];
            InterfaceOffsets = ReadCompact("interfaceOffsets", (ref r) => Il2CppInterfaceOffsetPair.ReadCompact(ref r, sz));
            TypeDefinitions = ReadCompact("typeDefinitions", (ref r) => Il2CppTypeDefinition.ReadCompact(ref r, version, sz));
            if (Header.TryGet("typeInlineArrays", out _)) ReportCounted("typeInlineArrays");
            if (Header.TryGet("typeExplicitSizes", out _)) ReportCounted("typeExplicitSizes");
            Images = ReadCompact("images", (ref r) => Il2CppImageDefinition.ReadCompact(ref r, version, sz));
            Assemblies = ReadTable<Il2CppAssemblyDefinition>("assemblies");
            FieldRefs = ReadCompact("fieldRefs", (ref r) => Il2CppFieldRef.ReadCompact(ref r, version, sz));
            ReferencedAssemblies = ReadInts("referencedAssemblies");
            AttributeDataRanges = ReadTable<Il2CppCustomAttributeDataRange>("attributeDataRange");
            ReportBlob("attributeData");
            UnresolvedIndirectCallParameterTypes = ReadCompactInts("unresolvedIndirectCallParameterTypes", sz.TypeIndex);
            UnresolvedIndirectCallParameterRanges = ReadTable<Il2CppMetadataRange>("unresolvedIndirectCallParameterRanges");
            WindowsRuntimeTypeNames = ReadCompact("windowsRuntimeTypeNames", (ref r) => Il2CppWindowsRuntimeTypeNamePair.ReadCompact(ref r, sz));
            ExportedTypeDefinitions = ReadInts("exportedTypeDefinitions");
            if (version.HasV108EmbeddedGenerics)
            {
                var onGeneric = ReadCompact("methodSpecsOnGenericType", (ref r) =>
                    new Registration.Il2CppMethodSpecRecord(
                        SerializedIndexSizes.ReadIndex(ref r, sz.MethodIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.GenericInstIndex),
                        -1));
                var genericOnType = ReadCompact("genericMethodSpecsOnType", (ref r) =>
                    new Registration.Il2CppMethodSpecRecord(
                        SerializedIndexSizes.ReadIndex(ref r, sz.MethodIndex),
                        -1,
                        SerializedIndexSizes.ReadIndex(ref r, sz.GenericInstIndex)));
                var fullSpecs = ReadCompact("methodSpecs", (ref r) =>
                    new Registration.Il2CppMethodSpecRecord(
                        SerializedIndexSizes.ReadIndex(ref r, sz.MethodIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.GenericInstIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.GenericInstIndex)));
                EmbeddedMethodSpecs = [.. onGeneric, .. genericOnType, .. fullSpecs];

                var noAdj = ReadCompact("genericMethodFunctionsDefinitions", (ref r) =>
                    new Registration.Il2CppGenericMethodFunction(
                        SerializedIndexSizes.ReadIndex(ref r, sz.GenericMethodIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.MethodPointerTableIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.InvokerTableIndex),
                        -1));
                var withAdj = ReadCompact("genericMethodFunctionsDefinitionsWithAdjustor", (ref r) =>
                    new Registration.Il2CppGenericMethodFunction(
                        SerializedIndexSizes.ReadIndex(ref r, sz.GenericMethodIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.MethodPointerTableIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.InvokerTableIndex),
                        SerializedIndexSizes.ReadIndex(ref r, sz.AdjustorThunkIndex)));
                EmbeddedGenericMethodTable = [.. noAdj, .. withAdj];

                ReportCounted("invokerIndices");
                ReportCounted("rgctxRanges");
                ReportCounted("rgctxValues");
                ReportCounted("staticConstructorTypeIndices");
            }
            if (version.HasV112CompactMetadata && methodSigOffsets is not null)
            {
                var gtSec = Header["generatedMethodTypeInfos"];
                var gtStride = gtSec.Count > 0 ? gtSec.Size / gtSec.Count : 12;
                var genTypeInfos = ReadCompact("generatedMethodTypeInfos", (ref r) => gtStride == 12
                    ? (TypeIndex: r.ReadInt32(), GenStart: r.ReadInt32(), GenCount: r.ReadUInt32())
                    : (TypeIndex: SerializedIndexSizes.ReadIndex(ref r, sz.TypeDefinitionIndex),
                       GenStart: SerializedIndexSizes.ReadIndex(ref r, sz.MethodIndex),
                       GenCount: r.ReadUInt32()));
                var genMethodTokens = ReadTable<Int32Element>("generatedMethodTokens").Select(e => unchecked((uint)e.Value)).ToArray();
                parameters = ApplyV112PostProcessing(methodSigOffsets, sz, parameters, genTypeInfos, genMethodTokens);
            }
            Parameters = parameters;
        }
        else
        {
            Events = ReadTable<Il2CppEventDefinition>("events");
            Properties = ReadTable<Il2CppPropertyDefinition>("properties");
            Methods = ReadTable<Il2CppMethodDefinition>("methods");
            ParameterDefaultValues = ReadTable<Il2CppDefaultValue>("parameterDefaultValues");
            FieldDefaultValues = ReadTable<Il2CppDefaultValue>("fieldDefaultValues");
            FieldMarshaledSizes = ReadTable<Il2CppFieldMarshaledSize>("fieldMarshaledSizes");
            Parameters = ReadTable<Il2CppParameterDefinition>("parameters");
            Fields = ReadTable<Il2CppFieldDefinition>("fields");
            GenericParameters = ReadTable<Il2CppGenericParameter>("genericParameters");
            GenericParameterConstraints = ReadInts("genericParameterConstraints");
            GenericContainers = ReadTable<Il2CppGenericContainer>("genericContainers");
            NestedTypes = ReadInts("nestedTypes");
            Interfaces = ReadInts("interfaces");
            VTableMethods = [.. ReadInts("vtableMethods").Select(i => unchecked((uint)i))];
            InterfaceOffsets = ReadTable<Il2CppInterfaceOffsetPair>("interfaceOffsets");
            TypeDefinitions = ReadTable<Il2CppTypeDefinition>("typeDefinitions");
            Images = ReadTable<Il2CppImageDefinition>("images");
            // 24.1 builds from late 2018.4 already dropped hashValueIndex: pick the assembly layout that divides evenly.
            Assemblies = version.IsV24 && Images.Length > 0 && Header["assemblies"].Size / Images.Length == 64 && version.HasHashValueIndex
                ? ReadTable<Il2CppAssemblyDefinition>("assemblies", new MetadataVersion(24, 4))
                : ReadTable<Il2CppAssemblyDefinition>("assemblies");
            FieldRefs = version.HasFieldRefs ? ReadTable<Il2CppFieldRef>("fieldRefs") : [];
            ReferencedAssemblies = version.HasReferencedAssemblies ? ReadInts("referencedAssemblies") : [];
            if (Header.TryGet("rgctxEntries", out var rgctxSec))
            {
                ReportBlob("rgctxEntries");
                if (rgctxSec.Offset >= 0 && rgctxSec.Size >= 0 && rgctxSec.End <= _file.Length)
                {
                    var count = rgctxSec.Size / 8;
                    var entries = new Registration.Il2CppRgctxEntry[count];
                    var r = new SpanReader(_file.Span.Slice(rgctxSec.Offset, count * 8));
                    for (var i = 0; i < count; i++)
                        entries[i] = new Registration.Il2CppRgctxEntry((Registration.Il2CppRgctxDataType)r.ReadInt32(), r.ReadInt32());
                    RgctxEntries = entries;
                }
            }
            if (version.HasMetadataUsageTables)
            {
                MetadataUsageLists = ReadTable<Il2CppMetadataUsageList>("metadataUsageLists");
                MetadataUsagePairs = ReadTable<Il2CppMetadataUsagePair>("metadataUsagePairs");
            }
            if (version.HasAttributeDataBlobs)
            {
                AttributeDataRanges = ReadTable<Il2CppCustomAttributeDataRange>("attributeDataRange");
                ReportBlob("attributeData");
            }
            else if (version.HasCustomAttributeTables)
            {
                AttributeTypeRanges = ReadTable<Il2CppCustomAttributeTypeRange>("attributesInfo");
                AttributeTypes = ReadInts("attributeTypes");
            }
            UnresolvedIndirectCallParameterTypes = version.HasUnresolvedIndirectCalls ? ReadInts("unresolvedIndirectCallParameterTypes") : [];
            UnresolvedIndirectCallParameterRanges = version.HasUnresolvedIndirectCalls ? ReadTable<Il2CppMetadataRange>("unresolvedIndirectCallParameterRanges") : [];
            WindowsRuntimeTypeNames = version.HasWindowsRuntimeTypeNames ? ReadTable<Il2CppWindowsRuntimeTypeNamePair>("windowsRuntimeTypeNames") : [];
            ExportedTypeDefinitions = version.HasExportedTypeDefinitions ? ReadInts("exportedTypeDefinitions") : [];
        }
        ReportBlob("stringLiteralData");
        ReportBlob("string");
        ReportBlob("fieldAndParameterDefaultValueData");
        if (version.HasWindowsRuntimeStrings) ReportBlob("windowsRuntimeStrings");

        ValidateCrossReferences();
    }

    /// <summary>Opens and fully parses a metadata file. Throws <see cref="MetadataLoadException"/> on fatal errors.</summary>
    public static GlobalMetadata Load(string path, IDiagnosticSink sink, byte[]? xorKey = null)
    {
        MappedFile file;
        try { file = MappedFile.Open(path); }
        catch (Exception ex)
        {
            sink.Error(DiagnosticCategory.FileSystem, DiagnosticCodes.FileAccessFailed, $"Cannot open metadata: {ex.Message}", new() { File = path }, ex);
            throw new MetadataLoadException($"Cannot open '{path}'.", ex);
        }

        var store = new BackingStore(file);
        try
        {
            store = ResolveRecoveredStore(store, xorKey, sink, out var recovery);
            return new GlobalMetadata(store, sink, recovery);
        }
        catch (MetadataLoadException) { store.Dispose(); throw; }
        catch (Exception ex)
        {
            store.Dispose();
            sink.Fatal(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataSectionOutOfBounds,
                $"Unexpected failure while parsing metadata: {ex.Message}", new() { File = path }, ex);
            throw new MetadataLoadException("Metadata parse failed.", ex);
        }
    }

    /// <summary>Parses a <see cref="VirtualFileBuffer"/> (zero-copy mapped slice or in-memory stream) without disk extraction.</summary>
    public static GlobalMetadata Load(VirtualFileBuffer buffer, IDiagnosticSink sink, byte[]? xorKey = null)
    {
        var store = new BackingStore(buffer);
        try
        {
            store = ResolveRecoveredStore(store, xorKey, sink, out var recovery);
            return new GlobalMetadata(store, sink, recovery);
        }
        catch (MetadataLoadException) { throw; }
        catch (Exception ex)
        {
            sink.Fatal(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataSectionOutOfBounds,
                $"Unexpected failure while parsing metadata: {ex.Message}", new() { File = buffer.VirtualPath }, ex);
            throw new MetadataLoadException("Metadata parse failed.", ex);
        }
    }

    private static BackingStore ResolveRecoveredStore(BackingStore rawStore, byte[]? xorKey, IDiagnosticSink sink, out MetadataRecoveryResult? recovery)
    {
        recovery = MetadataDecryptor.TryRecover(rawStore.Span, xorKey, sink, rawStore.Path);
        if (recovery?.DecryptedBytes is { } decrypted)
        {
            var path = rawStore.Path;
            rawStore.Dispose();
            return new BackingStore(path, decrypted);
        }
        return rawStore;
    }

    // ------------------------------------------------------------------ strings

    /// <summary>Metadata identifier string (type/method/field names). Never throws; returns a marker on bad indices.</summary>
    public string GetString(int index)
    {
        if (_stringCache.TryGetValue(index, out var cached)) return cached;
        var section = Header["string"];
        if (section.Offset < 0 || section.Size <= 0 || section.End > _file.Length || index < 0 || index >= section.Size)
        {
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataStringOutOfRange,
                $"String index {index} outside string table (size {section.Size}).", Loc("string", index));
            return $"<bad-string-{index}>";
        }
        var region = _file.Span.Slice(section.Offset + index, section.Size - index);
        var end = region.IndexOf((byte)0);
        var s = Encoding.UTF8.GetString(end < 0 ? region : region[..end]);
        _stringCache.TryAdd(index, s);
        return s;
    }

    /// <summary>Assembly public keys are length-prefixed ECMA-335 blobs in the identifier heap.</summary>
    internal ReadOnlySpan<byte> GetAssemblyPublicKey(int index)
    {
        var heap = GetSectionBytes("string").Span;
        if (index <= 0 || index >= heap.Length) return [];

        var blob = heap[index..];
        var first = blob[0];
        var (length, prefix) = first switch
        {
            < 0x80 => ((int)first, 1),
            < 0xC0 when blob.Length >= 2 => (((first & 0x3F) << 8) | blob[1], 2),
            < 0xE0 when blob.Length >= 4 => (((first & 0x1F) << 24) | (blob[1] << 16) | (blob[2] << 8) | blob[3], 4),
            _ => (0, 0),
        };
        return length > 0 && length <= blob.Length - prefix ? blob.Slice(prefix, length) : [];
    }

    /// <summary>A C# string literal used by game code (ldstr).</summary>
    public string GetStringLiteral(int index)
    {
        if ((uint)index >= (uint)StringLiterals.Length) return $"<bad-literal-{index}>";
        var lit = StringLiterals[index];
        var data = Header["stringLiteralData"];
        if (data.Offset < 0 || data.Size < 0 || data.End > _file.Length
            || lit.DataIndex < 0 || lit.DataIndex > data.Size || lit.Length > (uint)(data.Size - lit.DataIndex))
        {
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataStringOutOfRange,
                $"String literal {index} (data {lit.DataIndex}, length {lit.Length}) exceeds literal data.", Loc("stringLiteral", index));
            return $"<bad-literal-{index}>";
        }
        return Encoding.UTF8.GetString(_file.Span.Slice(data.Offset + lit.DataIndex, (int)lit.Length));
    }

    /// <summary>Raw bytes of a header section (for extraction / hex view).</summary>
    public ReadOnlyMemory<byte> GetSectionBytes(string name)
    {
        var s = Header[name];
        return s.Offset >= 0 && s.End <= _file.Length ? _file.Memory.Slice(s.Offset, s.Size) : ReadOnlyMemory<byte>.Empty;
    }

    public ReadOnlySpan<byte> RawFile => _file.Span;
    public ReadOnlyMemory<byte> RawFileMemory => _file.Memory;

    // ------------------------------------------------------------------ parsing helpers

    private MetadataVersion ResolveVersion(int raw)
    {
        switch (raw)
        {
            case 16 or 19 or 20 or 21 or 22 or 23 or 27 or 29 or 31 or 38 or 39 or 104 or 105 or 106 or 107 or 108 or 112:
                return new MetadataVersion(raw);
            case 24:
                return ResolveV24Minor();
            case 17 or 18 or 25 or 26 or 28 or 30:
                throw Fail(DiagnosticCodes.MetadataVersionUnsupported,
                    $"Metadata v{raw} was never shipped by Unity; the header has likely been altered.");
            case < 16:
                throw Fail(DiagnosticCodes.MetadataVersionUnsupported,
                    $"Metadata v{raw} (pre Unity 5.3) is outside the supported range 16-112.");
            default:
                throw Fail(DiagnosticCodes.MetadataVersionUnsupported,
                    $"Metadata v{raw} is newer than the supported range 16-112. Add a layout for it before parsing.");
        }
    }

    /// <summary>
    /// v24 minor revision from structure alone (the file only stores 24): a 264-byte header (no rgctxEntries pair)
    /// is 24.2+, and 24.4 when assemblies are 64-byte records. Otherwise 24.1 if any image token read with the
    /// 24.0 (32-byte) image layout is not 1, else 24.0.
    /// </summary>
    private Il2CppParameterDefinition[] ApplyV112PostProcessing(
        int[] methodSigOffsets,
        in SerializedIndexSizes sz,
        Il2CppParameterDefinition[] parameters,
        (int TypeIndex, int GenStart, uint GenCount)[] genTypeInfos,
        uint[] genMethodTokens)
    {
        var sigSec = Header["methodSigs"];
        var sigSpan = sigSec.Offset >= 0 && sigSec.Size >= 0 && sigSec.End <= _file.Length
            ? _file.Span.Slice(sigSec.Offset, sigSec.Size)
            : ReadOnlySpan<byte>.Empty;

        List<Il2CppParameterDefinition>? extraParams = null;
        var baseParamCount = parameters.Length;

        for (var mi = 0; mi < Methods.Length; mi++)
        {
            if (mi >= methodSigOffsets.Length) break;
            var m = Methods[mi];
            var sigOff = methodSigOffsets[mi];
            if ((uint)sigOff >= (uint)sigSpan.Length) continue;

            var r = new SpanReader(sigSpan[sigOff..]);
            if (r.Remaining < sz.TypeIndex) continue;
            var retType = SerializedIndexSizes.ReadIndex(ref r, sz.TypeIndex);
            if (!TryReadCompressedUInt32(ref r, out var paramCountRaw)) continue;
            var paramCount = (ushort)Math.Min(paramCountRaw, ushort.MaxValue);
            if (sz.TypeIndex > 0 && paramCount > r.Remaining / sz.TypeIndex) continue;
            var finalParamStart = m.ParameterStart;

            if (paramCount > 0)
            {
                var paramTypes = new int[paramCount];
                for (var p = 0; p < paramCount; p++)
                    paramTypes[p] = SerializedIndexSizes.ReadIndex(ref r, sz.TypeIndex);

                var canWriteInPlace = m.ParameterStart >= 0 && (long)m.ParameterStart + paramCount <= baseParamCount;
                if (canWriteInPlace)
                {
                    for (var p = 0; p < paramCount; p++)
                    {
                        if (parameters[m.ParameterStart + p].TypeIndex != -1)
                        {
                            canWriteInPlace = false;
                            break;
                        }
                    }
                }

                if (canWriteInPlace)
                {
                    for (var p = 0; p < paramCount; p++)
                    {
                        var slot = m.ParameterStart + p;
                        parameters[slot] = parameters[slot] with
                        {
                            TypeIndex = paramTypes[p],
                            Token = 0x08000000u | (uint)(slot + 1),
                        };
                    }
                }
                else
                {
                    extraParams ??= [];
                    finalParamStart = baseParamCount + extraParams.Count;
                    for (var p = 0; p < paramCount; p++)
                        extraParams.Add(new Il2CppParameterDefinition(-1, 0x08000000u, paramTypes[p]));
                }
            }

            Methods[mi] = m with
            {
                ReturnType = retType,
                ParameterCount = paramCount,
                ParameterStart = finalParamStart,
            };
        }

        if (extraParams is { Count: > 0 })
            parameters = [.. parameters, .. extraParams];

        var genByType = new Dictionary<int, (int GenStart, int GenCount)>(genTypeInfos.Length);
        foreach (var (typeIdx, genStart, genCount) in genTypeInfos)
        {
            if ((uint)typeIdx >= (uint)TypeDefinitions.Length) continue;
            var gc = (int)genCount;
            genByType[typeIdx] = (genStart, gc);
            var td = TypeDefinitions[typeIdx];
            if (td.MethodStart < 0 && td.MethodCount == gc)
                TypeDefinitions[typeIdx] = td with { MethodStart = genStart };
        }

        var generatedMethodsStart = Methods.Length - genMethodTokens.Length;
        foreach (var img in Images)
        {
            for (var t = 0; t < img.TypeCount; t++)
            {
                var tdIdx = img.TypeStart + t;
                if ((uint)tdIdx >= (uint)TypeDefinitions.Length) break;

                var td = TypeDefinitions[tdIdx];
                TypeDefinitions[tdIdx] = td with { Token = 0x02000000u | (uint)(t + 1) };

                if (td.FieldStart >= 0)
                {
                    for (var f = 0; f < td.FieldCount; f++)
                    {
                        var fi = td.FieldStart + f;
                        if ((uint)fi >= (uint)Fields.Length) break;
                        Fields[fi] = Fields[fi] with { Token = 0x04000000u | (uint)(fi - img.FieldStart + 1) };
                    }
                }

                if (td.PropertyStart >= 0)
                {
                    for (var p = 0; p < td.PropertyCount; p++)
                    {
                        var pi = td.PropertyStart + p;
                        if ((uint)pi >= (uint)Properties.Length) break;
                        Properties[pi] = Properties[pi] with { Token = 0x17000000u | (uint)(pi - img.PropertyStart + 1) };
                    }
                }

                if (td.EventStart >= 0)
                {
                    for (var e = 0; e < td.EventCount; e++)
                    {
                        var ei = td.EventStart + e;
                        if ((uint)ei >= (uint)Events.Length) break;
                        Events[ei] = Events[ei] with { Token = 0x14000000u | (uint)(ei - img.EventStart + 1) };
                    }
                }

                if (genByType.TryGetValue(tdIdx, out var gi))
                {
                    var nonGenCount = Math.Max(0, td.MethodCount - gi.GenCount);
                    for (var m = 0; m < nonGenCount; m++)
                    {
                        var mi = td.MethodStart + m;
                        if ((uint)mi >= (uint)Methods.Length) break;
                        Methods[mi] = Methods[mi] with { Token = 0x06000000u | (uint)(mi - img.MethodStart + 1) };
                    }
                    for (var g = 0; g < gi.GenCount; g++)
                    {
                        var mi = gi.GenStart + g;
                        if ((uint)mi >= (uint)Methods.Length) break;
                        var genIdx = mi - generatedMethodsStart;
                        var tok = (uint)genIdx < (uint)genMethodTokens.Length
                            ? genMethodTokens[genIdx]
                            : (0x06000000u | (uint)(mi - img.MethodStart + 1));
                        Methods[mi] = Methods[mi] with { Token = tok };
                    }
                }
                else if (td.MethodStart >= 0)
                {
                    for (var m = 0; m < td.MethodCount; m++)
                    {
                        var mi = td.MethodStart + m;
                        if ((uint)mi >= (uint)Methods.Length) break;
                        Methods[mi] = Methods[mi] with { Token = 0x06000000u | (uint)(mi - img.MethodStart + 1) };
                    }
                }
            }
        }

        return parameters;
    }

    private static bool TryReadCompressedUInt32(ref SpanReader r, out uint value)
    {
        value = 0;
        if (r.Remaining < 1) return false;
        var b = r.ReadByte();
        if ((b & 0x80) == 0) { value = b; return true; }
        if ((b & 0xC0) == 0x80)
        {
            if (r.Remaining < 1) return false;
            value = ((uint)(b & ~0x80) << 8) | r.ReadByte();
            return true;
        }
        if ((b & 0xE0) == 0xC0)
        {
            if (r.Remaining < 3) return false;
            value = ((uint)(b & ~0xC0) << 24) | ((uint)r.ReadByte() << 16) | ((uint)r.ReadByte() << 8) | r.ReadByte();
            return true;
        }
        if (b == 0xF0)
        {
            if (r.Remaining < 4) return false;
            value = r.ReadUInt32();
            return true;
        }
        value = b switch { 0xFE => uint.MaxValue - 1, 0xFF => uint.MaxValue, _ => b };
        return true;
    }

    private MetadataVersion ResolveV24Minor()
    {
        var data = _file.Span;
        var size242 = MetadataHeader.SizeFor(new MetadataVersion(24, 2));
        var size241 = MetadataHeader.SizeFor(new MetadataVersion(24, 1));
        if (data.Length < size242)
            throw Fail(DiagnosticCodes.MetadataSectionOutOfBounds, "File is shorter than the v24 metadata header.");

        var h242 = MetadataHeader.Read(data, new MetadataVersion(24, 2));
        var firstNonZero242 = h242.Sections.Where(s => s.Size > 0 && s.Offset > 0).Select(s => s.Offset).DefaultIfEmpty(0).Min();
        if (firstNonZero242 == size242 || BitConverter.ToInt32(data[8..]) == size242)
        {
            var images = h242["images"].Size / 40;
            return new MetadataVersion(24, images > 0 && h242["assemblies"].Size / 68 < images ? 4 : 2);
        }
        if (data.Length < size241)
            throw Fail(DiagnosticCodes.MetadataSectionOutOfBounds, "File is shorter than the v24.0/24.1 metadata header.");
        var h1 = MetadataHeader.Read(data, new MetadataVersion(24, 1));
        var img = h1["images"];
        if (img.Offset >= 0 && img.Size >= 0 && img.End <= data.Length)
        {
            for (var off = img.Offset; off + 32 <= img.End && off + 32 <= data.Length; off += 32)
                if (BitConverter.ToUInt32(data[(off + 28)..]) != 1) return new MetadataVersion(24, 1);
        }
        return new MetadataVersion(24, 0);
    }

    private void ValidateHeaderLayout(int fileLength)
    {
        var first = Header.Sections.Where(s => s.Size > 0).MinBy(s => s.Offset);
        if (first is not null && first.Offset != Header.HeaderSize)
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataHeaderSizeMismatch,
                $"First table starts at 0x{first.Offset:X} but the v{Version} header is 0x{Header.HeaderSize:X} bytes. " +
                "The header layout may not match this file.", Loc());

        var ordered = Header.Sections.Where(s => s.Size > 0).OrderBy(s => s.Offset).ToList();
        for (var i = 1; i < ordered.Count; i++)
        {
            if (ordered[i].Offset < ordered[i - 1].End)
                _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionsOverlap,
                    $"Section '{ordered[i].Name}' (0x{ordered[i].Offset:X}) overlaps '{ordered[i - 1].Name}' (ends 0x{ordered[i - 1].End:X}).", Loc());
        }

        foreach (var s in Header.Sections)
        {
            if (s.Offset < 0 || s.Size < 0 || s.End > fileLength)
                _sink.Error(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionOutOfBounds,
                    $"Section '{s.Name}' [0x{s.Offset:X}, +{s.Size}] is outside the file (0x{fileLength:X} bytes).", Loc(s.Name));
        }
    }

    /// <summary>
    /// Independent check of the chosen layout: the methods table must divide evenly by the record size.
    /// If the other v27-31 size fits and the chosen one does not, the version field is lying.
    /// </summary>
    private void CrossCheckMethodLayout()
    {
        if (Version.Major < 27 || Version.HasCompactIndices) return;
        var size = Header["methods"].Size;
        var chosen = Il2CppMethodDefinition.SizeOf(Version);
        var alt = chosen == 36 ? 32 : 36;
        if (size % chosen != 0 && size % alt == 0)
            _sink.Error(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataLayoutAmbiguous,
                $"Methods table ({size} bytes) fits {alt}-byte records but not the {chosen}-byte v{Version} layout. " +
                "The version number in the header may have been modified.", Loc("methods"));
    }

    private delegate T CompactRowReader<out T>(ref SpanReader reader);

    private SerializedIndexSizes DeriveIndexSizes(MetadataVersion version) => DeriveIndexSizes(Header, version);

    internal static SerializedIndexSizes DeriveIndexSizes(MetadataHeader header, MetadataVersion version)
    {
        int Stride(string name, int fallback) =>
            header.TryGet(name, out var s) && s.Count > 0 ? s.Size / s.Count : fallback;
        static int Sane(int width) => width is >= 1 and <= 8 ? width : 4;

        var typeIdx = header["interfaces"].Count > 0 ? Stride("interfaces", 4)
            : header["interfaceOffsets"].Count > 0 ? Stride("interfaceOffsets", 8) - 4
            : header["fields"].Count > 0 ? Stride("fields", version.HasV112CompactMetadata ? 8 : 12) - (version.HasV112CompactMetadata ? 4 : 8)
            : (!version.HasV112CompactMetadata && header["parameters"].Count > 0) ? Stride("parameters", 12) - 8
            : header["genericParameterConstraints"].Count > 0 ? Stride("genericParameterConstraints", 4)
            : 4;
        typeIdx = Sane(typeIdx);
        var tdIdx = SerializedIndexSizes.GetIndexSize(header["typeDefinitions"].Count);
        var gcIdx = SerializedIndexSizes.GetIndexSize(header["genericContainers"].Count);
        var paramIdx = version.HasCompactParameterIndex ? SerializedIndexSizes.GetIndexSize(header["parameters"].Count) : 4;

        var ifacesIdx = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(header["interfaceOffsets"].Count) : 4;
        var eventIdx = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(header["events"].Count) : 4;
        var propIdx = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(header["properties"].Count) : 4;
        var nestedIdx = version.HasCompactV104Indices ? SerializedIndexSizes.GetIndexSize(header["nestedTypes"].Count) : 4;
        var methodIdx = version.HasCompactMethodIndex ? SerializedIndexSizes.GetIndexSize(header["methods"].Count) : 4;
        var gpIdx = version.HasCompactV106Indices ? SerializedIndexSizes.GetIndexSize(header["genericParameters"].Count) : 4;
        var fieldIdx = version.HasCompactV106Indices ? SerializedIndexSizes.GetIndexSize(header["fields"].Count) : 4;
        var defDataIdx = version.HasCompactV106Indices ? SerializedIndexSizes.GetIndexSize(header["fieldAndParameterDefaultValueData"].Count) : 4;

        var gInstIdx = 4;
        var gmIdx = 4;
        var invIdx = 4;
        var adjIdx = 4;
        var mpIdx = 4;
        if (version.HasV108EmbeddedGenerics)
        {
            gInstIdx = header["methodSpecsOnGenericType"].Count > 0 ? Stride("methodSpecsOnGenericType", methodIdx + 4) - methodIdx
                : header["genericMethodSpecsOnType"].Count > 0 ? Stride("genericMethodSpecsOnType", methodIdx + 4) - methodIdx
                : header["methodSpecs"].Count > 0 ? (Stride("methodSpecs", methodIdx + 8) - methodIdx) / 2
                : 4;
            var gmCount = header["methodSpecsOnGenericType"].Count + header["genericMethodSpecsOnType"].Count + header["methodSpecs"].Count;
            gmIdx = SerializedIndexSizes.GetIndexSize(gmCount);

            var invoker = header["invokerIndices"];
            invIdx = invoker.Count > 0 && invoker.Size > 0 ? invoker.Size / invoker.Count : 4;

            // The method-pointer width comes from the plain table; the adjustor row adds the thunk index.
            mpIdx = header["genericMethodFunctionsDefinitions"].Count > 0
                ? Stride("genericMethodFunctionsDefinitions", gmIdx + invIdx + 4) - gmIdx - invIdx
                : 4;
            adjIdx = header["genericMethodFunctionsDefinitionsWithAdjustor"].Count > 0
                ? Stride("genericMethodFunctionsDefinitionsWithAdjustor", gmIdx + invIdx + mpIdx + 4) - gmIdx - invIdx - mpIdx
                : 4;

            gInstIdx = Sane(gInstIdx);
            invIdx = Sane(invIdx);
            mpIdx = Sane(mpIdx);
            adjIdx = Sane(adjIdx);
        }

        return new SerializedIndexSizes
        {
            TypeIndex = typeIdx,
            TypeDefinitionIndex = tdIdx,
            GenericContainerIndex = gcIdx,
            ParameterIndex = paramIdx,
            GenericParameterIndex = gpIdx,
            InterfacesIndex = ifacesIdx,
            EventIndex = eventIdx,
            PropertyIndex = propIdx,
            NestedTypeIndex = nestedIdx,
            FieldIndex = fieldIdx,
            DefaultValueDataIndex = defDataIdx,
            MethodIndex = methodIdx,
            GenericInstIndex = gInstIdx,
            GenericMethodIndex = gmIdx,
            MethodPointerTableIndex = mpIdx,
            InvokerTableIndex = invIdx,
            AdjustorThunkIndex = adjIdx,
        };
    }

    private Il2CppStringLiteral[] ReadV39StringLiterals()
    {
        var s = Header["stringLiteral"];
        var inBounds = s.Offset >= 0 && s.Size >= 0 && s.End <= _file.Length;
        var maxEntries = inBounds ? s.Size / 4 : 0;
        if (s.Count < 0 || s.Count > maxEntries)
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionMisaligned,
                $"Section 'stringLiteral' count {s.Count} exceeds available {maxEntries} entries in {s.Size} bytes; clamping.", Loc("stringLiteral"));
        var count = Math.Clamp(s.Count, 0, maxEntries);
        var aligned = count == 0 ? s.Size == 0 : s.Size == s.Count * 4;
        _sectionReports.Add(new MetadataSectionReport(s.Name, s.Offset, s.Size, 4, count, inBounds, aligned, s.Description));
        if (!inBounds || count <= 1) return [];

        var r = new SpanReader(_file.Span.Slice(s.Offset, count * 4));
        var literalCount = count - 1;
        var result = new Il2CppStringLiteral[literalCount];
        var prev = r.ReadInt32();
        for (var i = 0; i < literalCount; i++)
        {
            var next = r.ReadInt32();
            var len = next >= prev ? (uint)(next - prev) : 0u;
            result[i] = new Il2CppStringLiteral(len, prev);
            prev = next;
        }
        return result;
    }

    private T[] ReadCompact<T>(string sectionName, CompactRowReader<T> read)
    {
        var s = Header[sectionName];
        var inBounds = s.Offset >= 0 && s.Size >= 0 && s.End <= _file.Length;
        if (s.Count < 0 || s.Count > s.Size || s.Count > 10_000_000)
        {
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionMisaligned,
                $"Compact section '{s.Name}' has implausible count {s.Count} for {s.Size} bytes; skipping to prevent invalid allocation.", Loc(s.Name));
            _sectionReports.Add(new MetadataSectionReport(s.Name, s.Offset, s.Size, 0, 0, inBounds, false, s.Description));
            return [];
        }
        var count = s.Count;
        var elementSize = count > 0 ? s.Size / count : 0;
        var aligned = count == 0 ? s.Size == 0 : s.Size % count == 0;
        _sectionReports.Add(new MetadataSectionReport(s.Name, s.Offset, s.Size, elementSize, count, inBounds, aligned, s.Description));
        if (!inBounds || count == 0) return [];

        var result = new T[count];
        var reader = new SpanReader(_file.Span.Slice(s.Offset, s.Size));
        var readCount = 0;
        try
        {
            for (; readCount < count; readCount++)
                result[readCount] = read(ref reader);
        }
        catch (DataBoundsException)
        {
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionMisaligned,
                $"Compact section '{s.Name}' truncated after {readCount} of {count} rows.", Loc(s.Name));
            return readCount == 0 ? [] : result[..readCount];
        }

        if (reader.Position != s.Size)
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionMisaligned,
                $"Compact section '{s.Name}' read {reader.Position} bytes vs header size {s.Size}.", Loc(s.Name));

        _sink.Verbose(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataTableRead, $"{s.Name}: {count:N0} x {elementSize} bytes.", Loc(s.Name));
        return result;
    }

    private int[] ReadCompactInts(string sectionName, int indexSize) =>
        ReadCompact(sectionName, (ref r) => SerializedIndexSizes.ReadIndex(ref r, indexSize));

    private void ReportCounted(string sectionName)
    {
        var s = Header[sectionName];
        var inBounds = s.Offset >= 0 && s.Size >= 0 && s.End <= _file.Length;
        var count = Math.Max(0, s.Count);
        var elemSize = count > 0 ? s.Size / count : 0;
        var aligned = count == 0 ? s.Size == 0 : s.Size % count == 0;
        _sectionReports.Add(new MetadataSectionReport(s.Name, s.Offset, s.Size, elemSize, count, inBounds, aligned, s.Description));
    }

    private T[] ReadTable<T>(string sectionName, MetadataVersion? layout = null) where T : IMetadataRecord<T>
    {
        var v = layout ?? Version;
        var s = Header[sectionName];
        var elementSize = T.SizeOf(v);
        var inBounds = s.Offset >= 0 && s.Size >= 0 && s.End <= _file.Length;
        var aligned = s.Size % elementSize == 0;
        var count = inBounds ? s.Size / elementSize : 0;
        _sectionReports.Add(new MetadataSectionReport(s.Name, s.Offset, s.Size, elementSize, count, inBounds, aligned, s.Description));

        if (!inBounds) return [];
        if (!aligned)
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataSectionMisaligned,
                $"Section '{s.Name}' size {s.Size} is not a multiple of the {elementSize}-byte record; trailing {s.Size % elementSize} byte(s) ignored.",
                Loc(s.Name));

        var result = new T[count];
        var reader = new SpanReader(_file.Span.Slice(s.Offset, count * elementSize));
        for (var i = 0; i < count; i++)
            result[i] = T.Read(ref reader, v);

        _sink.Verbose(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataTableRead, $"{s.Name}: {count:N0} x {elementSize} bytes.", Loc(s.Name));
        return result;
    }

    private int[] ReadInts(string sectionName) => [.. ReadTable<Int32Element>(sectionName).Select(e => e.Value)];

    private void ReportBlob(string sectionName)
    {
        var s = Header[sectionName];
        var inBounds = s.Offset >= 0 && s.Size >= 0 && s.End <= _file.Length;
        _sectionReports.Add(new MetadataSectionReport(s.Name, s.Offset, s.Size, 1, s.Size, inBounds, true, s.Description));
    }

    /// <summary>Checks that every start/count pair points inside its target table.</summary>
    private void ValidateCrossReferences()
    {
        var problems = 0;
        void Check(bool ok, string table, int index, string what)
        {
            if (ok) return;
            if (++problems <= 50)
                _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataIndexOutOfRange, what, Loc(table, index));
        }

        for (var i = 0; i < TypeDefinitions.Length; i++)
        {
            var t = TypeDefinitions[i];
            Check(InRange(t.MethodStart, t.MethodCount, Methods.Length), "typeDefinitions", i, $"Type {i}: methods [{t.MethodStart}, +{t.MethodCount}] out of range.");
            Check(InRange(t.FieldStart, t.FieldCount, Fields.Length), "typeDefinitions", i, $"Type {i}: fields [{t.FieldStart}, +{t.FieldCount}] out of range.");
            Check(InRange(t.PropertyStart, t.PropertyCount, Properties.Length), "typeDefinitions", i, $"Type {i}: properties out of range.");
            Check(InRange(t.EventStart, t.EventCount, Events.Length), "typeDefinitions", i, $"Type {i}: events out of range.");
            Check(InRange(t.NestedTypesStart, t.NestedTypeCount, NestedTypes.Length), "typeDefinitions", i, $"Type {i}: nested types out of range.");
            Check(InRange(t.InterfacesStart, t.InterfacesCount, Interfaces.Length), "typeDefinitions", i, $"Type {i}: interfaces out of range.");
            Check(InRange(t.VtableStart, t.VtableCount, VTableMethods.Length), "typeDefinitions", i, $"Type {i}: vtable out of range.");
        }
        for (var i = 0; i < Methods.Length; i++)
        {
            var m = Methods[i];
            Check(InRange(m.ParameterStart, m.ParameterCount, Parameters.Length), "methods", i, $"Method {i}: parameters out of range.");
            Check((uint)m.DeclaringType < (uint)TypeDefinitions.Length, "methods", i, $"Method {i}: declaring type {m.DeclaringType} out of range.");
        }
        for (var i = 0; i < Images.Length; i++)
        {
            var img = Images[i];
            Check(InRange(img.TypeStart, (int)img.TypeCount, TypeDefinitions.Length), "images", i, $"Image {i}: types out of range.");
        }

        if (problems > 50)
            _sink.Warn(DiagnosticCategory.MetadataIntegrity, DiagnosticCodes.MetadataIndexOutOfRange,
                $"{problems} cross-reference problems in total (first 50 reported individually).", Loc());
    }

    private static bool InRange(int start, int count, int length) =>
        count == 0 || (start >= 0 && (long)start + count <= length);

    private DiagnosticLocation Loc(string? table = null, int? index = null) => new() { File = Path, Table = table, MetadataIndex = index };

    private MetadataLoadException Fail(string code, string message)
    {
        _sink.Error(DiagnosticCategory.Metadata, code, message, Loc());
        return new MetadataLoadException(message);
    }

    public void Dispose() => _file.Dispose();
}
