using System.Collections.Concurrent;
using System.Runtime.InteropServices;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Registration;

/// <summary>Optional manual overrides for IL2CPP registration table virtual addresses.</summary>
public sealed record RegistrationOptions(
    ulong? CodeRegistrationVa = null,
    ulong? MetadataRegistrationVa = null);

/// <summary>
/// Locates and parses Il2CppCodeRegistration / Il2CppMetadataRegistration (libil2cpp il2cpp-class-internals.h,
/// Unity 2022.3 layout) in a 64-bit binary, using the signature-scan strategy of Il2CppDumper adapted to v27+:
/// <list type="bullet">
/// <item>MetadataRegistration: fieldOffsetsCount and typeDefinitionsSizesCount both equal the metadata
/// typeDefinitions count and are each followed by a valid data pointer.</item>
/// <item>CodeRegistration: codeGenModulesCount equals the image count and is followed by a pointer to an array
/// of Il2CppCodeGenModule* whose moduleName strings are the image names.</item>
/// </list>
/// Scanning is done over 8-byte aligned <see cref="ulong"/> views with vectorized <c>IndexOf</c>.
/// </summary>
public sealed partial class Il2CppRegistration
{
    public ulong CodeRegistrationVa { get; private set; }
    public ulong MetadataRegistrationVa { get; private set; }

    public IReadOnlyList<CodeGenModuleRecord> CodeGenModules { get; private set; } = [];
    public IReadOnlyList<ulong> GlobalMethodPointers { get; private set; } = [];
    public IReadOnlyList<ulong> GenericMethodPointers { get; private set; } = [];
    public IReadOnlyList<ulong> TypeVas { get; private set; } = [];
    public IReadOnlyList<Il2CppMethodSpecRecord> MethodSpecs { get; private set; } = [];
    public IReadOnlyList<Il2CppGenericMethodFunction> GenericMethodTable { get; private set; } = [];
    public IReadOnlyList<ulong> GenericInstVas { get; private set; } = [];
    public IReadOnlyList<ulong> FieldOffsetTableVas { get; private set; } = [];
    public bool FieldOffsetsArePointers { get; private set; } = true;
    public IReadOnlyList<ulong> TypeSizeTableVas { get; private set; } = [];
    public bool TypeSizesArePointers { get; private set; } = true;
    public int[] MethodReferences { get; private set; } = [];

    private int[] _flatFieldOffsets = [];
    private int[] _flatTypeInstanceSizes = [];

    /// <summary>Il2CppTypeDefinitionSizes.instance_size (includes the 16-byte object header, also for value types), or 0.</summary>
    public int GetInstanceSize(int typeDefIndex) => TypeSizesArePointers
        ? ((uint)typeDefIndex < (uint)TypeSizeTableVas.Count && TypeSizeTableVas[typeDefIndex] != 0 ? Reader.ReadI32(TypeSizeTableVas[typeDefIndex]) : 0)
        : ((uint)typeDefIndex < (uint)_flatTypeInstanceSizes.Length ? _flatTypeInstanceSizes[typeDefIndex] : 0);

    /// <summary>Unboxed size of a value type (instance_size minus the object header), or 0 if unknown.</summary>
    public int GetValueTypeSize(int typeDefIndex) => Math.Max(0, GetInstanceSize(typeDefIndex) - 2 * Ptr);
    public IReadOnlyDictionary<ulong, MetadataUsage> MetadataUsages { get; private set; } = new Dictionary<ulong, MetadataUsage>();

    private readonly Dictionary<ulong, int> _typeIndexByVa = [];
    private readonly Dictionary<ulong, int> _typeDefByTypeVa = [];
    private readonly Dictionary<ulong, int> _typeDefByTypeData = [];
    private readonly ConcurrentDictionary<ulong, Il2CppTypeRecord> _typeCache = new();
    private readonly Dictionary<(string Module, uint Token), Il2CppRgctxEntry[]> _rgctxByModuleToken = [];

    public IReadOnlyList<Il2CppRgctxEntry> GetRgctx(string moduleName, uint token) =>
        _rgctxByModuleToken.TryGetValue((moduleName, token), out var arr) ? arr : [];

    private ulong _codeGenModulesArrayVa;

    public VirtualReader Reader { get; }
    private readonly GlobalMetadata _md;
    private readonly IDiagnosticSink _sink;

    private Il2CppRegistration(VirtualReader reader, GlobalMetadata md, IDiagnosticSink sink)
    {
        Reader = reader; _md = md; _sink = sink;
    }

    internal static Il2CppRegistration CreateEmptyForTest(VirtualReader reader) =>
        new(reader, null!, NullDiagnosticSink.Instance);

    public bool IsComplete => CodeRegistrationVa != 0 && MetadataRegistrationVa != 0;

    public static Il2CppRegistration Load(IBinaryImage image, GlobalMetadata md, IDiagnosticSink sink, RegistrationOptions? options = null)
    {
        var reader = new VirtualReader(image);
        var hasOverrides = options is { CodeRegistrationVa: not null } or { MetadataRegistrationVa: not null };
        if (!hasOverrides && RegistrationCache.TryRead(image, md, out var cached))
        {
            var fast = new Il2CppRegistration(reader, md, sink);
            if (fast.TryLoadFromCache(in cached))
                return fast;
        }

        var reg = new Il2CppRegistration(reader, md, sink);
        if (options?.MetadataRegistrationVa is { } manualMetaVa)
            reg.ApplyManualMetadataRegistration(manualMetaVa);
        else
            reg.LocateMetadataRegistration();

        if (options?.CodeRegistrationVa is { } manualCodeVa)
            reg.ApplyManualCodeRegistration(manualCodeVa);
        else
            reg.LocateCodeRegistration();

        reg.ScanMetadataUsages();
        if (!hasOverrides && reg.IsComplete && !reg.UsedPermutedFallback)
        {
            var usages = reg.MetadataUsages as Dictionary<ulong, MetadataUsage>
                ?? new Dictionary<ulong, MetadataUsage>(reg.MetadataUsages);
            RegistrationCache.TryWrite(image, md,
                new CachedRegistration(reg.MetadataRegistrationVa, reg.CodeRegistrationVa, reg._codeGenModulesArrayVa, usages));
        }
        return reg;
    }

    private void ApplyManualMetadataRegistration(ulong va)
    {
        var fieldOffIdx = MetadataFieldOffsetsWordIndex;
        var typeSizeIdx = fieldOffIdx + 2;
        var lastWordEnd = va + (ulong)((typeSizeIdx + 2) * Ptr);
        if (va == 0 || !Reader.IsMapped(va) || lastWordEnd < va || !Reader.IsMapped(lastWordEnd - 1))
        {
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.AddressUnmapped,
                $"Manual MetadataRegistration VA 0x{va:X} is unmapped or truncated.",
                new() { File = Reader.Image.Path, VirtualAddress = va });
            return;
        }

        var typesWord = _md.Version.HasV108EmbeddedGenerics ? 4 : 6;
        var typesCount = At(va, typesWord);
        var typesPtr = At(va, typesWord + 1);
        var fieldOffCount = At(va, fieldOffIdx);
        var fieldOffPtr = At(va, fieldOffIdx + 1);
        var typeSizeCount = At(va, typeSizeIdx);
        var typeSizePtr = At(va, typeSizeIdx + 1);

        if (typesCount > 2_000_000 || (typesCount > 0 && !Reader.IsMapped(typesPtr))
            || fieldOffCount > 2_000_000 || (fieldOffCount > 0 && !Reader.IsMapped(fieldOffPtr))
            || typeSizeCount > 2_000_000 || (typeSizeCount > 0 && !Reader.IsMapped(typeSizePtr)))
        {
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.AddressUnmapped,
                $"Manual MetadataRegistration VA 0x{va:X} does not point to valid registration tables (types={typesCount}, fieldOffsets={fieldOffCount}, typeSizes={typeSizeCount}).",
                new() { File = Reader.Image.Path, VirtualAddress = va });
            return;
        }

        ParseMetadataRegistration(va);
    }

    private void ApplyManualCodeRegistration(ulong va)
    {
        if (va == 0 || !Reader.IsMapped(va))
        {
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.AddressUnmapped,
                $"Manual CodeRegistration VA 0x{va:X} is unmapped.",
                new() { File = Reader.Image.Path, VirtualAddress = va });
            return;
        }

        if (_md.Version.HasCodegenIndices)
        {
            var (_, _, _, totalWords) = GetPreV242CodeRegLayout(_md.Version);
            var endVa = va + (ulong)(totalWords * Ptr);
            if (endVa < va || !Reader.IsMapped(endVa - 1))
            {
                _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.AddressUnmapped,
                    $"Manual CodeRegistration VA 0x{va:X} is truncated for v{_md.Version}.",
                    new() { File = Reader.Image.Path, VirtualAddress = va });
                return;
            }
            var methodCount = At(va, 0);
            var ptrsVa = At(va, 1);
            if (methodCount > 5_000_000 || (methodCount > 0 && !Reader.IsMapped(ptrsVa))
                || !ParseCodeRegistrationV24(va, methodCount))
            {
                _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.AddressUnmapped,
                    $"Manual CodeRegistration VA 0x{va:X} does not contain a valid v{_md.Version} method pointer table (methodCount={methodCount}).",
                    new() { File = Reader.Image.Path, VirtualAddress = va });
            }
            return;
        }

        var expectedImgCount = (ulong)_md.Images.Length;
        int[] candidateSlots = _md.Version.Major >= 31
            ? [15, 13, 14, 12, 16, 17, 18]
            : _md.Version.IsV24
                ? [14, 15, 13, 12, 16, 17, 18]
                : [13, 15, 14, 12, 16, 17, 18];

        ulong bestArrayVa = 0;
        var bestCount = 0;
        var exactMatch = false;

        foreach (var slot in candidateSlots)
        {
            var countVa = va + (ulong)(slot * Ptr);
            var arrFieldVa = va + (ulong)((slot + 1) * Ptr);
            if (!Reader.IsMapped(countVa) || !Reader.IsMapped(arrFieldVa)) continue;
            var count = At(va, slot);
            var arrayVa = At(va, slot + 1);
            if (count == 0 || count > 100_000 || !Reader.IsMapped(arrayVa)) continue;
            var firstModule = P(arrayVa);
            if (!Reader.IsMapped(firstModule)) continue;
            var name = Reader.ReadCString(P(firstModule));
            if (string.IsNullOrEmpty(name)) continue;

            if (count == expectedImgCount)
            {
                bestArrayVa = arrayVa;
                bestCount = (int)count;
                exactMatch = true;
                break;
            }
            if (!exactMatch && bestArrayVa == 0)
            {
                bestArrayVa = arrayVa;
                bestCount = (int)count;
            }
        }

        if (bestArrayVa == 0)
        {
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.AddressUnmapped,
                $"Manual CodeRegistration VA 0x{va:X} does not contain a valid codeGenModules array.",
                new() { File = Reader.Image.Path, VirtualAddress = va });
            return;
        }

        CodeRegistrationVa = va;
        _codeGenModulesArrayVa = bestArrayVa;
        ParseCodeRegistration(bestArrayVa, bestCount);
    }

    private bool TryLoadFromCache(in CachedRegistration cached)
    {
        if (!Reader.IsMapped(cached.MetadataRegistrationVa) || !Reader.IsMapped(cached.CodeRegistrationVa))
            return false;

        var typeDefCount = (ulong)_md.TypeDefinitions.Length;
        var fieldOffIdx = MetadataFieldOffsetsWordIndex;
        var typeSizeIdx = fieldOffIdx + 2;
        var fieldOffCount = At(cached.MetadataRegistrationVa, fieldOffIdx);
        if ((fieldOffCount != typeDefCount && fieldOffCount != (ulong)_md.Fields.Length)
            || At(cached.MetadataRegistrationVa, typeSizeIdx) != typeDefCount)
            return false;
        var typesWord = _md.Version.HasV108EmbeddedGenerics ? 4 : 6;
        var typesCount = At(cached.MetadataRegistrationVa, typesWord);
        if (typesCount == 0 || typesCount > 2_000_000 || !Reader.IsMapped(At(cached.MetadataRegistrationVa, typesWord + 1)))
            return false;

        if (_md.Version.HasCodegenIndices)
        {
            var (_, _, attrIndex, _) = GetPreV242CodeRegLayout(_md.Version);
            var methodCount = _md.Methods.Length == 0 ? 0UL : (ulong)(_md.Methods.Max(m => m.MethodIndex) + 1);
            if (methodCount == 0
                || At(cached.CodeRegistrationVa, 0) != methodCount
                || (_md.Version.HasCustomAttributeTables && At(cached.CodeRegistrationVa, attrIndex) != (ulong)_md.AttributeTypeRanges.Length)
                || !Reader.IsMapped(At(cached.CodeRegistrationVa, 1)))
                return false;

            ParseMetadataRegistration(cached.MetadataRegistrationVa);
            if (!ParseCodeRegistrationV24(cached.CodeRegistrationVa, methodCount))
                return false;
        }
        else
        {
            if (cached.CodeGenModulesArrayVa == 0 || !Reader.IsMapped(cached.CodeGenModulesArrayVa))
                return false;
            var firstModule = P(cached.CodeGenModulesArrayVa);
            if (!Reader.IsMapped(firstModule) || Reader.ReadCString(P(firstModule)) is null)
                return false;

            ParseMetadataRegistration(cached.MetadataRegistrationVa);
            CodeRegistrationVa = cached.CodeRegistrationVa;
            _codeGenModulesArrayVa = cached.CodeGenModulesArrayVa;
            ParseCodeRegistration(cached.CodeGenModulesArrayVa, _md.Images.Length);
        }

        MetadataUsages = cached.MetadataUsages;
        EmitMetadataUsagesDiagnostic(cached.MetadataUsages, _md.Version.HasMetadataUsageTables);
        return IsComplete;
    }

    // ------------------------------------------------------------------ type access

    public int TypeCount => TypeVas.Count;

    public bool TryGetType(int typeIndex, out Il2CppTypeRecord type)
    {
        if ((uint)typeIndex >= (uint)TypeVas.Count) { type = default; return false; }
        type = GetTypeAt(TypeVas[typeIndex]);
        return true;
    }

    public Il2CppTypeRecord GetTypeAt(ulong va)
    {
        if (_typeCache.TryGetValue(va, out var t)) return t;
        t = new Il2CppTypeRecord(va, P(va), _md.Version.Major < 29 ? NormalizeTypeBitsV24(Reader.ReadU32(va + (ulong)Ptr)) : Reader.ReadU32(va + (ulong)Ptr));
        _typeCache[va] = t;
        return t;
    }

    public int TypeIndexOfVa(ulong va) => _typeIndexByVa.GetValueOrDefault(va, -1);

    /// <summary>
    /// Mapped address of the metadata blob when the build stores metadata-table pointers in <c>Il2CppType.data</c>
    /// instead of table indices (Unity relocates the loaded metadata), or 0 when the blob keeps plain indices.
    /// </summary>
    public ulong MetadataVa { get; private set; }

    /// <summary>
    /// Detects the relocated-metadata layout from the type definitions themselves: each definition's own
    /// Il2CppType then points at its record, so <c>data - recordOffset - recordSize * index</c> is the same blob
    /// address for every definition. Plain-index builds yield scattered, implausible values and stay at 0.
    /// </summary>
    private void DetectMetadataVa()
    {
        if (!_md.Header.TryGet("typeDefinitions", out var section) || _md.TypeDefinitions.Length == 0) return;
        var recordSize = section.Size / _md.TypeDefinitions.Length;
        if (recordSize <= 0) return;

        var votes = new Dictionary<ulong, int>();
        for (var td = 0; td < _md.TypeDefinitions.Length; td++)
        {
            var byval = _md.TypeDefinitions[td].ByvalTypeIndex;
            if ((uint)byval >= (uint)TypeVas.Count) continue;
            var type = GetTypeAt(TypeVas[byval]);
            if (type.Type is not (Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType)) continue;
            var candidate = type.Data - (ulong)section.Offset - (ulong)((long)recordSize * td);
            if (candidate is < 0x10000 or > 0x0000_7FFF_FFFF_FFFF) continue;
            votes[candidate] = votes.GetValueOrDefault(candidate) + 1;
        }
        if (votes.Count == 0) return;
        var (best, count) = votes.MaxBy(v => v.Value);
        if (count >= 64) MetadataVa = best;
    }

    /// <summary>Table index for a metadata pointer carried in <c>data</c>, or -1 when it is not one.</summary>
    public int IndexOfMetadataPointer(ulong data, string sectionName, int elementCount)
    {
        if (MetadataVa == 0 || elementCount == 0 || data < MetadataVa) return -1;
        if (!_md.Header.TryGet(sectionName, out var section)) return -1;
        var size = section.Size / elementCount;
        if (size <= 0 || data < MetadataVa + (ulong)section.Offset) return -1;
        var index = (data - MetadataVa - (ulong)section.Offset) / (ulong)size;
        return index < (ulong)elementCount ? (int)index : -1;
    }

    /// <summary>The generic parameter index carried by a VAR/MVAR type, or -1 when it cannot be identified.</summary>
    public int GenericParameterIndexOf(in Il2CppTypeRecord type)
    {
        var raw = type.GenericParameterIndex;
        if ((uint)raw < (uint)_md.GenericParameters.Length) return raw;
        return IndexOfMetadataPointer(type.Data, "genericParameters", _md.GenericParameters.Length);
    }

    /// <summary>
    /// Maps each Il2CppTypeDefinition's own Il2CppType back to the definition, by the type's address and — for
    /// CLASS/VALUETYPE — by its <c>data</c> word. Builds that relocate the metadata at load time store the
    /// definition's address in that word instead of its index, so neither form can be assumed.
    /// </summary>
    private void IndexTypeDefinitions()
    {
        for (var td = 0; td < _md.TypeDefinitions.Length; td++)
        {
            var byval = _md.TypeDefinitions[td].ByvalTypeIndex;
            if ((uint)byval >= (uint)TypeVas.Count) continue;
            var va = TypeVas[byval];
            _typeDefByTypeVa[va] = td;
            var record = GetTypeAt(va);
            if (record.Type is Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType)
                _typeDefByTypeData[record.Data] = td;
        }
    }

    /// <summary>The Il2CppTypeDefinition index of a CLASS/VALUETYPE type, or -1 when it cannot be identified.</summary>
    public int TypeDefIndexOf(in Il2CppTypeRecord type)
    {
        if (_typeDefByTypeVa.TryGetValue(type.Va, out var td)) return td;
        if (type.Type is Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType && _typeDefByTypeData.TryGetValue(type.Data, out td))
            return td;
        var relocated = IndexOfMetadataPointer(type.Data, "typeDefinitions", _md.TypeDefinitions.Length);
        if (relocated >= 0) return relocated;
        var index = type.KlassIndex;
        return (uint)index < (uint)_md.TypeDefinitions.Length ? index : -1;
    }

    /// <summary>
    /// Il2CppGenericClass. v27+: { Il2CppType* type; context; cached_class }. Pre-v27: the first field is the generic
    /// TypeDefinitionIndex instead; it is mapped to that definition's byval Il2CppType so callers see one layout.
    /// </summary>
    public Il2CppGenericClassRecord ReadGenericClass(ulong va)
    {
        var first = P(va);
        if (_md.Version.IsPreV27)
        {
            var td = unchecked((int)first);
            first = (uint)td < (uint)_md.TypeDefinitions.Length && (uint)_md.TypeDefinitions[td].ByvalTypeIndex < (uint)TypeVas.Count
                ? TypeVas[_md.TypeDefinitions[td].ByvalTypeIndex] : 0;
        }
        return new(va, first, At(va, 1), At(va, 2));
    }

    public Il2CppGenericInstRecord ReadGenericInst(ulong va)
    {
        var argc = P(va);
        var argv = At(va, 1);
        if (argc > 64) return new(va, []);
        var list = new ulong[argc];
        for (var i = 0; i < (int)argc; i++) list[i] = At(argv, i);
        return new(va, list);
    }

    public Il2CppArrayTypeRecord ReadArrayType(ulong va) => new(va, P(va), Reader.Slice(va + (ulong)Ptr, 1) is { Length: 1 } r ? r[0] : (byte)1);

    /// <summary>Field offset of field <paramref name="fieldOrdinal"/> (0-based within its type), or -1.</summary>
    public int GetFieldOffset(int typeDefIndex, int fieldOrdinal)
    {
        if (!FieldOffsetsArePointers)
        {
            if ((uint)typeDefIndex >= (uint)_md.TypeDefinitions.Length) return -1;
            var fieldIndex = _md.TypeDefinitions[typeDefIndex].FieldStart + fieldOrdinal;
            return (uint)fieldIndex < (uint)_flatFieldOffsets.Length ? _flatFieldOffsets[fieldIndex] : -1;
        }
        if ((uint)typeDefIndex >= (uint)FieldOffsetTableVas.Count) return -1;
        var table = FieldOffsetTableVas[typeDefIndex];
        return table == 0 ? -1 : Reader.ReadI32(table + (ulong)fieldOrdinal * 4);
    }

    /// <summary>Resolves a v16 encoded method reference index (<c>MetadataCache::GetMethodInfoFromIndex</c>).</summary>
    public bool TryResolveV16EncodedMethodIndex(uint encodedIndex, out MetadataUsageKind kind, out int targetIndex)
    {
        var decoded = (int)(encodedIndex & 0x7FFFFFFFu);
        if (decoded <= 0 || decoded >= MethodReferences.Length)
        {
            kind = MetadataUsageKind.Invalid;
            targetIndex = -1;
            return false;
        }
        targetIndex = MethodReferences[decoded];
        var isGeneric = (encodedIndex & 0x80000000u) != 0;
        kind = isGeneric ? MetadataUsageKind.MethodRef : MetadataUsageKind.MethodDef;
        return isGeneric ? (uint)targetIndex < (uint)MethodSpecs.Count : (uint)targetIndex < (uint)_md.Methods.Length;
    }

    // ------------------------------------------------------------------ locating

    private int MetadataFieldOffsetsWordIndex =>
        _md.Version.HasV108EmbeddedGenerics ? 6
        : _md.Version.HasMethodReferencesInMetadataReg ? 12
        : 10;

    private void LocateMetadataRegistration()
    {
        var typeDefCount = (ulong)_md.TypeDefinitions.Length;
        if (typeDefCount == 0)
        {
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationNotFound,
                "Metadata contains no type definitions; skipping MetadataRegistration scan.", new() { File = Reader.Image.Path });
            return;
        }
        var candidates = new List<ulong>();
        foreach (var (start, end, _) in Reader.DataRanges())
        {
            var aligned = AlignUp(start);
            if (aligned >= end) continue;
            if (Ptr == 8) ScanMetadataCandidates(Words64(aligned, end), aligned, typeDefCount, candidates);
            else ScanMetadataCandidates(Words32(aligned, end), aligned, (uint)typeDefCount, candidates);
        }

        if (candidates.Count == 0)
        {
            if (TryLocatePermutedMetadataRegistration())
                return;
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationNotFound,
                "Il2CppMetadataRegistration not found; type signatures and field offsets are unavailable.", new() { File = Reader.Image.Path });
            return;
        }
        if (candidates.Count > 1)
            _sink.Warn(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationAmbiguous,
                $"{candidates.Count} MetadataRegistration candidates; using the first at 0x{candidates[0]:X}.", new() { VirtualAddress = candidates[0] });

        ParseMetadataRegistration(candidates[0]);
    }

    private void ScanMetadataCandidates<TWord>(ReadOnlySpan<TWord> words, ulong start, TWord target, List<ulong> candidates)
        where TWord : unmanaged, IEquatable<TWord>
    {
        var typeDefCount = WordToU64(target);
        var fieldOffIdx = MetadataFieldOffsetsWordIndex;
        var typeSizeIdx = fieldOffIdx + 2;
        var fieldsCount = (ulong)_md.Fields.Length;

        var pos = 0;
        while (pos < words.Length - 2)
        {
            var hit = words[pos..].IndexOf(target);
            if (hit < 0) break;
            var i = pos + hit; // candidate index for typeDefinitionsSizesCount (word typeSizeIdx)
            pos = i + 1;
            if (i < typeSizeIdx || i + 1 >= words.Length) continue;

            var typeSizesPtr = WordToU64(words[i + 1]);
            if (typeDefCount > 0 && !Reader.IsMapped(typeSizesPtr)) continue;

            var fieldOffCount = WordToU64(words[i - 2]);
            var fieldOffPtr = WordToU64(words[i - 1]);
            if (fieldOffCount != typeDefCount && (_md.Version.Major > 21 || fieldOffCount != fieldsCount)) continue;
            if (fieldOffCount > 0 && !Reader.IsMapped(fieldOffPtr)) continue;

            var baseIdx = i - typeSizeIdx;
            var typesWord = _md.Version.HasV108EmbeddedGenerics ? 4 : 6;
            var typesCount = WordToU64(words[baseIdx + typesWord]);
            var typesPtr = WordToU64(words[baseIdx + typesWord + 1]);
            if (typesCount == 0 || typesCount > 2_000_000 || !Reader.IsMapped(typesPtr)) continue;

            var gInstCount = WordToU64(words[baseIdx + 2]);
            if (gInstCount > 1_000_000) continue;
            if (!_md.Version.HasV108EmbeddedGenerics)
            {
                var gmCount = WordToU64(words[baseIdx + 4]);
                var mSpecCount = WordToU64(words[baseIdx + 8]);
                if (gmCount > 2_000_000 || mSpecCount > 2_000_000) continue;
            }
            if (!Reader.IsMapped(P(typesPtr))) continue;

            candidates.Add(start + (ulong)(baseIdx * Ptr));
        }
    }

    private void ParseMetadataRegistration(ulong va)
    {
        MetadataRegistrationVa = va;
        ulong F(int i) => At(va, i);

        var fieldOffIdx = MetadataFieldOffsetsWordIndex;
        var typeSizeIdx = fieldOffIdx + 2;

        GenericInstVas = ReadPointerArray(F(3), (int)Math.Min(F(2), 1_000_000));
        if (_md.Version.HasV108EmbeddedGenerics)
        {
            GenericMethodTable = _md.EmbeddedGenericMethodTable;
            TypeVas = ReadPointerArray(F(5), (int)Math.Min(F(4), 2_000_000));
            MethodSpecs = _md.EmbeddedMethodSpecs;
            MethodReferences = [];
        }
        else
        {
            // Il2CppGenericMethodIndices: {gmIdx, methodIdx, invokerIdx} in pre-v27 (v16-v24.4), + adjustorThunkIndex from 24.5/27.1.
            var gmCount = (int)Math.Min(F(4), 2_000_000);
            var gmVa = F(5);
            var mspecCount = (int)Math.Min(F(8), 2_000_000);
            var gmStride = DetermineGenericMethodStride(gmVa, gmCount, mspecCount);
            GenericMethodTable = ReadArray(gmVa, gmCount, gmStride,
                s => new Il2CppGenericMethodFunction(BitConverter.ToInt32(s), BitConverter.ToInt32(s[4..]), BitConverter.ToInt32(s[8..]), s.Length >= 16 ? BitConverter.ToInt32(s[12..]) : -1));
            TypeVas = ReadPointerArray(F(7), (int)Math.Min(F(6), 2_000_000));
            MethodSpecs = ReadArray(F(9), mspecCount, 12,
                s => new Il2CppMethodSpecRecord(BitConverter.ToInt32(s), BitConverter.ToInt32(s[4..]), BitConverter.ToInt32(s[8..])));
            MethodReferences = _md.Version.HasMethodReferencesInMetadataReg
                ? ReadInt32Array(F(11), (int)Math.Min(F(10), 2_000_000))
                : [];
        }

        var fieldOffCount = (int)Math.Min(F(fieldOffIdx), 2_000_000);
        var fieldOffVa = F(fieldOffIdx + 1);
        FieldOffsetsArePointers = DetermineFieldOffsetsArePointers(fieldOffCount, fieldOffVa);
        if (FieldOffsetsArePointers)
        {
            FieldOffsetTableVas = ReadPointerArray(fieldOffVa, fieldOffCount);
            _flatFieldOffsets = [];
        }
        else
        {
            FieldOffsetTableVas = [];
            _flatFieldOffsets = ReadInt32Array(fieldOffVa, fieldOffCount);
        }

        var typeSizeCount = (int)Math.Min(F(typeSizeIdx), 2_000_000);
        var typeSizeVa = F(typeSizeIdx + 1);
        TypeSizesArePointers = DetermineTypeSizesArePointers(typeSizeCount, typeSizeVa);
        if (TypeSizesArePointers)
        {
            TypeSizeTableVas = ReadPointerArray(typeSizeVa, typeSizeCount);
            _flatTypeInstanceSizes = [];
        }
        else
        {
            TypeSizeTableVas = [];
            _flatTypeInstanceSizes = ReadArray(typeSizeVa, typeSizeCount, 16, s => BitConverter.ToInt32(s));
        }
        for (var i = 0; i < TypeVas.Count; i++) _typeIndexByVa.TryAdd(TypeVas[i], i);
        DetectMetadataVa();
        IndexTypeDefinitions();

        _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationFound,
            $"MetadataRegistration at RVA 0x{va - Reader.ImageBase:X}: {TypeVas.Count:N0} types, {GenericInstVas.Count:N0} generic insts, " +
            $"{MethodSpecs.Count:N0} method specs, {GenericMethodTable.Count:N0} generic method functions.",
            new() { Rva = va - Reader.ImageBase, VirtualAddress = va });
    }

    private bool DetermineTypeSizesArePointers(int count, ulong va)
    {
        if (_md.Version.Major >= 22) return true;
        if (_md.Version.Major <= 20) return false;
        if (count <= 0 || !Reader.IsMapped(va)) return true;

        var sample = ReadPointerArray(va, Math.Min(count, 64));
        var nonZero = 0;
        foreach (var entry in sample)
        {
            if (entry == 0) continue;
            nonZero++;
            if (!Reader.IsMapped(entry)) return false;
        }
        return nonZero > 0;
    }

    private bool DetermineFieldOffsetsArePointers(int count, ulong va)
    {
        if (_md.Version.Major >= 22) return true;
        if (_md.Version.Major <= 20) return false;
        // v21 transitioned between flat int32_t[] (fieldOffsetsCount == Fields.Length) and pointer tables.
        if (count == _md.Fields.Length && count != _md.TypeDefinitions.Length) return false;
        if (count <= 0 || !Reader.IsMapped(va)) return true;

        var sample = ReadPointerArray(va, Math.Min(count, 64));
        var nonZero = 0;
        foreach (var entry in sample)
        {
            if (entry == 0) continue;
            nonZero++;
            if (!Reader.IsMapped(entry)) return false;
        }
        return nonZero > 0 || count == _md.TypeDefinitions.Length;
    }

    private int[] ReadInt32Array(ulong va, int count)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return [];
        var span = Reader.Slice(va, count * 4);
        return span.Length < count * 4 ? [] : MemoryMarshal.Cast<byte, int>(span).ToArray();
    }

    private int DetermineGenericMethodStride(ulong gmVa, int gmCount, int methodSpecCount)
    {
        var defaultStride = _md.Version.IsPreV27 ? 12 : 16;
        if (gmCount <= 0 || methodSpecCount <= 0 || !Reader.IsMapped(gmVa)) return defaultStride;
        if (_md.Version.Major is not (24 or 27)) return defaultStride;

        bool MatchesStride(int stride)
        {
            var sample = Math.Min(gmCount, 16);
            var span = Reader.Slice(gmVa, sample * stride);
            if (span.Length < sample * stride) return false;
            for (var i = 0; i < sample; i++)
            {
                var s = span.Slice(i * stride, stride);
                var gmIdx = BitConverter.ToInt32(s);
                var methodIdx = BitConverter.ToInt32(s[4..]);
                var invIdx = BitConverter.ToInt32(s[8..]);
                if ((uint)gmIdx >= (uint)methodSpecCount || methodIdx < -1 || methodIdx >= 2_000_000 || invIdx < -1 || invIdx >= 2_000_000)
                    return false;
            }
            return true;
        }

        if (MatchesStride(defaultStride)) return defaultStride;
        var alt = defaultStride == 12 ? 16 : 12;
        return MatchesStride(alt) ? alt : defaultStride;
    }

    private void LocateCodeRegistration()
    {
        if (_md.Version.HasCodegenIndices)
        {
            if (!LocateCodeRegistrationV24() && !TryLocatePermutedCodeRegistration())
                _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationNotFound,
                    $"Il2CppCodeRegistration (v{_md.Version} layout) not found; method addresses are unavailable.", new() { File = Reader.Image.Path });
            return;
        }
        var imageCount = (ulong)_md.Images.Length;
        if (imageCount == 0)
        {
            _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationNotFound,
                "Metadata contains no images; skipping CodeRegistration scan.", new() { File = Reader.Image.Path });
            return;
        }
        var imageNames = _md.Images.Select(i => _md.GetString(i.NameIndex)).ToHashSet(StringComparer.Ordinal);
        foreach (var (start, end, _) in Reader.DataRanges())
        {
            var aligned = AlignUp(start);
            if (aligned >= end) continue;
            var found = Ptr == 8
                ? TryFindCodeRegistration(Words64(aligned, end), aligned, imageCount, imageNames, out var fieldVa, out var arrayVa, out var fieldIndex)
                : TryFindCodeRegistration(Words32(aligned, end), aligned, (uint)imageCount, imageNames, out fieldVa, out arrayVa, out fieldIndex);
            if (!found) continue;

            CodeRegistrationVa = fieldVa - (ulong)(fieldIndex * Ptr);
            _codeGenModulesArrayVa = arrayVa;
            ParseCodeRegistration(arrayVa, (int)imageCount);
            return;
        }
        if (TryLocatePermutedCodeRegistration())
            return;
        _sink.Error(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationNotFound,
            "Il2CppCodeRegistration not found; method addresses are unavailable.", new() { File = Reader.Image.Path });
    }

    private bool TryFindCodeRegistration<TWord>(
        ReadOnlySpan<TWord> words, ulong start, TWord target, HashSet<string> imageNames, out ulong fieldVa, out ulong arrayVa, out int fieldIndex)
        where TWord : unmanaged, IEquatable<TWord>
    {
        var pos = 0;
        while (pos < words.Length - 2)
        {
            var hit = words[pos..].IndexOf(target);
            if (hit < 0) break;
            var i = pos + hit;
            pos = i + 1;
            if (i + 1 >= words.Length) break;
            var arr = WordToU64(words[i + 1]);
            if (!Reader.IsMapped(arr)) continue;
            var firstModule = P(arr);
            if (!Reader.IsMapped(firstModule)) continue;
            var name = Reader.ReadCString(P(firstModule));
            if (name is null || !imageNames.Contains(name)) continue;

            var candFieldVa = start + (ulong)(i * Ptr);
            int[] slotOrder = _md.Version.Major >= 31
                ? [15, 13]
                : _md.Version.IsV24
                    ? [PickV24CodeRegFieldIndex(candFieldVa)]
                    : [13, 15];
            foreach (var candidateIdx in slotOrder)
            {
                if (i < candidateIdx) continue;
                var candCr = candFieldVa - (ulong)(candidateIdx * Ptr);
                if (!MatchesStandardCodeRegLayout(candCr)) continue;
                fieldVa = candFieldVa;
                arrayVa = arr;
                fieldIndex = candidateIdx;
                return true;
            }
        }
        fieldVa = 0;
        arrayVa = 0;
        fieldIndex = 0;
        return false;
    }

    private bool MatchesStandardCodeRegLayout(ulong candCr)
    {
        if (!Reader.IsMapped(candCr)) return false;
        var gmpCount = At(candCr, 2);
        var gmpVa = At(candCr, 3);
        if (gmpCount >= 5_000_000) return false;
        if (gmpCount > 0 && !Reader.IsMapped(gmpVa)) return false;
        if (GenericMethodTable.Count > 0)
        {
            var maxIdx = GenericMethodTable.Where(g => g.MethodIndex >= 0).Select(g => g.MethodIndex).DefaultIfEmpty(-1).Max();
            if (maxIdx >= 0 && ((long)gmpCount <= maxIdx || !Reader.IsMapped(gmpVa)))
                return false;
        }
        return true;
    }

    private int PickV24CodeRegFieldIndex(ulong fieldVa)
    {
        var cr14 = fieldVa - (ulong)(14 * Ptr);
        var cr15 = fieldVa - (ulong)(15 * Ptr);
        var valid15 = IsValidGmpLayout(cr15);
        var valid14 = IsValidGmpLayout(cr14);
        if (valid15 && !valid14) return 15;
        if (valid14 && !valid15) return 14;
        return _md.Version.Minor >= 3 ? 15 : 14;
    }

    private bool IsValidGmpLayout(ulong cr)
    {
        var cnt = At(cr, 2);
        var ptr = At(cr, 3);
        if (cnt == 0 || cnt >= 5_000_000 || !Reader.IsMapped(ptr)) return false;
        var need = cnt * (ulong)Ptr;
        return need <= int.MaxValue && Reader.Slice(ptr, (int)need).Length == (int)need;
    }

    private void ParseCodeRegistration(ulong modulesArrayVa, int count)
    {
        var cr = CodeRegistrationVa;
        var gmpCount = At(cr, 2);
        var gmpVa = gmpCount < 5_000_000 ? At(cr, 3) : 0UL;
        ParseCodeGenModulesCore(modulesArrayVa, count, gmpVa, gmpCount < 5_000_000 ? (int)gmpCount : 0);
    }

    private void ParseCodeGenModulesCore(ulong modulesArrayVa, int count, ulong gmpVa, int gmpCount)
    {
        var cr = CodeRegistrationVa;
        var modules = new List<CodeGenModuleRecord>(count);
        for (var i = 0; i < count; i++)
        {
            var m = At(modulesArrayVa, i);
            var name = Reader.ReadCString(P(m)) ?? $"<module-{i}>";
            var ptrCount = Reader.ReadU32(m + (ulong)Ptr);   // uint32_t methodPointerCount (padded on 64-bit)
            var ptrs = CodePointers(ReadPointerArray(At(m, 2), (int)Math.Min(ptrCount, 1_000_000)));
            modules.Add(new CodeGenModuleRecord(m, name, ptrs));
            ReadModuleRgctx(m, name);
        }
        CodeGenModules = modules;

        if (gmpVa != 0 && gmpCount > 0 && gmpCount < 5_000_000)
            GenericMethodPointers = CodePointers(ReadPointerArray(gmpVa, gmpCount));

        _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.RegistrationFound,
            $"CodeRegistration at RVA 0x{cr - Reader.ImageBase:X}: {modules.Count} code gen modules, " +
            $"{modules.Sum(m => m.MethodPointers.Count):N0} method pointers, {GenericMethodPointers.Count:N0} generic method pointers.",
            new() { Rva = cr - Reader.ImageBase, VirtualAddress = cr });
    }

    private void ReadModuleRgctx(ulong moduleVa, string moduleName)
    {
        if (_md.Version.Major < 24 || _md.Version.HasCodegenIndices || _md.Version.HasV108EmbeddedGenerics) return;
        ulong rangesOff = Ptr == 8 ? 0x40UL : 0x20UL;
        ulong rangesPtrOff = Ptr == 8 ? 0x48UL : 0x24UL;
        ulong valuesOff = Ptr == 8 ? 0x50UL : 0x28UL;
        ulong valuesPtrOff = Ptr == 8 ? 0x58UL : 0x2CUL;

        var rangesCount = Reader.ReadU32(moduleVa + rangesOff);
        var rangesVa = P(moduleVa + rangesPtrOff);
        var valuesCount = Reader.ReadU32(moduleVa + valuesOff);
        var valuesVa = P(moduleVa + valuesPtrOff);
        if (rangesCount == 0 || rangesCount >= 200_000 || valuesCount == 0 || valuesCount >= 2_000_000) return;
        if (!Reader.IsMapped(rangesVa) || !Reader.IsMapped(valuesVa)) return;

        var pointerValues = _md.Version.Major > 27 || (_md.Version.Major == 27 && _md.Version.Minor >= 2);
        var entryStride = pointerValues ? Ptr * 2 : 8;
        var valSpan = Reader.Slice(valuesVa, (int)valuesCount * entryStride);
        if (valSpan.Length < (int)valuesCount * entryStride) return;

        var entries = new Il2CppRgctxEntry[valuesCount];
        for (var i = 0; i < (int)valuesCount; i++)
        {
            var entryVa = valuesVa + (ulong)(i * entryStride);
            var kind = (Il2CppRgctxDataType)Reader.ReadI32(entryVa);
            int idx;
            if (pointerValues)
            {
                var dataPtr = P(entryVa + (ulong)Ptr);
                idx = kind != Il2CppRgctxDataType.Invalid && Reader.IsMapped(dataPtr) ? Reader.ReadI32(dataPtr) : -1;
            }
            else
            {
                idx = Reader.ReadI32(entryVa + 4);
            }
            entries[i] = new Il2CppRgctxEntry(kind, idx);
        }

        var rangeSpan = Reader.Slice(rangesVa, (int)rangesCount * 12);
        if (rangeSpan.Length < (int)rangesCount * 12) return;
        for (var i = 0; i < (int)rangesCount; i++)
        {
            var rVa = rangesVa + (ulong)(i * 12);
            var token = Reader.ReadU32(rVa);
            var start = Reader.ReadI32(rVa + 4);
            var len = Reader.ReadI32(rVa + 8);
            if (start >= 0 && len > 0 && start + len <= entries.Length)
                _rgctxByModuleToken[(moduleName, token)] = entries[start..(start + len)];
        }
    }

    /// <summary>
    /// v27+ runtime-metadata globals (TypeInfo / RuntimeMethod / string literal vars) are emitted into writable data
    /// holding an encoded token until il2cpp_codegen_initialize_runtime_metadata resolves them. Scanning .data for
    /// that encoding recovers the VA → metadata mapping the lifter uses to resolve RIP-relative loads.
    /// </summary>
    private void ScanMetadataUsages()
    {
        if (_md.Version.HasMetadataUsageTables)
        {
            var v24Map = ReadMetadataUsagesV24();
            MetadataUsages = v24Map;
            EmitMetadataUsagesDiagnostic(v24Map, fromV24Table: true);
            return;
        }
        if (_md.Version.Major < 19)
        {
            MetadataUsages = new Dictionary<ulong, MetadataUsage>();
            EmitMetadataUsagesDiagnostic(MetadataUsages, fromV24Table: false);
            return;
        }
        var map = new Dictionary<ulong, MetadataUsage>();
        var limits = new int[8];
        limits[(int)MetadataUsageKind.TypeInfo] = TypeVas.Count;
        limits[(int)MetadataUsageKind.Il2CppType] = TypeVas.Count;
        limits[(int)MetadataUsageKind.MethodDef] = _md.Methods.Length;
        limits[(int)MetadataUsageKind.FieldInfo] = _md.FieldRefs.Length;
        limits[(int)MetadataUsageKind.StringLiteral] = _md.StringLiterals.Length;
        limits[(int)MetadataUsageKind.MethodRef] = MethodSpecs.Count;
        limits[(int)MetadataUsageKind.FieldRva] = _md.FieldRefs.Length;

        foreach (var (start, end, writable) in Reader.DataRanges())
        {
            if (!writable) continue;
            var aligned = AlignUp(start);
            if (aligned >= end) continue;
            if (Ptr == 8) ScanUsageWords(Words64(aligned, end), aligned, limits, map);
            else ScanUsageWords(Words32(aligned, end), aligned, limits, map);
        }
        MetadataUsages = map;
        EmitMetadataUsagesDiagnostic(map, fromV24Table: false);
    }

    private void ScanUsageWords<TWord>(ReadOnlySpan<TWord> words, ulong start, int[] limits, Dictionary<ulong, MetadataUsage> map)
        where TWord : unmanaged
    {
        var v108 = _md.Version.HasV108EmbeddedGenerics;
        for (var i = 0; i < words.Length; i++)
        {
            var v = WordToU64(words[i]);
            if ((v & 1) == 0 || v > uint.MaxValue) continue;
            var rawKind = (int)((v >> 29) & 7);
            if (rawKind == 0) continue;
            var kind = v108
                ? rawKind switch
                {
                    1 => MetadataUsageKind.TypeInfo,
                    2 => MetadataUsageKind.MethodDef,
                    3 => MetadataUsageKind.FieldInfo,
                    4 => MetadataUsageKind.StringLiteral,
                    5 => MetadataUsageKind.MethodRef,
                    6 => MetadataUsageKind.FieldRva,
                    _ => MetadataUsageKind.Invalid,
                }
                : (MetadataUsageKind)rawKind;
            if (kind == MetadataUsageKind.Invalid) continue;
            var index = (int)((v & 0x1FFFFFFE) >> 1);
            if (index >= limits[(int)kind]) continue;
            var va = start + (ulong)(i * Ptr);
            map[va] = new MetadataUsage(va, kind, index);
        }
    }

    private void EmitMetadataUsagesDiagnostic(IReadOnlyDictionary<ulong, MetadataUsage> map, bool fromV24Table)
    {
        if (fromV24Table)
        {
            _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.MetadataUsagesScanned,
                $"{map.Count:N0} runtime metadata globals recovered from v24 metadataUsages " +
                $"({map.Values.Count(u => u.Kind == MetadataUsageKind.StringLiteral):N0} string literals, {map.Values.Count(u => u.Kind == MetadataUsageKind.TypeInfo):N0} TypeInfo).");
            return;
        }
        _sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.MetadataUsagesScanned,
            $"{map.Count:N0} runtime metadata globals recovered ({map.Values.Count(u => u.Kind == MetadataUsageKind.StringLiteral):N0} string literals, " +
            $"{map.Values.Count(u => u.Kind == MetadataUsageKind.TypeInfo):N0} TypeInfo, {map.Values.Count(u => u.Kind is MetadataUsageKind.MethodDef or MetadataUsageKind.MethodRef):N0} methods).");
    }

    // ------------------------------------------------------------------ helpers

    private ulong[] ReadPointerArray(ulong va, int count)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return [];
        var span = Reader.Slice(va, count * Ptr);
        if (span.Length < count * Ptr) return [];
        if (Ptr == 8) return MemoryMarshal.Cast<byte, ulong>(span).ToArray();
        var narrow = MemoryMarshal.Cast<byte, uint>(span);
        var wide = new ulong[count];
        for (var i = 0; i < count; i++) wide[i] = narrow[i];
        return wide;
    }

    private T[] ReadArray<T>(ulong va, int count, int stride, SpanParser<T> parse)
    {
        if (count <= 0 || !Reader.IsMapped(va)) return [];
        var span = Reader.Slice(va, count * stride);
        if (span.Length < count * stride) return [];
        var result = new T[count];
        for (var i = 0; i < count; i++) result[i] = parse(span.Slice(i * stride, stride));
        return result;
    }

    private delegate T SpanParser<out T>(ReadOnlySpan<byte> s);
}
