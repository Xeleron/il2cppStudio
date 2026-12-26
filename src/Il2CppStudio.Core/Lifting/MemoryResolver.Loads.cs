using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class MemoryResolver
{
    // ------------------------------------------------------------------ loads

    internal bool RecoverStructMemory { get; init; }

    /// <summary>A pointer-sized struct with one reference at offset zero carries that reference in a register.</summary>
    internal FieldExpr? SingleReferenceField(Expr value)
    {
        if (!RecoverStructMemory || value is not (LocalExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
            || value is not { Kind: ValueKind.Struct, Type: TypeDefOrRefSignature { IsValueType: true } type }
            || TypeDefOf(type) is not (>= 0 and var typeDef)
            || _md.TypeDefinitions[typeDef] is not { IsValueType: true, IsEnum: false, GenericContainerIndex: < 0 }
            || _reg.GetValueTypeSize(typeDef) != _ptr)
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        if (needsNaturalLayout || fields.Where(f => !f.IsStatic).ToArray() is not [{ Offset: 0 } field]
            || FieldRef(field, type) is not { } fieldRef)
            return null;

        var fieldType = FieldType(field, type);
        return Expr.KindOf(fieldType) == ValueKind.Ref ? new FieldExpr(value, fieldRef, fieldType) : null;
    }

    /// <summary>
    /// Unboxes an object-typed reference at <see cref="ObjectHeaderSize"/> when a preceding
    /// class-equality trap check proved it holds a boxed instance of <paramref name="typeDefIndex"/>.
    /// </summary>
    internal Expr? TryUnboxLoad(Expr baseExpr, int typeDefIndex, long disp, int size)
    {
        if (disp != ObjectHeaderSize || baseExpr.Kind != ValueKind.Ref
            || baseExpr.Type?.ElementType != ElementType.Object
            || typeDefIndex < 0
            || _stubs.GetTypeDef(typeDefIndex) is not { IsValueType: true } td
            || _stubs.TypeRefFor(_module, typeDefIndex) is not { } typeRef)
            return null;
        if (ValueSize(td.ToTypeSignature(true)) != size) return null;
        return new UnboxExpr(baseExpr, typeRef.ToTypeSignature(isValueType: true));
    }

    /// <summary>
    /// Value loaded from [base + index*scale + disp] with the given access size, or null when unrecognized.
    /// </summary>
    public Expr? Load(Expr baseExpr, Expr? index, int scale, long disp, int size, ValueKind? desiredKind = null)
    {
        if (index is null && TryRebaseFieldAddress(baseExpr, disp, out var rb, out var rd)
            && (!ReferenceEquals(rb, baseExpr) || rd != disp))
            return Load(rb, null, scale, rd, size, desiredKind);
        // Address of a struct lvalue → its field (or a chunk for wide copies).
        if (baseExpr is AddressExpr addr && index is null && disp == 0 && addr.Target.Type is { } att)
        {
            var elem = att is ByReferenceTypeSignature br ? br.BaseType : att;
            var elemTd = TypeDefOf(elem);
            if (size <= Math.Max(4, ValueSize(elem)) && (Expr.KindOf(elem) != ValueKind.Struct || (elemTd >= 0 && _md.TypeDefinitions[elemTd].IsEnum)))
                return att is ByReferenceTypeSignature ? new IndirectExpr(addr, elem) : addr.Target;
        }
        if (baseExpr is AddressExpr { Target: var addrTarget } && TypeDefOf(addrTarget.Type) is var std and >= 0)
        {
            if (index is not null) return null;
            if (TryLoadPackedWordPair(addrTarget, std, disp, size, desiredKind) is { } wordPair) return wordPair;
            var field = StructField(addrTarget, std, disp, desiredSize: size, desiredKind: desiredKind);
            if (field is not null && FitsSingleField(std, disp, size, field))
            {
                if (field.Type is not null && ValueSize(field.Type) > size && Expr.KindOf(field.Type) is ValueKind.I4 or ValueKind.I8)
                {
                    var mask = size == 1 ? 0xFFL : size == 2 ? 0xFFFFL : 0xFFFFFFFFL;
                    return new BinaryExpr(CilOpCodes.And, field, new ConstExpr(mask, ValueKind.I4), ValueKind.I4);
                }
                return field;
            }
            return MakeChunk(addrTarget, addrTarget.Type, (int)disp, size);
        }
        if (baseExpr.Type is ByReferenceTypeSignature brDirect && index is null)
        {
            var elem = brDirect.BaseType;
            if (disp == 0 && (Expr.KindOf(elem) != ValueKind.Struct || IsEnumType(elem)))
            {
                if (size <= Math.Max(4, ValueSize(elem)))
                    return new IndirectExpr(baseExpr, elem);
            }
            if (TypeDefOf(elem) is var btd and >= 0 && Expr.KindOf(elem) == ValueKind.Struct && !IsEnumType(elem))
            {
                var indStruct = new IndirectStructExpr(elem, baseExpr);
                if (TryLoadPackedWordPair(indStruct, btd, disp, size, desiredKind) is { } wordPair) return wordPair;
                var field = StructField(indStruct, btd, disp, desiredSize: size, desiredKind: desiredKind);
                if (field is not null && FitsSingleField(btd, disp, size, field)) return field;
                return MakeChunk(indStruct, indStruct.Type, (int)disp, size);
            }
        }
        if (baseExpr is IndirectStructExpr indirect && index is null && TypeDefOf(indirect.Type) is var itd and >= 0)
        {
            if (TryLoadPackedWordPair(indirect, itd, disp, size, desiredKind) is { } wordPair) return wordPair;
            var field = StructField(indirect, itd, disp, desiredSize: size, desiredKind: desiredKind);
            if (field is not null && FitsSingleField(itd, disp, size, field)) return field;
            return MakeChunk(indirect, indirect.Type, (int)disp, size);
        }

        if (baseExpr is MarkerExpr m)
        {
            switch (m.Marker)
            {
                case MarkerKind.MethodInfo when disp == 0 && index is null && size == _ptr
                    && m.Base is MarkerExpr { Marker: MarkerKind.RgctxData }:
                    return new MarkerExpr(MarkerKind.MethodPointer, m.Index, $"*({m.Describe()})", m, m.Usage);
                case MarkerKind.MethodInfo when index is null && size == _ptr && (disp == MethodInfoKlassOffset || (_ptr == 8 && disp is 0x18 or 0x20)):
                {
                    var declTd = m.Usage is { Kind: MetadataUsageKind.MethodRef } mu && (uint)mu.Index < (uint)_reg.MethodSpecs.Count
                        ? _md.Methods[_reg.MethodSpecs[mu.Index].MethodDefinitionIndex].DeclaringType
                        : (uint)m.Index < (uint)_md.Methods.Length ? _md.Methods[m.Index].DeclaringType : -1;
                    return (uint)declTd < (uint)_md.TypeDefinitions.Length
                        ? new MarkerExpr(MarkerKind.TypeInfo, declTd, $"{_names.TypeDefName(declTd, true)}_Class") { Origin = m }
                        : null;
                }
                case MarkerKind.MethodInfo when index is null && size == _ptr && disp == MethodInfoRgctxOffset:
                {
                    // For a MethodRef marker the index addresses the method-spec
                    // table. RGCTX entries are keyed by the definition's token.
                    var methodIndex = m.Usage is { Kind: MetadataUsageKind.MethodRef } spec
                        ? (uint)spec.Index < (uint)_reg.MethodSpecs.Count
                            ? _reg.MethodSpecs[spec.Index].MethodDefinitionIndex : -1
                        : m.Index;
                    return (uint)methodIndex < (uint)_md.Methods.Length
                        ? new MarkerExpr(MarkerKind.RgctxData, methodIndex, $"{m.Describe()}.rgctx_data",
                            baseExpr: m, usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, methodIndex))
                        : null;
                }
                case MarkerKind.TypeInfo when disp == 0 && index is null && size == _ptr:
                    // The TypeInfo runtime-metadata global holds Il2CppClass* itself; [TypeInfo] is the klass pointer.
                    return new MarkerExpr(MarkerKind.Klass, m.Index, $"{_names.TypeDefName(m.Index, true)}->klass", m, m.Usage);
                case MarkerKind.TypeInfo or MarkerKind.Klass:
                    // Class-descriptor places resolve in one table for both
                    // marker spellings (see MemoryResolver.KlassPlace.cs).
                    if (TryLoadKlassPlace(m, index, disp, size) is { } place) return place;
                    break;
                case MarkerKind.RgctxData when index is null && disp >= 0 && disp % _ptr == 0:
                    return size == _ptr ? ResolveRgctxLoad(m, (int)(disp / _ptr)) : null;
                case MarkerKind.StaticFields when index is null:
                {
                    if (m.Index < 0 && disp == 0 && size == _ptr
                        && _typeDefByName.TryGetValue("System.String", out var strTd)
                        && FindStaticField(strTd, 0) is { } emptyField && FieldRef(emptyField) is { } emptyRef)
                        return new StaticFieldExpr(emptyRef, _module.CorLibTypeFactory.String);
                    var ownerSig = StaticOwnerSignature(m);
                    if (TryPlaceTypedLoad(null, m.Index, ownerSig, statics: true, disp, size, desiredKind) is { } placeStatic)
                        return placeStatic;
                    if (FindStaticField(m.Index, disp, ownerSig) is { } sf && FieldRef(sf, ownerSig) is { } sfr)
                    {
                        var ft = FieldType(sf, ownerSig);
                        var se = new StaticFieldExpr(sfr, ft);
                        return size < ValueSize(ft) && Expr.KindOf(ft) == ValueKind.Struct ? StructFieldOrChunk(se, ft, 0, size) : se;
                    }
                    if (FindContainingStatic(m.Index, disp, ownerSig) is { } outer && FieldRef(outer, ownerSig) is { } ofr)
                    {
                        var oft = FieldType(outer, ownerSig);
                        return StructFieldOrChunk(new StaticFieldExpr(ofr, oft), oft, (int)(disp - outer.Offset), size);
                    }
                    return null;
                }
                case MarkerKind.VTableEntry when index is null && disp == 0 && size == _ptr:
                    return m;
                case MarkerKind.VTableEntry when index is null && disp == _ptr && size == _ptr:
                    return new MarkerExpr(MarkerKind.MethodInfo, m.Index, $"{m.Describe()}.method", m.Base, m.Usage);
            }
            Diagnostics.ShapeCounters.Hit(
                $"marker-load-decline:{m.Marker}:disp{(disp is >= 0 and <= 0x400 ? disp.ToString("X") : "other")}:idx{(index is null ? "no" : index.GetType().Name)}:size{size}");
            return null;
        }
        if (baseExpr is NativeExpr ne && ne.Describe().StartsWith("global_", StringComparison.Ordinal)
            && index is null && disp == StaticFieldsOffset && size == _ptr)
        {
            return new MarkerExpr(MarkerKind.StaticFields, -1, $"{ne.Describe()}.static_fields");
        }

        // Bounds-entry length load: [bounds + dimension * entrySize] is
        // GetLength(dimension); the lower-bound lane (+_ptr) declines.
        if (baseExpr is ArrayBoundsExpr bounds && index is null && size == _ptr
            && disp >= 0 && disp % (2 * _ptr) == 0 && disp / (2 * _ptr) < 32)
            return new ArrayDimensionLengthExpr(bounds.Array, (int)(disp / (2 * _ptr)));

        NormalizeArrayPointerExpr(ref baseExpr, ref index, ref scale, ref disp);
        var kind = baseExpr.Kind;
        var type = baseExpr.Type;
        if (kind != ValueKind.Ref || type is null) return null;

        if (disp == 0 && index is null && size == _ptr)
            return new MarkerExpr(MarkerKind.Klass, TypeDefOf(type), $"{baseExpr.Describe()}->klass", baseExpr);

        if (type is SzArrayTypeSignature arr)
        {
            PeelScale(ref index, ref scale);
            if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var innerIdx, Right: ConstExpr { Value: var c } })
            {
                index = innerIdx;
                disp += c * scale;
            }
            if (index is null && disp == ArrayLengthOffset) return new ArrayLengthExpr(baseExpr);
            if (ByteOffsetIndex(arr, index, scale, disp) is { } byteIdx) return new ArrayElementExpr(baseExpr, byteIdx, arr.BaseType);
            int elemSize = ValueSize(arr.BaseType);
            if (index is not null && scale == elemSize && disp >= 0 && (disp - ArrayDataOffset) % elemSize == 0)
                return new ArrayElementExpr(baseExpr, OffsetIndex(index, (disp - ArrayDataOffset) / elemSize), arr.BaseType);
            if (size == 1 && arr.BaseType.ElementType is ElementType.U1 or ElementType.I1
                && index is { Kind: ValueKind.I4 or ValueKind.I8 } && scale > 1 && disp >= ArrayDataOffset)
            {
                var scaledIndex = new BinaryExpr(CilOpCodes.Mul, index, new ConstExpr(scale, index.Kind), index.Kind);
                return new ArrayElementExpr(baseExpr, OffsetIndex(scaledIndex, disp - ArrayDataOffset), arr.BaseType);
            }
            if (index is null && disp >= ArrayDataOffset && (disp - ArrayDataOffset) % elemSize == 0)
                return new ArrayElementExpr(baseExpr, new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4), arr.BaseType);
            if (index is null && disp >= ArrayDataOffset && Expr.KindOf(arr.BaseType) == ValueKind.Struct && TypeDefOf(arr.BaseType) is >= 0)
            {
                var elem = new ArrayElementExpr(baseExpr, new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4), arr.BaseType);
                var fieldOff = (disp - ArrayDataOffset) % elemSize;
                return fieldOff == 0 && size >= elemSize ? elem : StructFieldOrChunk(elem, arr.BaseType, (int)fieldOff, size);
            }
            if (index is not null && scale > 0 && elemSize % scale == 0 && disp >= ArrayDataOffset && Expr.KindOf(arr.BaseType) == ValueKind.Struct && TypeDefOf(arr.BaseType) is var etd and >= 0)
            {
                var elemIdx = OffsetIndex(UnscaleIndex(index, elemSize / scale), (disp - ArrayDataOffset) / elemSize);
                var elem = new ArrayElementExpr(baseExpr, elemIdx, arr.BaseType);
                var fieldOff = (disp - ArrayDataOffset) % elemSize;
                return fieldOff == 0 && size >= elemSize ? elem : StructFieldOrChunk(elem, arr.BaseType, (int)fieldOff, size);
            }
            if (Expr.KindOf(arr.BaseType) == ValueKind.Struct && TypeDefOf(arr.BaseType) >= 0
                && TryAffineElement(index, scale, disp, elemSize, size, out var affineIdx, out var affineOff)
                && affineIdx is not null)
            {
                var elem = new ArrayElementExpr(baseExpr, affineIdx, arr.BaseType);
                return affineOff == 0 && size >= elemSize
                    ? elem
                    : StructFieldOrChunk(elem, arr.BaseType, affineOff, size);
            }
            // Array-element decline ceiling: which side of the element proof
            // failed (element size vs scale, displacement vs data offset,
            // element typedef resolution), by generic shape only.
            Diagnostics.ShapeCounters.Hit(
                $"array-load-decline:elem={SpecialTypeCategory(arr.BaseType)}:elemsize{elemSize}"
                + $":scale{scale}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}"
                + $":idx{(index is null ? "none" : index.GetType().Name + "/" + index.Kind)}"
                + $":etd{(TypeDefOf(arr.BaseType) >= 0 ? "yes" : "no")}");
            if (index is not null)
                Diagnostics.ShapeCounters.Hit(
                    $"array-index-shape:elemsize{elemSize}:scale{scale}"
                    + $":disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}"
                    + $":{IndexShape(index, 0)}");
            if (Diagnostics.ShapeCounters.Enabled
                && Expr.KindOf(arr.BaseType) == ValueKind.Struct
                && TypeDefOf(arr.BaseType) is var elemTd && elemTd >= 0)
            {
                var layout = string.Join(",", FieldsOf(elemTd, arr.BaseType)
                    .Where(f => !f.IsStatic)
                    .Select(f => $"{f.Offset}:{ValueSize(FieldType(f, arr.BaseType))}"
                        + $":{SpecialTypeCategory(FieldType(f, arr.BaseType))}"));
                Diagnostics.ShapeCounters.Hit(
                    $"array-elem-layout:elemsize{elemSize}:scale{scale}:{layout}");
            }
            return null;
        }

        if (type.FullName == "System.Array" && index is null && disp == ArrayLengthOffset && size == 4)
            return new SystemArrayLengthExpr(baseExpr, type);
        if (type is ArrayTypeSignature { Rank: 2 } arr2)
        {
            // [array + boundsOffset] is the bounds pointer; dimension lengths
            // load through it (see ArrayBoundsExpr handling above).
            if (index is null && disp == ArrayLengthOffset - _ptr && size == _ptr)
                return new ArrayBoundsExpr(baseExpr, arr2);
            if (index is null && disp == ArrayLengthOffset) return new ArrayLengthExpr(baseExpr);
            // Inlined rank-2 element load: [array + dataOffset + flat * elemSize]
            // where flat = i * GetLength(1) + j, proven by the multiplier being
            // exactly this array's second-dimension length load. Any other
            // multiplier could name a different element, so it declines.
            var elemSize = ValueSize(arr2.BaseType);
            if (index is not null && scale == elemSize && disp == ArrayDataOffset
                && size == elemSize && TryDecomposeRank2Index(baseExpr, index, out var idx0, out var idx1))
            {
                Diagnostics.ShapeCounters.Hit("array2d-inline-load");
                return new Array2DElementExpr(baseExpr, idx0!, idx1!, arr2.BaseType);
            }
            Diagnostics.ShapeCounters.Hit(
                $"array2d-load-decline:scale{scale}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}"
                + $":size{size}:idx{(index is null ? "none" : IndexShape(index, 0))}");
            return null;
        }

        if (type.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.String)
        {
            if (index is null && disp == StringLengthOffset)
                return new StringLengthExpr(baseExpr);
            // String indexer: 16-bit char load at chars + index*2. The CIL indexer
            // (get_Chars) carries the same null/bounds semantics as the native load
            // sequence's explicit checks, which the branch lifter already recovered.
            if (size == 2 && index is not null && scale == 2 && disp == StringCharsOffset
                && index.Kind is ValueKind.I4 or ValueKind.I8)
                return new StringCharExpr(baseExpr, index);
            if (size == 2 && index is null && disp >= StringCharsOffset && (disp - StringCharsOffset) % 2 == 0)
                return new StringCharExpr(baseExpr, new ConstExpr((disp - StringCharsOffset) / 2, ValueKind.I4));
            if (size == 2 && index is BinaryExpr { Op.Code: CilCode.Add, Left: var charIdx, Right: ConstExpr { Value: var charOff } }
                && scale == 2 && disp == StringCharsOffset && charIdx.Kind is ValueKind.I4 or ValueKind.I8)
                return new StringCharExpr(baseExpr, OffsetIndex(charIdx, charOff));
        }

        var td = TypeDefOf(type);
        if (td >= 0 && index is not null && scale > 0 && IsBoolSelectIndex(index))
        {
            if (FindInstanceField(td, disp, type) is { } f0 && FieldRef(f0, type) is { } fr0
                && FindInstanceField(td, disp + scale, type) is { } f1 && FieldRef(f1, type) is { } fr1)
            {
                var ft0 = FieldType(f0, type);
                var ft1 = FieldType(f1, type);
                if (SignatureComparer.Default.Equals(ft0, ft1) && ValueSize(ft0) == size)
                    return new CondSelectExpr(index, new FieldExpr(baseExpr, fr1, ft1), new FieldExpr(baseExpr, fr0, ft0), ft0);
            }
        }
        if (td < 0 || index is not null) return null;
        if (TryPlaceTypedLoad(baseExpr, td, type, statics: false, disp, size, desiredKind) is { } placeLoad)
            return placeLoad;
        if (desiredKind is { } wanted
            && StructField(baseExpr, td, disp, desiredSize: size, desiredKind: wanted) is { } unionField)
            return unionField;
        if (FindInstanceField(td, disp, type) is { } f && FieldRefForLoadedBase(f, baseExpr.Type) is { } fr)
        {
            var ft = FieldType(f, type);
            var fe = new FieldExpr(baseExpr, fr, ft);
            return size < ValueSize(ft) && Expr.KindOf(ft) == ValueKind.Struct ? StructFieldOrChunk(fe, ft, 0, size) : fe;
        }
        if (FindContainingInstance(td, disp, type) is { } of && FieldRefForLoadedBase(of, type) is { } ofr2)
        {
            var oft = FieldType(of, type);
            return StructFieldOrChunk(new FieldExpr(baseExpr, ofr2, oft), oft, (int)(disp - of.Offset), size);
        }
        return null;
    }

    private Expr StructFieldOrChunk(Expr structValue, TypeSignature structType, int offset, int size)
    {
        var td = TypeDefOf(structType);
        if (TryLoadPackedWordPair(structValue, td, offset, size, null) is { } wordPair) return wordPair;
        if (td >= 0 && StructField(structValue, td, offset, desiredSize: size) is { } f && FitsSingleField(td, offset, size, f)) return f;
        return MakeChunk(structValue, structType, offset, size);
    }

    /// <summary>
    /// Creates a struct chunk with its full-coverage proof attached when one exists:
    /// offset 0 covering at least the whole struct value, or exactly one field (possibly
    /// nested) of the chunk's size. Multi-field exact tiling is classified for the
    /// copy path but carries no single proven value. Anything else is partial/unknown
    /// and must stay residue at typed consumers.
    /// </summary>
    internal StructChunkExpr MakeChunk(Expr source, TypeSignature? structType, int offset, int size)
    {
        var coverage = "unknown";
        Expr? proven = null;
        if (structType is { IsValueType: true } && offset >= 0 && size > 0)
        {
            var td = TypeDefOf(structType);
            if (offset == 0 && size >= ValueSize(structType)
                && source.Type is { } sourceType && SignatureComparer.Default.Equals(sourceType, structType))
            {
                coverage = "whole";
                proven = source;
            }
            else if (td >= 0 && StructField(source, td, offset, desiredSize: size, stopAtExactField: true)
                     is { Type: { } fieldType } field && ValueSize(fieldType) == size)
            {
                coverage = "field";
                proven = field;
            }
            else if (td >= 0)
                coverage = FieldsTileExactly(td, structType, offset, size) ? "fields" : "partial";
        }
        ShapeCounters.Hit($"struct-chunk-create:source={source.GetType().Name}:offset{(offset == 0 ? "0" : "other")}:size{size}:coverage={coverage}");
        var packed = TryBuildPackedChunk(source, structType, offset, size);
        return new StructChunkExpr(source, offset, size)
        {
            ProvenValue = proven,
            PackedValue = packed,
            Coverage = coverage,
        };
    }

    /// <summary>
    /// A sub-register read of a struct chunk held in a register: the low
    /// <paramref name="width"/> bytes of the chunk are exactly one primitive
    /// field of the proven whole struct (the byte test of a nullable's
    /// has-value flag after the value moved through XMM/GPR is the common
    /// shape). The chunk must provably be the whole typed struct value (or
    /// carry a typed struct source), the field must start at the chunk
    /// offset, match the read width exactly, and be the only field of that
    /// width at that offset — a union overlap of the same width declines
    /// instead of guessing which field the source named.
    /// </summary>
    internal Expr? TryReadChunkField(StructChunkExpr chunk, int width)
    {
        if (width < 1 || width > chunk.Size || chunk.Offset < 0) return null;
        var value = chunk.Coverage == "whole" ? chunk.ProvenValue : null;
        value ??= chunk.ProvenValue is null ? chunk.Source : null;
        if (value?.Type is not { IsValueType: true } structType
            || TypeDefOf(structType) is not (var td and >= 0))
            return null;
        FieldExpr? match = null;
        foreach (var f in FieldsOf(td, structType).Where(f => !f.IsStatic))
        {
            if (f.Offset != chunk.Offset) continue;
            var fieldType = FieldType(f, structType);
            if (ValueSize(fieldType) != width
                || Expr.KindOf(fieldType) is not (ValueKind.I4 or ValueKind.I8
                    or ValueKind.R4 or ValueKind.R8))
                continue;
            if (match is not null) return null;
            if (FieldRef(f, structType) is not { } fieldRef) return null;
            match = new FieldExpr(value, fieldRef, fieldType);
        }
        if (match is not null)
            ShapeCounters.Hit($"struct-chunk-field-read:width{width}:offset{(chunk.Offset == 0 ? "0" : "other")}");
        return match;
    }

    /// <summary>Emits a chunk's proven low field into a primitive slot of the
    /// field's exact width (see <see cref="TryReadChunkField"/>).</summary>
    internal bool TryEmitChunkFieldValue(EmitContext ctx, StructChunkExpr chunk, TypeSignature target)
    {
        var width = target.ElementType switch
        {
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I1
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U1 => 1,
            AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Char
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I2
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U2 => 2,
            _ => Expr.KindOf(target) switch
            {
                ValueKind.I4 or ValueKind.R4 => 4,
                ValueKind.I8 or ValueKind.R8 or ValueKind.Native => _ptr,
                _ => 0,
            },
        };
        if (width == 0 || TryReadChunkField(chunk, width) is not { } field)
            return false;
        var targetKind = Expr.KindOf(target);
        var fieldIsFloat = field.Kind is ValueKind.R4 or ValueKind.R8;
        var targetIsFloat = targetKind is ValueKind.R4 or ValueKind.R8;
        if (fieldIsFloat != targetIsFloat)
        {
            // The register held the field's raw bits; a float consumer of an
            // integer field (or the reverse) is a bit move, not a numeric
            // conversion.
            field.Emit(ctx);
            Expr.EmitBitReinterpret(ctx, field.Kind, targetKind);
            return true;
        }
        Expr.EmitAs(ctx, field, target);
        return true;
    }

    /// <summary>
    /// Field-wise packed-bits proof for a chunk of at most eight bytes: every
    /// byte in [offset, offset+size) must be covered exactly once by a scalar
    /// field (integral/enum/bool/char/float, nested structs recursed), with no
    /// padding gap, overlap, edge straddle of a scalar field, reference or
    /// pointer lane, or byte beyond the struct's native size. Anything else
    /// declines with a counted reason and the chunk stays native residue.
    /// </summary>
    internal Expr? TryBuildPackedChunk(Expr source, TypeSignature? structType, int offset, int size)
    {
        string? decline = null;
        Expr? result = null;
        if (size is < 1 or > 8 || offset < 0)
            decline = "size";
        else if (structType is not { IsValueType: true } || source.Type is not { } sourceType
                 || !SignatureComparer.Default.Equals(sourceType, structType))
            decline = "source-type";
        else if (offset + size > ValueSize(structType))
            decline = "beyond-size";
        else if (TypeDefOf(structType) is not (var td and >= 0))
            decline = "unknown-type";
        else
        {
            var lanes = new List<PackedLane>();
            var cursor = offset;
            decline = CollectPackedLanes(source, td, structType, 0, offset, offset + size, offset, lanes, ref cursor, 0);
            if (decline is null && cursor != offset + size) decline = "gap";
            if (decline is null) result = new PackedChunkExpr(lanes, size);
        }
        ShapeCounters.Hit(result is not null
            ? $"struct-chunk-packed:size{size}"
            : $"struct-chunk-packed-decline:{decline}:size{size}");
        return result;
    }

    private string? CollectPackedLanes(
        Expr source, int typeDef, TypeSignature owner, int absoluteBase,
        int rangeStart, int rangeEnd, int chunkStart, List<PackedLane> lanes, ref int cursor, int depth)
    {
        if (depth > 6) return "depth";
        foreach (var f in FieldsOf(typeDef, owner).Where(f => !f.IsStatic).OrderBy(f => f.Offset))
        {
            var fieldType = FieldType(f, owner);
            var fieldSize = Math.Max(1, ValueSize(fieldType));
            var fieldStart = absoluteBase + f.Offset;
            var fieldEnd = fieldStart + fieldSize;
            if (fieldEnd <= rangeStart || fieldStart >= rangeEnd) continue;
            var innerDef = TypeDefOf(fieldType);
            var isNestedStruct = Expr.KindOf(fieldType) == ValueKind.Struct && innerDef >= 0
                && !_md.TypeDefinitions[innerDef].IsEnum;
            if (!isNestedStruct && (fieldStart < rangeStart || fieldEnd > rangeEnd))
                return "straddle";
            if (Math.Max(fieldStart, rangeStart) != cursor)
                return Math.Max(fieldStart, rangeStart) < cursor ? "overlap" : "gap";
            if (StructField(source, typeDef, f.Offset, stopAtExactField: true) is not FieldExpr field
                || field.Type is null || !SignatureComparer.Default.Equals(field.Type, fieldType))
                return "unresolved-field";
            if (isNestedStruct)
            {
                var subStart = Math.Max(fieldStart, rangeStart);
                var subEnd = Math.Min(fieldEnd, rangeEnd);
                var decline = CollectPackedLanes(field, innerDef, fieldType, fieldStart,
                    subStart, subEnd, chunkStart, lanes, ref cursor, depth + 1);
                if (decline is not null) return decline;
                continue;
            }
            if (Expr.KindOf(fieldType) is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8))
                return Expr.KindOf(fieldType) == ValueKind.Ref ? "ref-lane" : "native-lane";
            if (fieldSize > 8) return "lane-size";
            lanes.Add(new PackedLane(fieldStart - chunkStart, fieldSize, field));
            cursor = fieldEnd;
        }
        return null;
    }

    /// <summary>
    /// True when instance fields tile [offset, offset+size) with no field straddling
    /// either edge and no overlap. Padding gaps are allowed (unobservable in managed
    /// form); a straddling field is not, because a field-wise copy would write bytes
    /// outside the native chunk.
    /// </summary>
    internal bool FieldsTileExactly(int typeDef, TypeSignature owner, int offset, int size)
    {
        var end = offset + size;
        var cursor = offset;
        foreach (var f in FieldsOf(typeDef, owner).Where(f => !f.IsStatic).OrderBy(f => f.Offset))
        {
            var fSize = Math.Max(1, ValueSize(FieldType(f, owner)));
            if (f.Offset + fSize <= offset || f.Offset >= end) continue;
            if (f.Offset < offset || f.Offset + fSize > end || f.Offset < cursor) return false;
            cursor = f.Offset + fSize;
        }
        return cursor > offset;
    }

    private BinaryExpr? TryLoadPackedWordPair(Expr instance, int typeDef, long offset, int size, ValueKind? desiredKind)
    {
        if (!RecoverStructMemory || ArgumentLocations.Abi != NativeAbi.Win64 || size != 4
            || desiredKind is not (null or ValueKind.I4) || offset is < 0 or > int.MaxValue - 4
            || instance.Type is not TypeDefOrRefSignature { IsValueType: true } owner
            || (uint)typeDef >= (uint)_md.TypeDefinitions.Length
            || _md.TypeDefinitions[typeDef] is not { IsValueType: true, IsEnum: false, GenericContainerIndex: < 0 })
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        if (needsNaturalLayout
            || UniqueFieldCoveringOffset(fields, owner, offset) is not { } low || low.Offset != offset
            || UniqueFieldCoveringOffset(fields, owner, offset + 2) is not { } high || high.Offset != offset + 2
            || UniqueFieldCoveringOffset(fields, owner, offset + 1) != low
            || UniqueFieldCoveringOffset(fields, owner, offset + 3) != high
            || FieldType(low, owner) is not CorLibTypeSignature { ElementType: ElementType.U2 } lowType
            || FieldType(high, owner) is not CorLibTypeSignature { ElementType: ElementType.U2 } highType
            || FieldRef(low, owner) is not { } lowRef || FieldRef(high, owner) is not { } highRef)
            return null;

        var upperBits = new BinaryExpr(CilOpCodes.Shl, new FieldExpr(instance, highRef, highType), new ConstExpr(16, ValueKind.I4), ValueKind.I4);
        return new BinaryExpr(CilOpCodes.Or, new FieldExpr(instance, lowRef, lowType), upperBits, ValueKind.I4);
    }

    public PackedFloatsExpr? TryLoadFloatPair(Expr baseExpr, long disp)
    {
        if (Load(baseExpr, null, 1, disp, 4) is { Kind: ValueKind.R4 } lo
            && Load(baseExpr, null, 1, disp + 4, 4) is { Kind: ValueKind.R4 } hi)
            return new PackedFloatsExpr(lo, hi, _module.CorLibTypeFactory.Single);
        return null;
    }

    public PackedFloat4Expr? TryLoadFloat4(Expr baseExpr, long disp)
    {
        if (Load(baseExpr, null, 1, disp, 4) is { Kind: ValueKind.R4 } l0
            && Load(baseExpr, null, 1, disp + 4, 4) is { Kind: ValueKind.R4 } l1
            && Load(baseExpr, null, 1, disp + 8, 4) is { Kind: ValueKind.R4 } l2
            && Load(baseExpr, null, 1, disp + 12, 4) is { Kind: ValueKind.R4 } l3)
            return new PackedFloat4Expr(l0, l1, l2, l3, _module.CorLibTypeFactory.Single);
        return null;
    }

    public PackedIntsExpr? TryLoadIntPair(Expr baseExpr, long disp)
    {
        if (Load(baseExpr, null, 1, disp, 4) is { Kind: ValueKind.I4 } lo
            && Load(baseExpr, null, 1, disp + 4, 4) is { Kind: ValueKind.I4 } hi)
            return new PackedIntsExpr(lo, hi);
        return null;
    }

    internal PackedIntsExpr? TryProjectPackedDwordLanes(Expr value)
    {
        var (source, offset) = value switch
        {
            StructChunkExpr { Size: >= 8 } chunk => (chunk.Source, chunk.Offset),
            _ => (value, 0),
        };
        if (!RecoverStructMemory || ArgumentLocations.Abi != NativeAbi.Win64
            || source is not (LocalExpr or ArgExpr)
            || source.Type is not TypeDefOrRefSignature { IsValueType: true } owner
            || TypeDefOf(owner) is not (var typeDef and >= 0)
            || _md.TypeDefinitions[typeDef] is not { IsValueType: true, IsEnum: false, GenericContainerIndex: < 0 }
            || offset < 0 || offset > ValueSize(owner) - 8)
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        if (needsNaturalLayout || ExactLane(offset) is not { } low || ExactLane(offset + 4) is not { } high)
            return null;
        return new PackedIntsExpr(low, high);

        FieldExpr? ExactLane(int start)
        {
            if (UniqueFieldCoveringOffset(fields, owner, start) is not { } field || field.Offset != start
                || FieldType(field, owner) is not CorLibTypeSignature { ElementType: ElementType.I4 or ElementType.U4 } fieldType
                || FieldRef(field, owner) is not { } fieldRef)
                return null;
            for (var byteOffset = start + 1; byteOffset < start + 4; byteOffset++)
                if (UniqueFieldCoveringOffset(fields, owner, byteOffset) != field) return null;
            return new FieldExpr(source, fieldRef, fieldType);
        }
    }

    /// <summary>
    /// A native pointer proven to address an array element of
    /// <paramref name="expectedType"/>: the array reference plus the data
    /// offset plus an affine index term whose coefficient is exactly the
    /// element size (<c>arr + 0x20 + i * sizeof(T)</c>, including strength
    /// reductions such as <c>(i + i * 2) * 4</c> for a 12-byte element).
    /// This is the receiver / by-reference argument form of
    /// <c>arr[i]</c>; anything else (a different constant, a coefficient
    /// that is not the element size, a second unknown term, an element
    /// type mismatch) declines and stays visible residue.
    /// </summary>
    internal AddressExpr? ResolveArrayElementAddress(Expr pointer, TypeSignature expectedType)
    {
        Expr? array = null;
        long constant = 0;
        Expr? indexTerm = null;
        var terms = new List<Expr>();
        void Flatten(Expr e)
        {
            if (e is BinaryExpr { Op.Code: CilCode.Add } add)
            {
                Flatten(add.Left);
                Flatten(add.Right);
            }
            else terms.Add(e);
        }
        Flatten(pointer);
        foreach (var term in terms)
        {
            switch (term)
            {
                case ConstExpr c:
                    constant += c.Value;
                    break;
                case { Type: SzArrayTypeSignature } when array is null
                    && term is not (BinaryExpr or NativeExpr or MarkerExpr):
                    array = term;
                    break;
                default:
                    if (indexTerm is not null) return null;
                    indexTerm = term;
                    break;
            }
        }
        if (array?.Type is not SzArrayTypeSignature arr
            || !SignatureComparer.Default.Equals(arr.BaseType, expectedType))
            return null;
        var elemSize = ValueSize(expectedType);
        if (elemSize <= 0) return null;
        Expr index;
        if (indexTerm is null)
        {
            if (constant != ArrayDataOffset) return null;
            index = new ConstExpr(0, ValueKind.I4);
        }
        else
        {
            if (!TryAffineIndex(indexTerm, out var atom, out var coefficient, out var affineConstant)
                || coefficient != elemSize || constant + affineConstant != ArrayDataOffset)
                return null;
            index = atom;
        }
        return new AddressExpr(new ArrayElementExpr(array, index, arr.BaseType));
    }

    /// <summary>
    /// An index expression as <c>coefficient * atom + constant</c> with a
    /// single integer atom, through additions, subtractions, constant
    /// multiplications, shifts and widening conversions. Two different
    /// atoms or a non-affine operation decline.
    /// </summary>
    private static bool TryAffineIndex(Expr e, out Expr atom, out long coefficient, out long constant)
    {
        atom = null!;
        coefficient = 0;
        constant = 0;
        switch (e)
        {
            case ConvExpr conv when conv.Operand.Kind is ValueKind.I4 or ValueKind.I8:
                return TryAffineIndex(conv.Operand, out atom, out coefficient, out constant);
            case BinaryExpr { Op.Code: CilCode.Add or CilCode.Sub } bin:
            {
                if (!TryAffineIndex(bin.Left, out atom, out coefficient, out constant)) return false;
                var sign = bin.Op.Code == CilCode.Add ? 1 : -1;
                if (bin.Right is ConstExpr rc)
                {
                    constant += sign * rc.Value;
                    return true;
                }
                if (!TryAffineIndex(bin.Right, out var otherAtom, out var otherCoefficient, out var otherConstant)
                    || !RegisterTracker.AreStructurallyEqual(atom, otherAtom))
                    return false;
                coefficient += sign * otherCoefficient;
                constant += sign * otherConstant;
                return true;
            }
            case BinaryExpr { Op.Code: CilCode.Mul } bin:
            {
                var (scaled, factor) = bin.Left is ConstExpr lc ? (bin.Right, lc.Value)
                    : bin.Right is ConstExpr rc ? (bin.Left, rc.Value)
                    : (null, 0L);
                if (scaled is null || !TryAffineIndex(scaled, out atom, out coefficient, out constant))
                    return false;
                coefficient *= factor;
                constant *= factor;
                return true;
            }
            case BinaryExpr { Op.Code: CilCode.Shl, Right: ConstExpr { Value: >= 0 and < 31 } shift } bin:
            {
                if (!TryAffineIndex(bin.Left, out atom, out coefficient, out constant)) return false;
                coefficient <<= (int)shift.Value;
                constant <<= (int)shift.Value;
                return true;
            }
            case ConstExpr:
                atom = null!;
                coefficient = 0;
                constant = 0;
                return false;
            default:
                atom = e;
                coefficient = 1;
                constant = 0;
                return e.Kind is ValueKind.I4 or ValueKind.I8
                    && e is not (BinaryExpr or NativeExpr or MarkerExpr);
        }
    }

    /// <summary>
    /// Decomposes a flattened rank-2 index <c>i * GetLength(1) + j</c> (either
    /// addend order, either multiply order). The multiplier must be exactly
    /// this array's second-dimension length; a constant or foreign multiplier
    /// does not prove which element the flat offset names.
    /// </summary>
    private static bool TryDecomposeRank2Index(Expr array, Expr index, out Expr? idx0, out Expr? idx1)
    {
        idx0 = idx1 = null;
        if (index is not BinaryExpr { Op.Code: CilCode.Add } add) return false;
        foreach (var (mulSide, other) in new[] { (add.Left, add.Right), (add.Right, add.Left) })
        {
            if (mulSide is not BinaryExpr { Op.Code: CilCode.Mul } mul) continue;
            foreach (var (factor, lenSide) in new[] { (mul.Left, mul.Right), (mul.Right, mul.Left) })
            {
                if (lenSide is ArrayDimensionLengthExpr { Dimension: 1 } len
                    && len.Array.DescribeAddress() == array.DescribeAddress()
                    && factor.Kind is ValueKind.I4 or ValueKind.I8
                    && other.Kind is ValueKind.I4 or ValueKind.I8)
                {
                    idx0 = factor;
                    idx1 = other;
                    return true;
                }
            }
        }
        return false;
    }

    private static void NormalizeArrayPointerExpr(ref Expr baseExpr, ref Expr? index, ref int scale, ref long disp)
    {
        if (baseExpr.Type is not SzArrayTypeSignature && scale == 1 && index is { Type: SzArrayTypeSignature })
            (baseExpr, index) = (index, baseExpr);

        if (baseExpr.Type is not SzArrayTypeSignature && index is null
            && baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: var bLeft, Right: var bRight })
        {
            if (bLeft.Type is SzArrayTypeSignature)
            {
                baseExpr = bLeft;
                if (bRight is ConstExpr rc) disp += rc.Value;
                else { index = bRight; scale = 1; }
            }
            else if (bRight.Type is SzArrayTypeSignature)
            {
                baseExpr = bRight;
                if (bLeft is ConstExpr lc) disp += lc.Value;
                else { index = bLeft; scale = 1; }
            }
            else if (bLeft is BinaryExpr { Op.Code: CilCode.Add, Left: var lArr, Right: ConstExpr lOff } && lArr.Type is SzArrayTypeSignature)
            {
                baseExpr = lArr;
                disp += lOff.Value;
                if (bRight is ConstExpr rOff) disp += rOff.Value;
                else { index = bRight; scale = 1; }
            }
            else if (bRight is BinaryExpr { Op.Code: CilCode.Add, Left: var rArr, Right: ConstExpr rOff } && rArr.Type is SzArrayTypeSignature)
            {
                baseExpr = rArr;
                disp += rOff.Value;
                if (bLeft is ConstExpr lOff2) disp += lOff2.Value;
                else { index = bLeft; scale = 1; }
            }
        }
        else if (index is not null && baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: var arrL, Right: ConstExpr arrC } && arrL.Type is SzArrayTypeSignature)
        {
            baseExpr = arrL;
            disp += arrC.Value;
        }
    }

    private ResolvedField? FindContainingInstance(int td, long disp, TypeSignature? owner) =>
        InstanceFields(td, owner).Where(f => !f.IsStatic && disp > f.Offset).Select(f => (f, t: FieldType(f,
            owner is GenericInstanceTypeSignature g && HasConcreteFieldLayout(g) ? owner : null)))
            .Where(x => Expr.KindOf(x.t) == ValueKind.Struct && disp < x.f.Offset + ValueSize(x.t)).Select(x => (ResolvedField?)x.f).FirstOrDefault();

    private static bool IsBoolSelectIndex(Expr e) => e switch
    {
        CompareExpr => true,
        FieldExpr { Type.ElementType: AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean } => true,
        ArgExpr { Type.ElementType: AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean } => true,
        LocalExpr { Type.ElementType: AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean } => true,
        ConvExpr ce => IsBoolSelectIndex(ce.Operand),
        BinaryExpr { Op.Code: CilCode.And or CilCode.Or } b =>
            (IsBoolSelectIndex(b.Left) && (IsBoolSelectIndex(b.Right) || b.Right is ConstExpr { Value: 0 or 1 }))
            || (b.Left is ConstExpr { Value: 0 or 1 } && IsBoolSelectIndex(b.Right)),
        _ => false,
    };

}
