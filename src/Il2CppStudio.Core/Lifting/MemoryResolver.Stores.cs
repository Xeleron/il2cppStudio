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
    /// <summary>
    /// Emits <c>new T { field = value }</c> for a primitive value flowing into
    /// a struct slot, only when T has exactly one instance field at offset 0
    /// covering the whole struct with a primitive type of the value's size.
    /// Every byte of the constructed value is then proven. Anything else
    /// declines without emitting.
    /// </summary>
    internal bool TryEmitSingleFieldStructValue(EmitContext ctx, Expr value, TypeSignature target)
    {
        if (ctx.NewLocal is null || Expr.KindOf(target) != ValueKind.Struct
            || value.Kind is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
            || TypeDefOf(target) is not (var td and >= 0))
            return false;
        var size = ValueSize(target);
        var valueSize = value.Kind is ValueKind.I4 or ValueKind.R4 ? 4 : 8;
        if (IsEnumType(target))
        {
            // Primitive bits into an enum slot are the underlying value:
            // emit the conversion to the underlying type and let the
            // consumer store it as the enum (a cast in source form).
            var enumFields = FieldsOf(td, target).Where(x => !x.IsStatic).ToList();
            var underlying = enumFields is [{ Offset: 0 } enumField] ? FieldType(enumField, target) : null;
            if (underlying is null || ValueSize(underlying) != size
                || value.Kind is ValueKind.R4 or ValueKind.R8 && size != valueSize)
            {
                Diagnostics.ShapeCounters.Hit(
                    $"enum-value-decline:size{size}:value={value.Kind}:fields{Math.Min(FieldsOf(td, target).Count(x => !x.IsStatic), 8)}");
                return false;
            }
            // Place-typed width change: a narrower integer register write
            // zero-extends, a wider one truncates to the underlying width.
            Diagnostics.ShapeCounters.Hit($"enum-value:size{size}:value={value.Kind}");
            if (value.Kind is ValueKind.I4 or ValueKind.I8 && size != valueSize)
                EmitPrimitiveBits(ctx, value, size);
            else
                Expr.EmitAs(ctx, value, underlying);
            return true;
        }
        // Place-typed primitive store into a struct place: integer bits
        // zero-extend (narrow register write) or truncate (wide write) to
        // the struct width; float bits only move at their exact width.
        if (size is < 1 or > 8 || value.Kind is ValueKind.R4 or ValueKind.R8 && size != valueSize)
            return false;
        var temp = ctx.NewLocal(target);
        if (CoveringField(td, target, size) is { } onlyField
            && FieldType(onlyField, target) is var fieldType
            && FieldRef(onlyField, target) is { } fieldRef)
        {
            Diagnostics.ShapeCounters.Hit($"single-field-struct-value:size{size}:value={value.Kind}");
            ctx.IL.Add(CilOpCodes.Ldloca, temp);
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(target));
            ctx.IL.Add(CilOpCodes.Ldloca, temp);
            if (value.Kind is ValueKind.I4 or ValueKind.I8 && size != valueSize
                && Expr.KindOf(fieldType) is ValueKind.I4 or ValueKind.I8)
                EmitPrimitiveBits(ctx, value, size);
            else
                Expr.EmitAs(ctx, value, fieldType);
            ctx.IL.Add(CilOpCodes.Stfld, fieldRef);
            ctx.IL.Add(CilOpCodes.Ldloc, temp);
            return true;
        }
        // Multi-field struct whose scalar fields tile every byte exactly:
        // construct it field-wise from the primitive's packed bits. Any
        // padding gap, overlap, reference lane or straddle declines.
        var lanes = new List<PackedLane>();
        var cursor = 0;
        var decline = CollectPackedLanes(new LocalExpr(temp), td, target, 0, 0, size, 0, lanes, ref cursor, 0);
        if (decline is not null || cursor != size || lanes.Count == 0
            || lanes.Any(l => l.Value is not FieldExpr))
            return false;
        Diagnostics.ShapeCounters.Hit(
            $"packed-struct-value:size{size}:lanes{lanes.Count}:value={value.Kind}");
        var bitsType = size <= 4 ? _module.CorLibTypeFactory.Int32 : _module.CorLibTypeFactory.Int64;
        var bits = ctx.NewLocal(bitsType);
        if (value.Kind is ValueKind.I4 or ValueKind.I8)
            EmitPrimitiveBits(ctx, value, size <= 4 ? 4 : 8);
        else
            Expr.EmitAs(ctx, value, bitsType);
        ctx.IL.Add(CilOpCodes.Stloc, bits);
        ctx.IL.Add(CilOpCodes.Ldloca, temp);
        ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(target));
        foreach (var lane in lanes.OrderBy(l => l.Offset))
        {
            var field = (FieldExpr)lane.Value;
            new AddressExpr(field.Instance).Emit(ctx);
            Expr slice = new LocalExpr(bits);
            if (lane.Offset > 0)
                slice = new BinaryExpr(CilOpCodes.Shr_Un, slice,
                    new ConstExpr(lane.Offset * 8, ValueKind.I4), slice.Kind);
            if (lane.Width < size)
                slice = new BinaryExpr(CilOpCodes.And, slice,
                    new ConstExpr(lane.Width >= 8 ? -1L : (1L << (lane.Width * 8)) - 1, slice.Kind), slice.Kind);
            Expr.EmitAs(ctx, slice, field.Type!);
            ctx.IL.Add(CilOpCodes.Stfld, field.Field);
        }
        ctx.IL.Add(CilOpCodes.Ldloc, temp);
        return true;
    }

    /// <summary>
    /// Emits the sole field of a single-field struct value into a primitive
    /// slot, only when the field at offset 0 covers the whole struct and its
    /// primitive size matches the slot. Declines without emitting otherwise.
    /// </summary>
    internal bool TryEmitStructFieldValue(EmitContext ctx, Expr value, TypeSignature target)
    {
        if (value.Kind != ValueKind.Struct || value.Type is not { } sourceType
            || TypeDefOf(sourceType) is not (var td and >= 0))
            return false;
        var size = ValueSize(sourceType);
        var targetSize = Expr.KindOf(target) switch
        {
            ValueKind.I4 or ValueKind.R4 => 4,
            ValueKind.I8 or ValueKind.R8 or ValueKind.Native => _ptr,
            _ => 0,
        };
        if (targetSize == 0 || size is < 1 or > 16) return false;
        // Place-typed primitive load from a struct place: a wider slot
        // zero-extends the struct's bytes (narrow register write), a
        // narrower slot reads exactly the low bytes. Bytes beyond the
        // struct are never invented and bytes inside it are never dropped
        // silently: the read width is min(struct, slot).
        var readSize = Math.Min(size, targetSize);
        if (IsEnumType(sourceType))
        {
            if (size is not (1 or 2 or 4 or 8)) return false;
            Diagnostics.ShapeCounters.Hit($"enum-field-value:size{size}:target={Expr.KindOf(target)}");
            value.Emit(ctx);
            var targetKind = Expr.KindOf(target);
            if (targetKind is ValueKind.R4 or ValueKind.R8)
            {
                if (targetSize == 8 && size <= 4) ctx.IL.Add(CilOpCodes.Conv_U8);
                else if (targetSize == 4 && size == 8) ctx.IL.Add(CilOpCodes.Conv_I4);
                Expr.EmitBitReinterpret(ctx,
                    targetSize == 4 ? ValueKind.I4 : ValueKind.I8, targetKind);
            }
            else if (targetSize == 8 && size <= 4) ctx.IL.Add(CilOpCodes.Conv_I8);
            else if (targetSize == 4 && size == 8) ctx.IL.Add(CilOpCodes.Conv_I4);
            return true;
        }
        if (CoveringField(td, sourceType, readSize, requireAllWithin: false) is { } onlyField
            && FieldRef(onlyField, sourceType) is { } onlyRef)
        {
            var field = new FieldExpr(value, onlyRef, FieldType(onlyField, sourceType));
            Diagnostics.ShapeCounters.Hit($"struct-field-value:size{size}:target={Expr.KindOf(target)}");
            Expr.EmitAs(ctx, field, target);
            return true;
        }
        // Multi-field struct whose scalar fields tile every byte exactly:
        // the primitive slot holds the packed bits, reconstructed field-wise.
        // Any padding gap, overlap, reference lane or straddle declines.
        if (readSize != size && !IsPurePlaceBase(value)) return false;
        var lanes = new List<PackedLane>();
        var cursor = 0;
        var decline = CollectPackedLanes(value, td, sourceType, 0, 0, readSize, 0, lanes, ref cursor, 0);
        if (decline is not null || cursor != readSize || lanes.Count == 0)
        {
            Diagnostics.ShapeCounters.Hit(
                $"struct-packed-value-decline:{decline ?? "cursor"}:size{size}:fields{Math.Min(FieldsOf(td, sourceType).Count(x => !x.IsStatic), 8)}");
            return false;
        }
        Diagnostics.ShapeCounters.Hit(
            $"struct-packed-value:size{size}:lanes{lanes.Count}:target={Expr.KindOf(target)}");
        Expr.EmitAs(ctx, new PackedChunkExpr(lanes, readSize), target);
        return true;
    }

    /// <summary>
    /// The unique primitive field at offset 0 covering exactly
    /// <paramref name="size"/> bytes, or null. Explicit-layout unions carry
    /// narrower lanes over the same bytes; the covering field still sets (or
    /// reads) every byte, so construction through it is exact provided every
    /// other field lies inside the covered range. Two covering fields of the
    /// same width are ambiguous — which one the source named is unknowable —
    /// and decline.
    /// </summary>
    private ResolvedField? CoveringField(int typeDef, TypeSignature ownerType, int size,
        bool requireAllWithin = true)
    {
        ResolvedField? match = null;
        foreach (var f in FieldsOf(typeDef, ownerType).Where(x => !x.IsStatic))
        {
            var fieldType = FieldType(f, ownerType);
            var fieldSize = ValueSize(fieldType);
            if (requireAllWithin && (f.Offset < 0 || f.Offset + fieldSize > size))
                return null;
            if (f.Offset != 0 || fieldSize != size
                || Expr.KindOf(fieldType) is not (ValueKind.I4 or ValueKind.I8
                    or ValueKind.R4 or ValueKind.R8))
                continue;
            if (match is not null) return null;
            match = f;
        }
        return match;
    }

    /// <summary>
    /// Emits an integer value's bits at an exact width: truncation for a
    /// wider register write, zero-extension for a narrower one (a 32-bit
    /// register write clears the upper half). Sign extension would invent
    /// bytes the native store never wrote.
    /// </summary>
    private static void EmitPrimitiveBits(EmitContext ctx, Expr value, int width)
    {
        value.Emit(ctx);
        if (width <= 4 && value.Kind == ValueKind.I8) ctx.IL.Add(CilOpCodes.Conv_I4);
        else if (width == 8 && value.Kind == ValueKind.I4) ctx.IL.Add(CilOpCodes.Conv_U8);
    }

    // ------------------------------------------------------------------ stores

    /// <summary>
    /// Emits a store of <paramref name="value"/> to [base + index*scale + disp]. Returns false when the target
    /// cannot be expressed in CIL (the caller then emits a native fallback statement).
    /// </summary>
    public bool Store(EmitContext ctx, Expr baseExpr, Expr? index, int scale, long disp, int size, Expr value)
    {
        if (value is PackedFloatsExpr packed && size == 8)
            return Store(ctx, baseExpr, index, scale, disp, 4, packed.Lane0)
                && Store(ctx, baseExpr, index, scale, disp + 4, 4, packed.Lane1);
        if (value is PackedFloat4Expr pf4 && size == 16)
            return Store(ctx, baseExpr, index, scale, disp, 4, pf4.Lane0)
                && Store(ctx, baseExpr, index, scale, disp + 4, 4, pf4.Lane1)
                && Store(ctx, baseExpr, index, scale, disp + 8, 4, pf4.Lane2)
                && Store(ctx, baseExpr, index, scale, disp + 12, 4, pf4.Lane3);
        if (value is VectorConstExpr vc && size == 16)
        {
            for (var lane = 0; lane < 4; lane++)
                if (!Store(ctx, baseExpr, index, scale, disp + lane * 4, 4, vc.Lane(lane)))
                    return false;
            return true;
        }
        if (index is null && TryRebaseFieldAddress(baseExpr, disp, out var rb, out var rd)
            && (!ReferenceEquals(rb, baseExpr) || rd != disp))
            return Store(ctx, rb, null, scale, rd, size, value);
        var il = ctx.IL;
        if (RecoverStructMemory && baseExpr is AddressExpr { Target: LocalExpr { Kind: ValueKind.Struct } destination }
            && index is null && disp == 0 && value.Type is { } sourceType
            && SignatureComparer.Default.Equals(sourceType, destination.Type) && size == ValueSize(destination.Type))
        {
            value.Emit(ctx);
            il.Add(CilOpCodes.Stloc, destination.Local);
            return true;
        }
        if (value is StructChunkExpr chunk && baseExpr is AddressExpr dst && TypeDefOf(dst.Target.Type) is var dtd and >= 0)
            return CopyChunk(ctx, chunk, dst.Target, dtd, (int)disp, size);

        if (RecoverStructMemory && index is null && value.Kind == ValueKind.Struct && value.Type is { } storedType
            && size == ValueSize(storedType)
            && (baseExpr is AddressExpr destinationAddress ? destinationAddress.Target : baseExpr as IndirectStructExpr)
                is { Type: { IsValueType: true } owner } structTarget
            && ResolveExactFieldAddress(structTarget, owner, disp, storedType, 0) is { Target: FieldExpr fullField })
        {
            BeforeFieldStored?.Invoke(ctx, value, fullField);
            // `stfld` takes the receiver itself for a reference instance and its address for a value-type instance.
            if (fullField.Instance.Kind == ValueKind.Struct) new AddressExpr(fullField.Instance).Emit(ctx);
            else fullField.Instance.Emit(ctx);
            value.Emit(ctx);
            il.Add(CilOpCodes.Stfld, fullField.Field);
            NotifyStored(value, fullField);
            return true;
        }

        if (baseExpr is AddressExpr scalarAddr && index is null && disp == 0 && scalarAddr.Target.Type is { } satt)
        {
            var elem = satt is ByReferenceTypeSignature sbr ? sbr.BaseType : satt;
            var elemTd = TypeDefOf(elem);
            if (Expr.KindOf(elem) != ValueKind.Struct || (elemTd >= 0 && _md.TypeDefinitions[elemTd].IsEnum))
            {
                if (scalarAddr.Target is FieldExpr or StaticFieldExpr)
                    BeforeFieldStored?.Invoke(ctx, value, scalarAddr.Target);
                if (scalarAddr.Target is LocalExpr le && satt is not ByReferenceTypeSignature)
                {
                    Expr.EmitAs(ctx, value, elem);
                    il.Add(CilOpCodes.Stloc, le.Local);
                    return true;
                }
                scalarAddr.Emit(ctx);
                Expr.EmitAs(ctx, value, elem);
                IndirectExpr.EmitStore(ctx, elem);
                if (scalarAddr.Target is FieldExpr or StaticFieldExpr)
                    NotifyStored(value, scalarAddr.Target);
                return true;
            }
        }
        if (baseExpr.Type is ByReferenceTypeSignature sbrDirect && index is null)
        {
            var elem = sbrDirect.BaseType;
            if (disp == 0 && elem is GenericParameterSignature && value is ConstExpr { Value: 0 })
            {
                baseExpr.Emit(ctx);
                il.Add(CilOpCodes.Initobj, Expr.TypeToken(elem));
                return true;
            }
            if (disp == 0 && (Expr.KindOf(elem) != ValueKind.Struct || IsEnumType(elem)))
            {
                baseExpr.Emit(ctx);
                Expr.EmitAs(ctx, value, elem);
                IndirectExpr.EmitStore(ctx, elem);
                return true;
            }
            if (TypeDefOf(elem) is var btd and >= 0 && Expr.KindOf(elem) == ValueKind.Struct && !IsEnumType(elem))
                return Store(ctx, new IndirectStructExpr(elem, baseExpr), null, 1, disp, size, value);
        }

        if (baseExpr is AddressExpr a && TypeDefOf(a.Target.Type) is var std and >= 0 && index is null)
        {
            if (size == 16 && value is Const128Expr c128
                && StructField(a.Target, std, disp) is FieldExpr
                && StructField(a.Target, std, disp + 8) is FieldExpr)
            {
                return Store(ctx, baseExpr, null, 1, disp, 8, new ConstExpr(unchecked((long)c128.Lo), ValueKind.I8))
                    && Store(ctx, baseExpr, null, 1, disp + 8, 8, new ConstExpr(unchecked((long)c128.Hi), ValueKind.I8));
            }
            if (size is 2 or 4 or 8 && TryStorePackedScalarFields(ctx, a.Target, isStructAddr: true, std, a.Target.Type!, disp, size, value))
                return true;
            if (StructField(a.Target, std, disp) is FieldExpr zf && size > ValueSize(zf.Type!) && IsZero(value))
                return StoreZeros(ctx, a.Target, std, disp, size);   // `mov qword [x], 0`: zeroes two adjacent fields at once
            if (StructField(a.Target, std, disp) is FieldExpr fe)
            {
                BeforeFieldStored?.Invoke(ctx, value, fe);
                new AddressExpr(fe.Instance).Emit(ctx);
                Expr.EmitAs(ctx, value, fe.Type!);
                il.Add(CilOpCodes.Stfld, fe.Field);
                NotifyStored(value, fe);
                return true;
            }
            return false;
        }

        if (baseExpr is IndirectStructExpr ind && TypeDefOf(ind.Type) is var itd2 and >= 0 && index is null)
        {
            if (StructField(ind, itd2, disp) is FieldExpr fe2)
            {
                BeforeFieldStored?.Invoke(ctx, value, fe2);
                new AddressExpr(fe2.Instance).Emit(ctx);
                Expr.EmitAs(ctx, value, fe2.Type!);
                il.Add(CilOpCodes.Stfld, fe2.Field);
                NotifyStored(value, fe2);
                return true;
            }
            return false;
        }

        if (baseExpr is MarkerExpr { Marker: MarkerKind.StaticFields } sm && index is null)
        {
            var ownerSig = StaticOwnerSignature(sm);
            if ((PlaceTypedStoreField(sm.Index, ownerSig, statics: true, disp, size, value.Kind)
                    ?? FindStaticField(sm.Index, disp, ownerSig)) is { } sf && FieldRef(sf, ownerSig) is { } sfr)
            {
                var st = FieldType(sf, ownerSig);
                var se = new StaticFieldExpr(sfr, st);
                // A store narrower than a static struct field writes one of
                // its fields (the native form of assigning a struct value
                // field by field), not the whole field: delegate to the
                // field-address store, as the instance-field path does.
                // A whole-width scalar store into a single-field struct is
                // likewise that field's store. Anything else keeps the
                // whole-field assignment below.
                if (Expr.KindOf(st) == ValueKind.Struct && !IsEnumType(st)
                    && (value is StructChunkExpr
                        || size < ValueSize(st) && value.Kind != ValueKind.Struct
                        || size == ValueSize(st) && value.Kind is ValueKind.I4 or ValueKind.I8
                            or ValueKind.R4 or ValueKind.R8
                            && TypeDefOf(st) is var std2 and >= 0
                            && FieldsOf(std2, st).Where(x => !x.IsStatic).ToList()
                                is [{ Offset: 0 } onlyStaticField]
                            && ValueSize(FieldType(onlyStaticField, st)) == size))
                    return Store(ctx, new AddressExpr(se), null, 1, disp - sf.Offset, size, value);
                BeforeFieldStored?.Invoke(ctx, value, se);
                if (st is GenericParameterSignature && value is ConstExpr { Value: 0 })
                {
                    il.Add(CilOpCodes.Ldsflda, sfr);
                    il.Add(CilOpCodes.Initobj, Expr.TypeToken(st));
                }
                else
                {
                    Expr.EmitAs(ctx, value, st);
                    il.Add(CilOpCodes.Stsfld, sfr);
                }
                NotifyStored(value, se);
                return true;
            }
            if (FindContainingStatic(sm.Index, disp, ownerSig) is { } outer && FieldRef(outer, ownerSig) is { } ofr)
                return Store(ctx, new AddressExpr(new StaticFieldExpr(ofr, FieldType(outer, ownerSig))), null, 1, disp - outer.Offset, size, value);
            return false;
        }

        NormalizeArrayPointerExpr(ref baseExpr, ref index, ref scale, ref disp);
        if (baseExpr.Kind != ValueKind.Ref || baseExpr.Type is null) return false;

        if (baseExpr.Type is SzArrayTypeSignature arr)
        {
            int elemSize = ValueSize(arr.BaseType);
            PeelScale(ref index, ref scale);
            if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var innerIdx, Right: ConstExpr { Value: var c } })
            {
                index = innerIdx;
                disp += c * scale;
            }
            Expr? idx = index is not null && scale == elemSize && disp >= 0 && (disp - ArrayDataOffset) % elemSize == 0 ? OffsetIndex(index, (disp - ArrayDataOffset) / elemSize)
                : index is null && disp >= ArrayDataOffset && (disp - ArrayDataOffset) % elemSize == 0 ? new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4)
                : null;
            idx ??= ByteOffsetIndex(arr, index, scale, disp);
            if (idx is null)
            {
                if (Expr.KindOf(arr.BaseType) == ValueKind.Struct && disp >= ArrayDataOffset)
                {
                    Expr? elemIdx = index is not null && scale > 0 && elemSize % scale == 0
                        ? OffsetIndex(UnscaleIndex(index, elemSize / scale), (disp - ArrayDataOffset) / elemSize)
                        : index is null ? new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4) : null;
                    if (elemIdx is not null)
                        return Store(ctx, new AddressExpr(new ArrayElementExpr(baseExpr, elemIdx, arr.BaseType)), null, 1, (disp - ArrayDataOffset) % elemSize, size, value);
                    if (TryAffineElement(index, scale, disp, elemSize, size, out var affineIdx, out var affineOff)
                        && affineIdx is not null)
                        return Store(ctx, new AddressExpr(new ArrayElementExpr(baseExpr, affineIdx, arr.BaseType)), null, 1, affineOff, size, value);
                }
                return false;
            }
            if (Expr.KindOf(arr.BaseType) == ValueKind.Struct && (value is StructChunkExpr || size < elemSize && value.Kind != ValueKind.Struct))
                return Store(ctx, new AddressExpr(new ArrayElementExpr(baseExpr, idx, arr.BaseType)), null, 1, 0, size, value);
            baseExpr.Emit(ctx);
            Expr.EmitAs(ctx, idx, _module.CorLibTypeFactory.Int32);
            Expr.EmitAs(ctx, value, arr.BaseType);
            il.Add(CilOpCodes.Stelem, arr.BaseType.ToTypeDefOrRef());
            return true;
        }

        var td = TypeDefOf(baseExpr.Type);
        if (td < 0 || index is not null) return false;
        if (size == 16 && value is Const128Expr c128Obj
            && FindInstanceField(td, disp, baseExpr.Type) is not null && FindInstanceField(td, disp + 8, baseExpr.Type) is not null)
        {
            return Store(ctx, baseExpr, null, 1, disp, 8, new ConstExpr(unchecked((long)c128Obj.Lo), ValueKind.I8))
                && Store(ctx, baseExpr, null, 1, disp + 8, 8, new ConstExpr(unchecked((long)c128Obj.Hi), ValueKind.I8));
        }
        if ((PlaceTypedStoreField(td, baseExpr.Type, statics: false, disp, size, value.Kind)
                ?? FindInstanceField(td, disp, baseExpr.Type)) is { } f && FieldRefForLoadedBase(f, baseExpr.Type) is { } fr)
        {
            var ft = FieldType(f, baseExpr.Type);
            if (size is 2 or 4 or 8 && ValueSize(ft) < size
                && TryStorePackedScalarFields(ctx, baseExpr, isStructAddr: false, td, baseExpr.Type, disp, size, value))
                return true;
            if (Expr.KindOf(ft) == ValueKind.Struct && (value is StructChunkExpr || size < ValueSize(ft) && value.Kind != ValueKind.Struct))
                return Store(ctx, new AddressExpr(new FieldExpr(baseExpr, fr, ft)), null, 1, 0, size, value);
            // Whole-struct primitive store into a single-field struct: the one
            // instance field at offset 0 covers every byte, so storing the
            // primitive into that field is the exact value construction.
            // Multi-field structs decline: one primitive cannot name them.
            if (Expr.KindOf(ft) == ValueKind.Struct && IsEnumType(ft)
                && value.Kind is ValueKind.I4 or ValueKind.I8
                && size == ValueSize(ft))
            {
                Diagnostics.ShapeCounters.Hit($"enum-field-store:size{size}:value={value.Kind}");
                baseExpr.Emit(ctx);
                Expr.EmitAs(ctx, value, ft);
                ctx.IL.Add(CilOpCodes.Stfld, fr);
                return true;
            }
            if (Expr.KindOf(ft) == ValueKind.Struct && value.Kind is ValueKind.I4 or ValueKind.I8
                    or ValueKind.R4 or ValueKind.R8
                && size == ValueSize(ft) && TypeDefOf(ft) is var ftd and >= 0
                && FieldsOf(ftd, ft).Where(x => !x.IsStatic).ToList() is [{ Offset: 0 } onlyField]
                && ValueSize(FieldType(onlyField, ft)) == size)
            {
                Diagnostics.ShapeCounters.Hit($"single-field-struct-store:size{size}:value={value.Kind}");
                return Store(ctx, new AddressExpr(new FieldExpr(baseExpr, fr, ft)), null, 1, 0, size, value);
            }
            if (Expr.KindOf(ft) == ValueKind.Struct && value.Kind != ValueKind.Struct
                || Expr.KindOf(ft) == ValueKind.Struct && value.Type is { } vt
                    && !SignatureComparer.Default.Equals(vt, ft))
                Diagnostics.ShapeCounters.Hit(
                    $"struct-field-store:value={value.GetType().Name}/{value.Kind}:valuetype={TypeCategory(value.Type)}"
                    + $":target={TypeCategory(ft)}:size{size}:targetsize{ValueSize(ft)}"
                    + $":fields{(TypeDefOf(ft) is var tfd and >= 0 ? Math.Min(FieldsOf(tfd, ft).Count(x => !x.IsStatic), 8) : -1)}");
            var feObj = new FieldExpr(baseExpr, fr, ft);
            BeforeFieldStored?.Invoke(ctx, value, feObj);
            baseExpr.Emit(ctx);
            Expr.EmitAs(ctx, value, ft);
            il.Add(CilOpCodes.Stfld, fr);
            NotifyStored(value, feObj);
            return true;
        }
        if (TryPlaceTypedInsideStore(ctx, baseExpr, td, baseExpr.Type, disp, size, value))
            return true;
        if (FindContainingInstance(td, disp, baseExpr.Type) is { } of && FieldRefForLoadedBase(of, baseExpr.Type) is { } ofr2)
            return Store(ctx, new AddressExpr(new FieldExpr(baseExpr, ofr2, FieldType(of, baseExpr.Type))), null, 1, disp - of.Offset, size, value);
        // Store-decline field-map ceiling: how the displacement sits against
        // the known instance-field offsets (exact field present but unusable,
        // inside a field, in a gap, beyond the last field).
        var offsets = InstanceFields(td, baseExpr.Type).Where(f => !f.IsStatic)
            .Select(f => f.Offset).OrderBy(o => o).ToList();
        var relation = offsets.Contains((int)disp) ? "exact"
            : offsets.Count == 0 ? "no-fields"
            : disp < offsets[0] ? "before-first"
            : disp > offsets[^1] ? "after-last" : "gap";
        Diagnostics.ShapeCounters.Hit(
            $"store-field-map:base={TypeCategory(baseExpr.Type)}:relation={relation}"
            + $":disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}"
            + $":fields{Math.Min(offsets.Count, 16)}:value={(value is ConstExpr { Value: 0 } ? "zero" : value.GetType().Name)}");
        var nearest = InstanceFields(td, baseExpr.Type).Where(f => !f.IsStatic)
            .OrderBy(f => Math.Abs(f.Offset - disp)).FirstOrDefault();
        Diagnostics.ShapeCounters.Hit(
            $"store-field-map-nearest:relation={relation}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}"
            + $":nearestoff{(nearest.Offset is >= 0 and <= 0x80 ? nearest.Offset.ToString("X") : "other")}"
            + $":nearesttype={TypeCategory(FieldType(nearest, baseExpr.Type))}"
            + $":nearestsize{ValueSize(FieldType(nearest, baseExpr.Type))}:size{size}");
        var declaringTd = (uint)CurrentMethodIndex < (uint)_md.Methods.Length
            ? _md.Methods[CurrentMethodIndex].DeclaringType : -1;
        Diagnostics.ShapeCounters.Hit(
            $"store-field-map-declaring:relation={relation}"
            + $":declaring={(declaringTd == td ? "same" : declaringTd < 0 ? "none" : FindInstanceField(declaringTd, disp) is not null ? "field-in-declaring" : "other")}"
            + $":baseexpr={baseExpr.GetType().Name}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}");
        return false;
    }

    internal bool FitsSingleField(int td, long disp, int size, Expr field)
    {
        var fsz = ValueSize(field.Type!);
        if (size <= fsz) return true;
        if (size > 4) return false;
        foreach (var f in FieldsOf(td))
            if (!f.IsStatic && f.Offset > disp && f.Offset < disp + size)
                return false;
        return true;
    }

    private bool TryStorePackedScalarFields(
        EmitContext ctx, Expr owner, bool isStructAddr, int td, TypeSignature ownerType, long disp, int size, Expr value)
    {
        var hasConst = TryExtract64BitConstant(value, out var rawBits);
        if (!hasConst && value.Kind is not (ValueKind.I4 or ValueKind.I8))
            return false;
        var subFields = InstanceFields(td, ownerType)
            .Where(f => !f.IsStatic && f.Offset >= disp && f.Offset < disp + size)
            .OrderBy(f => f.Offset)
            .ToList();
        if (subFields.Count < (hasConst ? 2 : 1))
            return false;

        var parts = new List<(IFieldDescriptor Field, TypeSignature Type, Expr PartExpr, long Offset)>(subFields.Count);
        var prevEnd = disp;
        foreach (var sf in subFields)
        {
            if (sf.Offset < prevEnd || FieldRefForLoadedBase(sf, ownerType) is not { } sfr)
                return false;
            var sft = FieldType(sf, ownerType);
            var sk = Expr.KindOf(sft);
            var fsz = ValueSize(sft);
            if (fsz <= 0 || sf.Offset + fsz > disp + size)
                return false;
            var bitOff = (int)((sf.Offset - disp) * 8);
            var mask = fsz >= 8 ? ulong.MaxValue : ((1UL << (fsz * 8)) - 1UL);
            var slice = hasConst ? ((rawBits >> bitOff) & mask) : 0UL;
            if (sk == ValueKind.Ref)
            {
                if (!hasConst || slice != 0)
                    return false;
            }
            else if (sk is not (ValueKind.I4 or ValueKind.R4 or ValueKind.I8 or ValueKind.R8))
            {
                return false;
            }
            prevEnd = sf.Offset + fsz;
            Expr partExpr;
            if (hasConst)
            {
                partExpr = PackedSliceExpr(slice, sft, sk);
            }
            else
            {
                if (sk is not (ValueKind.I4 or ValueKind.I8))
                    return false;
                if (value.Kind == ValueKind.I4 && bitOff >= 32)
                {
                    partExpr = new ConstExpr(0, ValueKind.I4);
                }
                else
                {
                    Expr shifted = bitOff == 0
                        ? value
                        : new BinaryExpr(CilOpCodes.Shr_Un, value, new ConstExpr(bitOff, ValueKind.I4), value.Kind);
                    partExpr = fsz >= 4 || value.Kind == ValueKind.I8 && fsz >= 8
                        ? (shifted.Kind == ValueKind.I8 && fsz <= 4 ? new ConvExpr(shifted, _module.CorLibTypeFactory.Int32) : shifted)
                        : new BinaryExpr(CilOpCodes.And, shifted.Kind == ValueKind.I8 ? new ConvExpr(shifted, _module.CorLibTypeFactory.Int32) : shifted,
                            new ConstExpr(unchecked((int)mask), ValueKind.I4), ValueKind.I4);
                }
            }
            parts.Add((sfr, sft, partExpr, sf.Offset));
        }

        foreach (var (fr, sft, partExpr, offset) in parts)
        {
            var fe = isStructAddr
                ? (StructField(owner, td, offset) as FieldExpr ?? new FieldExpr(owner, fr, sft))
                : new FieldExpr(owner, fr, sft);
            BeforeFieldStored?.Invoke(ctx, partExpr, fe);
            if (isStructAddr) new AddressExpr(fe.Instance).Emit(ctx);
            else owner.Emit(ctx);
            Expr.EmitAs(ctx, partExpr, sft);
            ctx.IL.Add(CilOpCodes.Stfld, fe.Field);
            NotifyStored(partExpr, fe);
        }
        return true;
    }

    private static Expr PackedSliceExpr(ulong slice, TypeSignature targetType, ValueKind k) => k switch
    {
        ValueKind.R4 => new FloatExpr(BitConverter.UInt32BitsToSingle(unchecked((uint)slice)), true),
        ValueKind.R8 => new FloatExpr(BitConverter.UInt64BitsToDouble(slice), false),
        ValueKind.I8 => new ConstExpr(unchecked((long)slice), ValueKind.I8),
        ValueKind.Ref => new ConstExpr(0, ValueKind.Ref),
        _ => new ConstExpr(unchecked((int)slice), ValueKind.I4),
    };

    private static bool TryExtract64BitConstant(Expr value, out ulong bits)
    {
        switch (value)
        {
            case ConstExpr c:
                bits = unchecked((ulong)c.Value);
                return true;
            case FloatExpr { Kind: ValueKind.R8 } fd:
                bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(fd.Value));
                return true;
            default:
                bits = 0;
                return false;
        }
    }

    private void NotifyStored(Expr value, Expr fieldExpr)
    {
        if (value is (BinaryExpr or UnaryExpr or MathCallExpr) && value.Kind == fieldExpr.Kind)
            OnFieldStored?.Invoke(value, fieldExpr);
    }

    /// <summary>
    /// Strength-reduced indexing (Clang): <c>[arr + off]</c> with a byte-offset induction register <c>off = 0x20 + size·k</c>.
    /// The element index is <c>(off + disp - 0x20) / size</c>: exact, if not pretty, instead of a native store.
    /// </summary>
    private Expr? ByteOffsetIndex(SzArrayTypeSignature arr, Expr? index, int scale, long disp)
    {
        if (index is null || scale != 1 || index.Kind is not (ValueKind.I4 or ValueKind.I8) || Expr.KindOf(arr.BaseType) == ValueKind.Struct) return null;
        var size = ValueSize(arr.BaseType);
        if (size <= 1) return null;
        return UnscaleIndex(OffsetIndex(index, disp - ArrayDataOffset), size);
    }

    /// <summary>Generic arithmetic template of an index expression for shape counters; constants are arithmetic only.</summary>
    private string IndexShape(Expr expr, int depth) => expr switch
    {
        ConstExpr c => $"const{(c.Value is >= -64 and <= 65536 ? c.Value.ToString() : "big")}",
        LocalExpr local when depth < 3 && SpillOriginResolver?.Invoke(local.Local) is { } origin
            && !ReferenceEquals(origin, expr) => $"local[{IndexShape(origin, depth + 1)}]",
        LocalExpr => "local",
        ArgExpr => "arg",
        FieldExpr => "field",
        ConvExpr cv when depth < 3 => $"conv({IndexShape(cv.Operand, depth + 1)})",
        BinaryExpr b when depth < 3 => $"{b.Op.Code}({IndexShape(b.Left, depth + 1)},{IndexShape(b.Right, depth + 1)})",
        UnaryExpr u when depth < 3 => $"{u.Op.Code}({IndexShape(u.Operand, depth + 1)})",
        _ => expr.GetType().Name,
    };

}
