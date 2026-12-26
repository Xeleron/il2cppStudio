using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    private Expr LoadMem(EmitContext ctx, in Arm64MemoryAccessorAny acc, int size, bool isFloat, in Arm64RegisterOperand dst, int extraDisp = 0,
        bool signExtend = false, bool pair = false)
    {
        var bk = Arm64Lifter.RawRegKey(acc.BaseRegister);
        var disp = (long)acc.Immediate + extraDisp;
        if (bk == 99 && !acc.HasIndexRegister)
            return LoadStackSlot(disp - _spDelta, size, isFloat);
        var baseExpr = bk < 0 ? new ConstExpr(0, ValueKind.I8) : GetRegRaw(bk);
        if (baseExpr is MarkerExpr { Marker: MarkerKind.TypeInfo } && !acc.HasIndexRegister
            && ((size == 1 && disp is >= 200 and <= 360) || (size == 4 && disp is >= 200 and <= 260)))
            return new MarkerExpr(MarkerKind.InitFlag, -1, "cctor_init");
        if (baseExpr is ConstExpr cb && !acc.HasIndexRegister)
            return ReadGlobal(unchecked((ulong)(cb.Value + disp)), size, isFloat);
        if (baseExpr is StackAddrPlaceholder sp && !acc.HasIndexRegister)
            return LoadStackSlot(sp.Key + disp, size, isFloat);
        if ((_gotValues.Contains(baseExpr) || (baseExpr is LocalExpr gl && _gotLocals.Contains(gl.Local)))
            && !acc.HasIndexRegister && disp == 0)
            return baseExpr is LocalExpr gLoc && _gotLocalValues.TryGetValue(gLoc.Local, out var gm) ? gm : baseExpr;
        // GOT-loaded klass spilled to a local, then a place load at a
        // nonzero displacement: the marker identity survives the spill.
        if (baseExpr is LocalExpr gotLocal && !acc.HasIndexRegister
            && _gotLocalValues.TryGetValue(gotLocal.Local, out var gotMarker)
            && _mem.Load(gotMarker, null, 1, disp, size) is { } gotPlace)
            return gotPlace;
        // Add-first place load: (marker + const) + disp folds to the
        // marker place at the summed displacement, exactly.
        if (!acc.HasIndexRegister && TryFlattenMarkerAdd(baseExpr, out var flatMarker, out var flatConst)
            && _mem.Load(flatMarker, null, 1, disp + flatConst, size) is { } flatPlace)
            return flatPlace;
        if (baseExpr is LocalExpr dl && _derefedRefLocals.Contains(dl.Local)
            && !acc.HasIndexRegister && (disp == 0 || (_byRefOffsetBias.TryGetValue(dl.Local, out var dbias) && disp == dbias)))
            return dl;
        if (baseExpr is LocalExpr bl && !acc.HasIndexRegister && _byRefOffsetBias.TryGetValue(bl.Local, out var bias) && disp >= bias)
            disp -= bias;
        if (disp == _mem.StaticFieldsOffset && !acc.HasIndexRegister && size == 8 && baseExpr is NativeExpr
            && _lastRemat.Values.OfType<MarkerExpr>().LastOrDefault(m => m.Marker == MarkerKind.TypeInfo) is { } ti)
            return new MarkerExpr(MarkerKind.StaticFields, ti.Index, $"{_sym.Names.TypeDefName(ti.Index, true)}.static_fields");

        Expr? indexExpr = acc.HasIndexRegister ? GetRegRaw(Arm64Lifter.RawRegKey(acc.IndexRegister)) : null;
        int scale = acc.HasExtend && acc.Extend.Amount > 0 ? 1 << acc.Extend.Amount : 1;
        if (indexExpr is not null && acc.HasExtend)
            indexExpr = NormalizeIndexExtend(acc, indexExpr);
        if (baseExpr is ConstExpr cbArr && indexExpr is not null && disp == 0 && size is 1 or 2 or 4 or 8
            && (scale == size || (scale == 1 && acc.HasExtend && acc.Extend.Amount == 0))
            && _activeBound is { } bnd && SameValue(UnwrapIntConvLocal(indexExpr), bnd.Index))
        {
            // Read-only table cell: materialised only under a proven index
            // bound, at the access width and extension. Without the bound
            // the cell identity is unproven and the load declines below.
            var reader = _sym.Registration.Reader;
            var tblVa = unchecked((ulong)cbArr.Value);
            var totalBytes = (long)(bnd.MaxInc + 1) * size;
            if (!reader.IsWritableData(tblVa) && reader.IsMapped(tblVa) && reader.IsMapped(tblVa + (ulong)totalBytes - 1))
            {
                var vals = new long[bnd.MaxInc + 1];
                for (var vi = 0; vi < vals.Length; vi++)
                {
                    var eva = tblVa + (ulong)(vi * size);
                    vals[vi] = size switch
                    {
                        1 => signExtend ? unchecked((sbyte)reader.ReadU32(eva)) : reader.ReadU32(eva) & 0xFF,
                        2 => signExtend ? unchecked((short)reader.ReadU32(eva)) : reader.ReadU32(eva) & 0xFFFF,
                        4 => reader.ReadI32(eva),
                        _ => unchecked((long)reader.ReadU64(eva)),
                    };
                }
                ShapeCounters.Hit($"arm64-place-rodata-table:size{size}:ext={(signExtend ? "sign" : "zero")}");
                return new RodataTableLookupExpr(bnd.Index, vals, size, isFloat, isFloat ? (size == 8 ? _f.Double : _f.Single) : (size == 8 ? _f.Int64 : _f.Int32), _body);
            }
        }
        if (isFloat && size == 16 && indexExpr is null && _mem.TryLoadFloat4(baseExpr, disp) is { } float4)
            return float4;
        if (isFloat && size == 8 && indexExpr is null && _mem.TryLoadFloatPair(baseExpr, disp) is { } floatPair)
            return floatPair;
        if (indexExpr is CondSelectExpr { TrueVal: ConstExpr ct, FalseVal: ConstExpr cf } cs
            && baseExpr.Type is not null && baseExpr.Type is not SzArrayTypeSignature && _mem.TypeDefOf(baseExpr.Type) >= 0)
        {
            var eTrue = _mem.Load(baseExpr, null, 1, disp + ct.Value * scale, size);
            var eFalse = _mem.Load(baseExpr, null, 1, disp + cf.Value * scale, size);
            if (eTrue is not null && eFalse is not null)
            {
                EmitCondSelect(ctx, dst, cs.Cond, eTrue, eFalse);
                return GetRegRaw(Arm64Lifter.RegKey(dst));
            }
        }
        // The access itself is place evidence: a float register load names a
        // float place, an integer register load an integer place. Passing the
        // kind lets the shared resolver separate overlapping fields by the
        // access (place-typed selection) instead of declaration order.
        ValueKind? desiredKind = isFloat
            ? size == 4 ? ValueKind.R4 : size == 8 ? ValueKind.R8 : null
            : size <= 4 ? ValueKind.I4 : size == 8 ? ValueKind.I8 : null;
        var loaded = _mem.Load(baseExpr, indexExpr, scale, disp, size, desiredKind)
            ?? TryLoadStructArrayByteOffset(baseExpr, indexExpr, scale, disp, size, desiredKind);
        if (loaded is not null)
        {
            if (signExtend || size < 8)
                ShapeCounters.Hit(
                    $"arm64-place-load:ext={(signExtend ? "sign" : "zero")}:size{size}"
                    + $":float={(isFloat ? "yes" : "no")}"
                    + $":loaded={loaded.GetType().Name}/{loaded.Kind}"
                    + $":loadedtype={_mem.TypeCategory(loaded.Type)}"
                    + $":elem={(loaded.Type is null ? "none" : loaded.Type.ElementType.ToString())}"
                    + $":pair={(pair ? "yes" : "no")}");
            return ApplyLoadExtension(loaded, size, signExtend, isFloat);
        }
        ShapeCounters.Hit(
            $"arm64-place-load-decline:base={baseExpr.GetType().Name}/{baseExpr.Kind}"
            + $":basetype={_mem.SpecialTypeCategory(baseExpr.Type)}"
            + $":disp{(disp is >= -0x80 and <= 0x400 ? disp.ToString("X") : disp < 0 ? "neg" : "large")}"
            + $":size{size}:float={(isFloat ? "yes" : "no")}:ext={(signExtend ? "sign" : "zero")}"
            + $":idx={(indexExpr is null ? "none" : indexExpr.GetType().Name + "/" + indexExpr.Kind)}"
            + $":scale{(indexExpr is null ? 0 : scale)}:pair={(pair ? "yes" : "no")}"
            + $":writeback={(acc.IsPreIncrement ? "pre" : "none")}"
            + (baseExpr.Kind == ValueKind.Ref ? $":{_mem.FieldMapRelation(baseExpr.Type, disp, size)}" : "")
            + (baseExpr is BinaryExpr bb
                ? $":bin={bb.Op.Code}({bb.Left.GetType().Name}/{bb.Left.Kind}/{_mem.SpecialTypeCategory(bb.Left.Type)}"
                  + $",{bb.Right.GetType().Name}/{bb.Right.Kind}/{_mem.SpecialTypeCategory(bb.Right.Type)})"
                : ""));
        return new NativeExpr($"*({baseExpr.Describe()}+0x{disp:X})",
            isFloat ? (size == 8 ? ValueKind.R8 : ValueKind.R4)
            : dst.Value.Kind == Arm64RegisterKind.X ? ValueKind.I8 : ValueKind.I4);
    }

    /// <summary>
    /// Adjusts a resolved place value to the exact load that read it: a
    /// sign-extending load is a cast only when the place type is the signed
    /// narrow type, a zero-extending load of a signed place masks, a narrow
    /// access masks the low bytes, and a float/integer kind mismatch at the
    /// same width is a bit move. Exact matches pass through untouched.
    /// </summary>
    private Expr ApplyLoadExtension(Expr loaded, int size, bool signExtend, bool isFloat)
    {
        var loadedSize = loaded.Type is null ? size : _mem.ValueSize(loaded.Type);
        var action = Arm64PlaceAccess.ClassifyLoad(size, signExtend, isFloat,
            loaded.Kind, loaded.Type?.ElementType, loadedSize);
        if (action is Arm64LoadExtensionAction.Exact or Arm64LoadExtensionAction.Leave)
            return loaded;
        ShapeCounters.Hit($"arm64-place-load-extension:{action}:size{size}:ext={(signExtend ? "sign" : "zero")}");
        return action switch
        {
            Arm64LoadExtensionAction.SignCast => new ConvExpr(loaded,
                size == 1 ? _f.SByte : size == 2 ? _f.Int16 : _f.Int32),
            Arm64LoadExtensionAction.ZeroMask or Arm64LoadExtensionAction.NarrowMask =>
                new BinaryExpr(CilOpCodes.And, loaded,
                    new ConstExpr(size >= 8 ? -1L : (1L << (size * 8)) - 1, loaded.Kind), loaded.Kind),
            Arm64LoadExtensionAction.BitMove => new Arm64BitMoveExpr(loaded,
                isFloat ? (size == 8 ? _f.Double : _f.Single) : (size == 8 ? _f.Int64 : _f.Int32)),
            _ => loaded,
        };
    }

    /// <summary>
    /// Register-offset index extension at byte scale: SXTW/UXTW (and the
    /// narrow forms) decide whether a negative index sign-extends or wraps
    /// to a large unsigned offset, which is address arithmetic, not an
    /// element index. At element scale the index is an exact int32 either
    /// way and is left untouched so existing index proofs still match.
    /// </summary>
    private Expr NormalizeIndexExtend(in Arm64MemoryAccessorAny acc, Expr index)
    {
        if (acc.Extend.Amount > 0 || index is ConstExpr) return index;
        var form = Arm64PlaceAccess.ClassifyIndexExtend(acc.Extend.Kind.ToString());
        ShapeCounters.Hit($"arm64-place-index-extend:{form}");
        return form switch
        {
            Arm64IndexExtend.SignExtend32 when index.Kind == ValueKind.I4 =>
                new ConvExpr(index, _f.Int64),
            Arm64IndexExtend.ZeroExtend32 when index.Kind == ValueKind.I4 =>
                new BinaryExpr(CilOpCodes.And,
                    new ConvExpr(index, _f.Int64), new ConstExpr(0xFFFFFFFFL, ValueKind.I8), ValueKind.I8),
            Arm64IndexExtend.SignExtendNarrow =>
                new ConvExpr(new ConvExpr(index,
                    acc.Extend.Kind.ToString() == "SXTB" ? _f.SByte : _f.Int16), _f.Int64),
            Arm64IndexExtend.ZeroExtendNarrow =>
                new BinaryExpr(CilOpCodes.And, index,
                    new ConstExpr(acc.Extend.Kind.ToString() == "UXTB" ? 0xFFL : 0xFFFFL, ValueKind.I4),
                    ValueKind.I4),
            _ => index,
        };
    }

    /// <summary>
    /// Struct-array element through a byte-offset induction value:
    /// <c>arr + byteOffset</c> (or an indexed byte offset) with the
    /// displacement naming a field inside the element. This is the same
    /// strength-reduction proof the scalar byte-offset path already uses
    /// (the offset includes the array header), extended to struct
    /// elements whose field the displacement names exactly. Any other
    /// displacement declines.
    /// </summary>
    private Expr? TryLoadStructArrayByteOffset(
        Expr baseExpr, Expr? indexExpr, int scale, long disp, int size, ValueKind? desiredKind)
    {
        if (!TryStructArrayByteOffset(baseExpr, indexExpr, scale, disp, out var element))
            return null;
        var loaded = _mem.Load(new AddressExpr(element!), null, 1, disp, size, desiredKind);
        if (loaded is not null)
            ShapeCounters.Hit($"arm64-place-array-byte-offset:load:size{size}:disp{(disp <= 0x40 ? disp.ToString("X") : "other")}");
        return loaded;
    }

    private bool TryStoreStructArrayByteOffset(
        EmitContext ctx, Expr baseExpr, Expr? indexExpr, int scale, long disp, int size, Expr value)
    {
        if (!TryStructArrayByteOffset(baseExpr, indexExpr, scale, disp, out var element))
            return false;
        if (!_mem.Store(ctx, new AddressExpr(element!), null, 1, disp, size, value))
            return false;
        ShapeCounters.Hit($"arm64-place-array-byte-offset:store:size{size}:disp{(disp <= 0x40 ? disp.ToString("X") : "other")}");
        return true;
    }

    private bool TryStructArrayByteOffset(
        Expr baseExpr, Expr? indexExpr, int scale, long disp, out ArrayElementExpr? element)
    {
        element = null;
        Expr? array = null;
        Expr? byteIndex = null;
        if (indexExpr is null && baseExpr is BinaryExpr { Op.Code: CilCode.Add } add)
        {
            if (add.Left.Type is SzArrayTypeSignature) { array = add.Left; byteIndex = add.Right; }
            else if (add.Right.Type is SzArrayTypeSignature) { array = add.Right; byteIndex = add.Left; }
        }
        else if (indexExpr is not null && scale == 1 && baseExpr.Type is SzArrayTypeSignature)
        {
            array = baseExpr;
            byteIndex = indexExpr;
        }
        if (array?.Type is not SzArrayTypeSignature arr
            || Expr.KindOf(arr.BaseType) != ValueKind.Struct
            || byteIndex is null or ConstExpr or MarkerExpr or NativeExpr
            || byteIndex.Kind is not (ValueKind.I4 or ValueKind.I8))
            return false;
        var elemSize = _mem.ValueSize(arr.BaseType);
        if (elemSize <= 1 || disp < 0 || disp >= elemSize) return false;
        var kind = byteIndex.Kind;
        var shifted = new BinaryExpr(CilOpCodes.Sub, byteIndex,
            new ConstExpr(_mem.ArrayDataOffset, kind), kind);
        var elemIndex = new BinaryExpr(CilOpCodes.Div, shifted,
            new ConstExpr(elemSize, kind), kind);
        element = new ArrayElementExpr(array, elemIndex, arr.BaseType);
        return true;
    }

    private bool StoreMem(EmitContext ctx, in Arm64Instruction ins, in Arm64MemoryAccessorAny acc, int size, Expr value, int extraDisp = 0,
        bool pair = false)
    {
        var bk = Arm64Lifter.RawRegKey(acc.BaseRegister);
        var disp = (long)acc.Immediate + extraDisp;
        if (bk == 99 && !acc.HasIndexRegister)
        {
            StoreStackSlot(ctx, Arm64PlaceAccess.StackStoreSlotKey(acc.Immediate, extraDisp, _spDelta), size, value);
            return true;
        }
        var baseExpr = bk < 0 ? new ConstExpr(0, ValueKind.I8) : GetRegRaw(bk);
        if (baseExpr is ConstExpr && size == 1)
        {
            // Guard byte in .bss (s_Il2CppMethodInitialized): the one
            // global-cell store that is runtime boilerplate. A wider store
            // to a global cell is a real place with no proven identity, so
            // it stays visible residue below instead of being elided.
            ShapeCounters.Hit($"arm64-place-store-global-elided:size{size}:disp{(disp is >= 0 and <= 0x40 ? disp.ToString("X") : "other")}");
            return true;
        }
        if (baseExpr is StackAddrPlaceholder sp && !acc.HasIndexRegister) { StoreStackSlot(ctx, sp.Key + disp, size, value); return true; }
        if (baseExpr is LocalExpr bl && !acc.HasIndexRegister && _byRefOffsetBias.TryGetValue(bl.Local, out var bias) && disp >= bias)
            disp -= bias;
        Expr? indexExpr = acc.HasIndexRegister ? GetRegRaw(Arm64Lifter.RawRegKey(acc.IndexRegister)) : null;
        int scale = acc.HasExtend && acc.Extend.Amount > 0 ? 1 << acc.Extend.Amount : 1;
        if (indexExpr is not null && acc.HasExtend)
            indexExpr = NormalizeIndexExtend(acc, indexExpr);
        if (_mem.Store(ctx, baseExpr, indexExpr, scale, disp, size, value)) return true;
        if (TryStoreStructArrayByteOffset(ctx, baseExpr, indexExpr, scale, disp, size, value)) return true;
        ShapeCounters.Hit(
            $"arm64-place-store-decline:base={baseExpr.GetType().Name}/{baseExpr.Kind}"
            + $":basetype={_mem.SpecialTypeCategory(baseExpr.Type)}"
            + $":disp{(disp is >= -0x80 and <= 0x400 ? disp.ToString("X") : disp < 0 ? "neg" : "large")}"
            + $":size{size}:value={value.GetType().Name}/{value.Kind}"
            + $":idx={(indexExpr is null ? "none" : indexExpr.GetType().Name + "/" + indexExpr.Kind)}"
            + $":scale{(indexExpr is null ? 0 : scale)}:pair={(pair ? "yes" : "no")}"
            + $":writeback={(acc.IsPreIncrement ? "pre" : "none")}"
            + (baseExpr.Kind == ValueKind.Ref ? $":{_mem.FieldMapRelation(baseExpr.Type, disp, size)}" : "")
            + (baseExpr is BinaryExpr bb
                ? $":bin={bb.Op.Code}({bb.Left.GetType().Name}/{bb.Left.Kind}/{_mem.SpecialTypeCategory(bb.Left.Type)}"
                  + $",{bb.Right.GetType().Name}/{bb.Right.Kind}/{_mem.SpecialTypeCategory(bb.Right.Type)})"
                : ""));
        Unsupported++;
        ctx.IL.Add(CilOpCodes.Ldstr, $"{ins} ; value = {value.Describe()}");
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        return false;
    }

    /// <summary>
    /// Field-address proof for an atomic access: the base plus displacement
    /// must name exactly one field, static field or array element whose
    /// type width equals the access width. A descriptor offset, a global
    /// cell, a struct chunk or a width mismatch is not a place an
    /// Interlocked/Volatile operation can honestly name, and declines.
    /// </summary>
    private (AddressExpr Address, TypeSignature Type)? TryResolveAtomicPlace(
        in Arm64MemoryAccessorAny acc, int size, out string decline)
    {
        decline = "shape";
        if (acc.HasIndexRegister) { decline = "indexed"; return null; }
        var bk = Arm64Lifter.RawRegKey(acc.BaseRegister);
        if (bk < 0 || bk == 99) { decline = "stack-or-none"; return null; }
        var baseExpr = GetRegRaw(bk);
        var disp = (long)acc.Immediate;
        Expr? place = _mem.ResolveFieldAddress(baseExpr, disp)?.Target
            ?? _mem.Load(baseExpr, null, 1, disp, size,
                size <= 4 ? ValueKind.I4 : ValueKind.I8);
        if (place is not (FieldExpr or StaticFieldExpr or ArrayElementExpr)
            || place.Type is not { } type)
        {
            decline = place is null ? "no-place" : $"place-{place.GetType().Name}";
            return null;
        }
        if (_mem.ValueSize(type) != size)
        {
            decline = "width";
            return null;
        }
        if (Expr.KindOf(type) is not (ValueKind.Ref or ValueKind.I4 or ValueKind.I8
                or ValueKind.R4 or ValueKind.R8))
        {
            decline = "kind";
            return null;
        }
        decline = "";
        return (new AddressExpr(place), type);
    }

    private Expr LoadStackSlot(long key, int size, bool isFloat)
    {
        if (TryFindStackStruct(key, out var slotStart, out var entry))
        {
            var fieldOff = (int)(key - slotStart);
            var localExpr = new LocalExpr(entry.Local);
            if (fieldOff == 0 && (Expr.KindOf(entry.Type) != ValueKind.Struct || size >= entry.Size))
                return localExpr;
            if (isFloat && size == 8 && _mem.TryLoadFloatPair(new AddressExpr(localExpr), fieldOff) is { } stackPair)
                return stackPair;
            if (_mem.TypeDefOf(entry.Type) is >= 0 and var td && _mem.StructField(localExpr, td, fieldOff, desiredSize: size) is { } fe
                && (fe.Type is null || _mem.ValueSize(fe.Type) >= size))
                return fe;
            return new StructChunkExpr(localExpr, fieldOff, size);
        }
        if (isFloat && size is 8 or 16 && PackedFloatHelpers.TryLoadPackedFloatFromSlots(_slots, key, size, _f.Single) is { } packedFloat)
            return packedFloat;
        if (_slots.TryGetValue(key, out var slotVal)) return slotVal;
        for (var off = 4; off <= 16; off += 4)
        {
            if (_slots.TryGetValue(key - off, out var prevVal) && prevVal.Type is not null
                && Expr.KindOf(prevVal.Type) == ValueKind.Struct
                && _mem.TypeDefOf(prevVal.Type) is >= 0 and var prevTd
                && _mem.StructField(prevVal, prevTd, off) is { } subField
                && (subField.Type is null || _mem.ValueSize(subField.Type) <= size))
                return subField;
        }
        return new NativeExpr($"stack[0x{key:X}]", isFloat ? (size == 8 ? ValueKind.R8 : ValueKind.R4) : (size == 4 ? ValueKind.I4 : ValueKind.I8));
    }

    private void StoreStackSlot(EmitContext ctx, long key, int size, Expr value)
    {
        if (value is MarkerExpr { Marker: MarkerKind.TypeInfo })
        {
            foreach (var k in _stackStructs.Where(kv => kv.Key < key + 24 && key < kv.Key + kv.Value.Size).Select(kv => kv.Key).ToList())
                _stackStructs.Remove(k);
            _slots[key] = value;
            return;
        }
        if (value is PackedFloatsExpr packed && size == 8)
        {
            StoreStackSlot(ctx, key, 4, packed.Lane0);
            StoreStackSlot(ctx, key + 4, 4, packed.Lane1);
            return;
        }
        if (value is PackedFloat4Expr pf4 && size == 16)
        {
            StoreStackSlot(ctx, key, 4, pf4.Lane0);
            StoreStackSlot(ctx, key + 4, 4, pf4.Lane1);
            StoreStackSlot(ctx, key + 8, 4, pf4.Lane2);
            StoreStackSlot(ctx, key + 12, 4, pf4.Lane3);
            return;
        }
        if (value is VectorConstExpr vc && size == 16)
        {
            for (var lane = 0; lane < 4; lane++)
                StoreStackSlot(ctx, key + lane * 4, 4, vc.Lane(lane));
            return;
        }
        if (TryFindStackStruct(key, out var slotStart, out var entry))
        {
            var fieldOff = (int)(key - slotStart);
            if (fieldOff == 0 && (Expr.KindOf(entry.Type) != ValueKind.Struct || (value.Kind == ValueKind.Struct && size >= entry.Size)))
            {
                Expr.EmitAs(ctx, value, entry.Type);
                ctx.IL.Add(CilOpCodes.Stloc, entry.Local);
                _copiedStructSources.Remove(slotStart);
                return;
            }
            if (fieldOff == 0 && value is StructChunkExpr { Offset: 0, Source: var wholeSrc }
                && wholeSrc.Type is not null && SignatureComparer.Default.Equals(wholeSrc.Type, entry.Type))
            {
                Expr.EmitAs(ctx, wholeSrc, entry.Type);
                ctx.IL.Add(CilOpCodes.Stloc, entry.Local);
                _copiedStructSources[slotStart] = wholeSrc;
                return;
            }
            if (fieldOff > 0 && value is StructChunkExpr { Source: var tailSrc }
                && _copiedStructSources.TryGetValue(slotStart, out var copiedSrc) && SameValue(tailSrc, copiedSrc))
                return;
            if (_mem.Store(ctx, new AddressExpr(new LocalExpr(entry.Local)), null, 1, fieldOff, size, value))
            {
                if (fieldOff == 0) _copiedStructSources.Remove(slotStart);
                return;
            }
        }
        if (value is StructChunkExpr { Offset: 0, Source: LocalExpr wholeLocal }
            && Expr.KindOf(wholeLocal.Local.VariableType) == ValueKind.Struct)
        {
            var srcType = wholeLocal.Local.VariableType;
            var srcSize = Math.Max(1, _mem.ValueSize(srcType));
            var dstLoc = NewLocal(srcType);
            wholeLocal.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, dstLoc);
            ClearSlotRange(key, srcSize);
            _stackStructs[key] = (dstLoc, srcType, srcSize);
            _copiedStructSources[key] = wholeLocal;
            return;
        }
        if (value is StructChunkExpr { Source: var chunkSrc, Offset: var chunkOff }
            && chunkSrc.Type is not null && _mem.TypeDefOf(chunkSrc.Type) is >= 0 and var cTd
            && _mem.StructField(chunkSrc, cTd, chunkOff, desiredSize: int.MaxValue) is { Type: { } subType } subStruct
            && Expr.KindOf(subType) == ValueKind.Struct
            && Math.Max(1, _mem.ValueSize(subType)) is var subSize && subSize >= size)
        {
            var dstLoc = NewLocal(subType);
            subStruct.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, dstLoc);
            ClearSlotRange(key, subSize);
            _stackStructs[key] = (dstLoc, subType, subSize);
            _copiedStructSources[key] = chunkSrc;
            return;
        }
        _slots[key] = value;
    }

    private CilLocalVariable BindStackStruct(EmitContext ctx, long key, TypeSignature type)
    {
        var size = Math.Max(1, _mem.ValueSize(type));
        if (_stackStructs.TryGetValue(key, out var existing) && SignatureComparer.Default.Equals(existing.Type, type))
        {
            PopulateBoundLocalFromSlots(ctx, key, type, existing.Local);
            ClearSlotRange(key, size);
            return existing.Local;
        }
        foreach (var k in _stackStructs.Where(kv => kv.Key < key + size && key < kv.Key + kv.Value.Size).Select(kv => kv.Key).ToList())
            _stackStructs.Remove(k);

        if (_slots.TryGetValue(key, out var singleSlot)
            && singleSlot is LocalExpr le && SignatureComparer.Default.Equals(le.Local.VariableType, type))
        {
            _stackStructs[key] = (le.Local, type, size);
            ClearSlotRange(key, size);
            return le.Local;
        }

        var loc = NewLocal(type);
        PopulateBoundLocalFromSlots(ctx, key, type, loc);
        ClearSlotRange(key, size);
        _stackStructs[key] = (loc, type, size);
        return loc;
    }

    private void PopulateBoundLocalFromSlots(EmitContext ctx, long key, TypeSignature type, CilLocalVariable loc)
    {
        if (_slots.TryGetValue(key, out var slotVal) && Expr.KindOf(type) != ValueKind.Struct)
        {
            Expr.EmitAs(ctx, slotVal, type);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
            return;
        }
        if (Expr.KindOf(type) == ValueKind.Struct && _mem.TypeDefOf(type) is >= 0 and var td)
        {
            var localExpr = new LocalExpr(loc);
            if (_slots.TryGetValue(key, out var wholeVal))
            {
                if (wholeVal.Type is not null && SignatureComparer.Default.Equals(wholeVal.Type, type))
                {
                    Expr.EmitAs(ctx, wholeVal, type);
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                    return;
                }
                if (wholeVal is StructChunkExpr { Offset: 0, Source: var wholeSrc }
                    && wholeSrc.Type is not null && SignatureComparer.Default.Equals(wholeSrc.Type, type))
                {
                    Expr.EmitAs(ctx, wholeSrc, type);
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                    return;
                }
            }
            var addrExpr = new AddressExpr(localExpr);
            foreach (var f in _mem.FieldsOf(td, type))
            {
                if (f.IsStatic) continue;
                var ft = _mem.FieldType(f, type);
                var fsz = Math.Max(1, _mem.ValueSize(ft));
                if (_slots.TryGetValue(key + f.Offset, out var fv))
                {
                    if (fv is StructChunkExpr { Offset: 0, Size: 8 } fsc && fsz == 4
                        && _mem.TypeDefOf(fsc.Source.Type) is >= 0 and var srcTd
                        && _mem.StructField(fsc.Source, srcTd, 0) is { } firstSub)
                    {
                        _mem.Store(ctx, addrExpr, null, 1, f.Offset, 4, firstSub);
                        if (_mem.StructField(fsc.Source, srcTd, 4) is { } secondSub)
                            _mem.Store(ctx, addrExpr, null, 1, f.Offset + 4, 4, secondSub);
                        continue;
                    }
                    _mem.Store(ctx, addrExpr, null, 1, f.Offset, fsz, fv);
                }
            }
        }
        else if (_slots.TryGetValue(key, out var fallbackVal))
        {
            Expr.EmitAs(ctx, fallbackVal, type);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
        }
    }

    private void ClearSlotRange(long key, int size)
    {
        foreach (var sk in _slots.Keys.Where(k => k >= key && k < key + size).ToList())
            _slots.Remove(sk);
    }

    private bool TryFindStackStruct(long key, out long slotStart, out (CilLocalVariable Local, TypeSignature Type, int Size) entry)
    {
        foreach (var kv in _stackStructs)
        {
            if (key >= kv.Key && key < kv.Key + kv.Value.Size)
            {
                slotStart = kv.Key;
                entry = kv.Value;
                return true;
            }
        }
        slotStart = 0;
        entry = default;
        return false;
    }

    private static bool TryFlattenMarkerAdd(Expr expr, out MarkerExpr marker, out long constant)
    {
        marker = null!;
        constant = 0;
        var cur = expr;
        while (cur is BinaryExpr { Op.Code: CilCode.Add } add)
        {
            if (add.Right is ConstExpr rc) { constant += rc.Value; cur = add.Left; }
            else if (add.Left is ConstExpr lc) { constant += lc.Value; cur = add.Right; }
            else return false;
        }
        if (cur is MarkerExpr m) { marker = m; return true; }
        return false;
    }

    private Expr ReadGlobal(ulong va, int size, bool isFloat)
    {
        if (ResolveUsageAt(va) is { } u) { Counter($"arm64-got:usage-at-slot:size{size}"); return u; }
        var reader = _sym.Registration.Reader;
        if (size == 8 && reader.IsWritableData(va))
        {
            var ptr = reader.ReadPointer(va);
            if (ResolveUsageAt(ptr) is { } gu)
            {
                Counter("arm64-got:usage-via-pointer");
                _gotValues.Add(gu);
                return gu;
            }
            Counter($"arm64-got:pointer-no-usage:ptr{(ptr == 0 ? "zero" : "nonzero")}");
        }
        if (!reader.IsWritableData(va) && reader.IsMapped(va))
        {
            if (isFloat && size == 4) return new FloatExpr(BitConverter.Int32BitsToSingle((int)reader.ReadU32(va)), true);
            if (isFloat && size == 8) return new FloatExpr(BitConverter.Int64BitsToDouble((long)reader.ReadU64(va)), false);
            if (size == 4) return new ConstExpr(reader.ReadI32(va), ValueKind.I4);
            if (size == 8) return new ConstExpr((long)reader.ReadU64(va), ValueKind.I8);
            if (size == 16) return new Const128Expr(reader.ReadU64(va), reader.ReadU64(va + 8));
        }
        if (size == 1 && reader.IsWritableData(va))
            return new MarkerExpr(MarkerKind.InitFlag, -1, $"arm64_init_{va:X}");
        return new NativeExpr($"global_{va - reader.ImageBase:X}", isFloat ? (size == 8 ? ValueKind.R8 : ValueKind.R4) : (size == 4 ? ValueKind.I4 : ValueKind.I8));
    }

    private Expr? ResolveUsageAt(ulong va) => _sym.TryGetUsage(va, out var u) ? UsageValue(u) : null;

    private Expr UsageValue(MetadataUsage u) => u.Kind switch
    {
        MetadataUsageKind.StringLiteral => new StringExpr(_sym.Metadata.GetStringLiteral(u.Index), _f.String),
        MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType => new MarkerExpr(
            u.Kind == MetadataUsageKind.TypeInfo ? MarkerKind.TypeInfo : MarkerKind.Il2CppType,
            _sym.Registration.TryGetType(u.Index, out var t) ? _sym.Names.ResolveTypeDefIndex(t) : -1, _sym.DescribeUsage(u), usage: u),
        MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva => new MarkerExpr(MarkerKind.FieldInfo, u.Index, _sym.DescribeUsage(u), usage: u),
        _ => new MarkerExpr(MarkerKind.MethodInfo, u.Index, _sym.DescribeUsage(u), usage: u),
    };

}
