using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Writes an instruction's destination operand: register state, scalar stack slot, field of a struct-typed
/// slot, object/static/array memory (via <see cref="MemoryResolver"/>), or a visible native fallback statement.
/// </summary>
public sealed class OperandWriter(RegisterTracker regs, StructSlotTable slots, MemoryResolver mem)
{
    public int Fallbacks { get; private set; }

    /// <summary>
    /// Native instruction addresses whose store target was not proven and which
    /// were emitted as statement markers. The provenance ledger books these as
    /// unresolved with a named reason; without this list they would be counted
    /// as reconstructed merely for having been visited.
    /// </summary>
    public List<ulong> FallbackSites { get; } = [];
    public Action<Expr, Expr>? OnExprMaterialized { get; set; }
    internal ArrayStoreCursorRecovery? ArrayCursors { get; set; }
    internal Win32ArrayCursorRecovery? Win32ArrayCursors { get; set; }
    internal (BlockGraph Graph, NativeBlock Block, int Index)? StoreContext { get; set; }

    internal void ForgetSlot(long key) => slots.Forget(key);

    internal bool TryTranslateRepMovsd(EmitContext ctx, in Instruction ins)
    {
        if (mem.PointerSize != 4) return false;
        if (regs.Get(Register.ECX) is not ConstExpr { Value: > 0 and <= 256 and var dwordCount })
            return false;
        var byteSize = (int)(dwordCount * 4);
        var src = regs.Get(Register.ESI);
        var dst = regs.Get(Register.EDI);
        if (src is null || dst is null) return false;

        TypeSignature? dstType = dst switch
        {
            AddressExpr { Target: LocalExpr { Local.VariableType: var lt } } when Expr.KindOf(lt) == ValueKind.Struct => lt,
            AddressExpr { Target: FieldExpr { Type: { } ft } } when Expr.KindOf(ft) == ValueKind.Struct => ft,
            StackAddrPlaceholder sp when slots.TryFind(sp.Key, out var dl, out var doff) && doff == 0 && Expr.KindOf(dl.VariableType) == ValueKind.Struct => dl.VariableType,
            _ => null,
        };
        if (dstType is null || mem.ValueSize(dstType) != byteSize) return false;

        Expr? srcVal = src switch
        {
            AddressExpr { Target: var t } when t.Type is { } st && SignatureComparer.Default.Equals(st, dstType) => t,
            StackAddrPlaceholder sp when slots.TryFind(sp.Key, out var sl, out var soff) && soff == 0 && SignatureComparer.Default.Equals(sl.VariableType, dstType) => new LocalExpr(sl),
            _ => null,
        };
        if (srcVal is null) return false;

        switch (dst)
        {
            case AddressExpr { Target: LocalExpr dl }:
                srcVal.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, dl.Local);
                break;
            case AddressExpr { Target: FieldExpr df }:
                if (df.Instance.Kind == ValueKind.Struct) new AddressExpr(df.Instance).Emit(ctx);
                else df.Instance.Emit(ctx);
                srcVal.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stfld, df.Field);
                break;
            case StackAddrPlaceholder dsp when slots.TryFind(dsp.Key, out var dsl, out var dsoff) && dsoff == 0:
                for (var k = dsp.Key; k < dsp.Key + byteSize; k++) regs.ClearSlot(k);
                srcVal.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, dsl);
                break;
            default:
                return false;
        }
        regs.Set(Register.ECX, new ConstExpr(0, ValueKind.I4));
        regs.Clobber(Register.ESI);
        regs.Clobber(Register.EDI);
        return true;
    }

    public void Write(EmitContext ctx, in Instruction ins, Expr value)
    {
        if (ArrayCursors?.TryWrite(ctx, ins, value) == true) return;
        if (ins.Op0Kind == OpKind.Register) { regs.Set(ins.Op0Register, value); return; }
        var size = Math.Max(1, ins.MemorySize.GetSize());
        if (TryStackSlotKey(ins, 0) is { } wideDstKey
            && value is PackedFloatsExpr or PackedIntsExpr or VectorConstExpr or PackedFloat4Expr
            && size > 4
            && slots.Overlaps(wideDstKey, size)
            && !(slots.TryGetExact(wideDstKey, out _, out var exactSize, out _) && exactSize == size))
        {
            // A wide packed/vector store reusing a slot previously bound to a narrower struct
            // (e.g. a 16-byte Quaternion overwriting a 12-byte Vector3) must unbind that narrower
            // struct before writing individual lanes, otherwise lanes 0..2 mutate the old local
            // while lane 3 lands in the raw slot.
            slots.ForgetRange(wideDstKey, size);
            for (var inner = 0; inner < size; inner++)
                regs.ClearSlot(wideDstKey + inner, "wide-rebind");
        }
        if (value is PackedFloatsExpr packed && size == 8)
        {
            // movsd/movq [mem], xmm after unpcklps: two adjacent float fields (Vector2, Vector3.x/y).
            WriteAt(ctx, ins, 0, 4, packed.Lane0);
            WriteAt(ctx, ins, 4, 4, packed.Lane1);
            return;
        }
        if (value is PackedIntsExpr packedInts && size == 8)
        {
            WriteAt(ctx, ins, 0, 4, packedInts.Lo);
            WriteAt(ctx, ins, 4, 4, packedInts.Hi);
            return;
        }
        if (value is VectorConstExpr vc && size == 16)
        {
            // movaps [mem], xmm holding a Color/Vector4/Quaternion literal: four float fields.
            for (var lane = 0; lane < 4; lane++) WriteAt(ctx, ins, lane * 4, 4, vc.Lane(lane));
            return;
        }
        if (value is PackedFloat4Expr pf4)
        {
            if (size == 16)
            {
                WriteAt(ctx, ins, 0, 4, pf4.Lane0);
                WriteAt(ctx, ins, 4, 4, pf4.Lane1);
                WriteAt(ctx, ins, 8, 4, pf4.Lane2);
                WriteAt(ctx, ins, 12, 4, pf4.Lane3);
                return;
            }
            if (size == 8)
            {
                WriteAt(ctx, ins, 0, 4, pf4.Lane0);
                WriteAt(ctx, ins, 4, 4, pf4.Lane1);
                return;
            }
            if (size == 4)
            {
                WriteAt(ctx, ins, 0, 4, pf4.Lane0);
                return;
            }
        }
        if (value is PackedLanesExpr lanes)
        {
            if (size == lanes.TotalSize)
            {
                if (TryStackSlotKey(ins, 0) is { } dstKey)
                {
                    ClearEarlierOverlaps(dstKey);
                    for (var inner = 0; inner < size; inner++)
                    {
                        regs.ClearSlot(dstKey + inner, "struct-copy");
                        slots.Forget(dstKey + inner);
                    }
                }
                else if (!lanes.CoversWholeValue())
                {
                    var rawDisp = unchecked((long)ins.MemoryDisplacement64);
                    if (ArgumentLocations.PointerSize == 4 && rawDisp > int.MaxValue) rawDisp = unchecked((int)ins.MemoryDisplacement32);
                    var canWriteFields = !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None
                        && ins.MemoryBase is not (Register.None or Register.RSP or Register.ESP)
                        && regs.TryGet(ins.MemoryBase, out var laneBase)
                        && mem.LanesCoverAllStructFields(laneBase, rawDisp, size, lanes);
                    if (!canWriteFields)
                    {
                        EmitNativeStore(ctx, ins, value);
                        return;
                    }
                }
                foreach (var part in lanes.Parts)
                    WriteAt(ctx, ins, part.Offset, part.Width, part.Value);
                return;
            }
            if (lanes.Parts.Count > 0 && lanes.Parts[0].Offset == 0 && lanes.Parts[0].Width == size)
            {
                WriteAt(ctx, ins, 0, size, lanes.Parts[0].Value);
                return;
            }
            WriteAt(ctx, ins, 0, size, new NativeExpr(lanes.Describe(), size <= 4 ? ValueKind.I4 : ValueKind.I8) { Producer = "packed-lane" });
            return;
        }
        WriteAt(ctx, ins, 0, size, value is PackedFloatsExpr p && size == 4 ? p.Lane0 : value);
    }

    private long? TryStackSlotKey(in Instruction ins, long extra)
    {
        var rawDisp = unchecked((long)ins.MemoryDisplacement64);
        if (ArgumentLocations.PointerSize == 4 && rawDisp > int.MaxValue) rawDisp = unchecked((int)ins.MemoryDisplacement32);
        var disp = rawDisp + extra;
        return ins.MemoryBase is Register.RSP or Register.ESP && ins.MemoryIndex == Register.None ? regs.SlotKey(disp)
            : !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None && regs.Get(ins.MemoryBase) is StackAddrPlaceholder p ? regs.RemapCanonicalSlotKey(p.Key + disp)
            : null;
    }

    private void WriteAt(EmitContext ctx, in Instruction ins, long extra, int size, Expr value)
    {
        if (size is 1 or 2 && value is BinaryExpr or ConvExpr && value.Kind is ValueKind.I4 or ValueKind.I8)
            value = DemandedBits.Simplify(value, DemandedBits.MaskForWidth(size));
        var rawDisp = unchecked((long)ins.MemoryDisplacement64);
        if (ArgumentLocations.PointerSize == 4 && rawDisp > int.MaxValue) rawDisp = unchecked((int)ins.MemoryDisplacement32);
        var disp = rawDisp + extra;
        long? key = TryStackSlotKey(ins, extra);
        if (key is { } k)
        {
            regs.NoteStoreForm(k, extra == 0 ? "slot" : "slot-lane");
            ClearEarlierOverlaps(k, value);
            if (size != ArgumentLocations.PointerSize && RegisterTracker.IsPointerSlotValue(value))
                value = new NativeExpr($"{size}-byte store of {value.Describe()}", size <= 4 ? ValueKind.I4 : ValueKind.I8) { Producer = "store" };
            if (value is not StructChunkExpr
                && slots.TryFind(k, out var existingLocal, out var fieldOffset, out var isMutableLvalue)
                && Expr.KindOf(existingLocal.VariableType) == ValueKind.Struct)
            {
                var structSize = mem.ValueSize(existingLocal.VariableType);
                if (fieldOffset == 0 && size == structSize
                    && value.Kind == ValueKind.Struct && value.Type is { } valStructType
                    && SignatureComparer.Default.Equals(valStructType, existingLocal.VariableType))
                {
                    if (value is LocalExpr selfLocal && selfLocal.Local == existingLocal)
                    {
                        for (var inner = k; inner < k + size; inner++) regs.ClearSlot(inner, "struct-assign");
                        regs.NoteStoreForm(k, "struct-assign");
                        return;
                    }
                    if (isMutableLvalue)
                    {
                        MaterializeReferencesTo(ctx, existingLocal, 0, structSize, ref value);
                        value.Emit(ctx);
                        ctx.IL.Add(CilOpCodes.Stloc, existingLocal);
                        for (var inner = k; inner < k + size; inner++) regs.ClearSlot(inner, "struct-assign");
                        regs.NoteStoreForm(k, "struct-assign");
                        return;
                    }
                }
                if (isMutableLvalue)
                {
                    if (fieldOffset == 0 && size >= structSize && IsZeroConst(value))
                    {
                        MaterializeReferencesTo(ctx, existingLocal, 0, structSize, ref value);
                        ctx.IL.Add(CilOpCodes.Ldloca, existingLocal);
                        ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(existingLocal.VariableType));
                        for (var inner = k; inner < k + size; inner++) regs.ClearSlot(inner, "struct-init");
                        regs.NoteStoreForm(k, "struct-init");
                        return;
                    }
                    if (structSize > 0 && fieldOffset >= 0 && fieldOffset + size <= structSize && size < structSize
                        && mem.TypeDefOf(existingLocal.VariableType) is var std and >= 0
                        && mem.StructField(new LocalExpr(existingLocal), std, fieldOffset, desiredSize: size) is FieldExpr targetField
                        && targetField.Type is not null
                        && (IsZeroConst(value)
                            || (mem.ValueSize(targetField.Type) == size && value.Kind == targetField.Kind)))
                    {
                        MaterializeReferencesTo(ctx, existingLocal, (int)fieldOffset, size, ref value);
                        if (mem.Store(ctx, new AddressExpr(new LocalExpr(existingLocal)), null, 1, fieldOffset, size, value))
                        {
                            for (var inner = k; inner < k + size; inner++) regs.ClearSlot(inner, "struct-field");
                            regs.NoteStoreForm(k, "struct-field");
                            return;
                        }
                    }
                }
            }

            // A store into a stack slot starts building a new value: keep it pending (materialized into a fresh
            // struct local when a call consumes the slot) and leave the previous struct local untouched.
            slots.Forget(k);
            // A wide store (movsd/movq 8 bytes, movaps 16) overwrites every narrower value inside it: drop them, or a
            // later struct bind replays a stale field (EnvMapAnimator: scale.y = euler.y after movsd [rsp+30h]).
            for (var inner = k + 1; inner < k + size; inner++)
            {
                if (IsAlignedSameLocalChunk(value, regs.GetSlot(inner), inner - k)) continue;
                regs.ClearSlot(inner, "wide-inner");
                slots.Forget(inner);
            }
            // Snapshot scalar expressions that reference a register spill local before saving to a stack slot:
            // later overwrites to that register spill back into the same local and would otherwise corrupt the saved value.
            if (value is not StructChunkExpr and not NewObjExpr
                && RegisterTracker.IsStorable(value)
                && value.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8 or ValueKind.Native or ValueKind.Ref
                && ReferencesSpillLocal(value))
            {
                value = MaterializeScalar(ctx, value, regs.TypeFor(value));
            }
            regs.SetSlot(k, value, size);
            if (value is StructChunkExpr { Source: LocalExpr srcLocal } ch)
            {
                var dstBase = k - ch.Offset;
                var structSize = mem.ValueSize(srcLocal.Local.VariableType);
                if (structSize > 0)
                {
                    var covered = 0;
                    while (covered < structSize)
                    {
                        if (regs.GetSlot(dstBase + covered) is StructChunkExpr c
                            && c.Offset == covered
                            && c.Source is LocalExpr sl
                            && sl.Local == srcLocal.Local
                            && c.Size > 0)
                            covered += c.Size;
                        else
                            break;
                    }
                    if (covered >= structSize)
                    {
                        var sameExisting = slots.TryFind(dstBase, out var existingDst, out var existingOff)
                            && existingOff == 0 && existingDst == srcLocal.Local;
                        if (sameExisting)
                        {
                            regs.NoteChunkBind(dstBase, srcLocal.Local, structSize);
                        }
                        else
                        {
                            for (var off = 0; off < structSize; off++) regs.ClearSlot(dstBase + off, "chunk-bind");
                            var dstLocal = slots.BindCopy(dstBase, srcLocal.Local.VariableType, structSize);
                            srcLocal.Emit(ctx);
                            ctx.IL.Add(CilOpCodes.Stloc, dstLocal);
                            regs.SetSlotLocal(dstBase, dstLocal);
                            regs.NoteChunkBind(dstBase, dstLocal, structSize);
                        }
                    }
                }
            }
            return;
        }
        if (!ins.IsIPRelativeMemoryOperand)
        {
            var index = ins.MemoryIndex == Register.None ? null : regs.Get(ins.MemoryIndex);
            var baseExpr = regs.Get(ins.MemoryBase);
            if (mem.Store(ctx, baseExpr, index, ins.MemoryIndexScale, disp, size, value)) return;
            // Guard-narrowed base: the store must name a field of the proven
            // runtime type, exactly as the load side requires.
            if (regs.NarrowedView(baseExpr) is { } narrowed
                && mem.Store(ctx, narrowed, index, ins.MemoryIndexScale, disp, size, value))
            {
                Diagnostics.ShapeCounters.Hit($"store-narrowed:field:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}");
                return;
            }
            // Overlapping wide-store trimming: if trailing/leading bytes are immediately overwritten
            // before any intervening read/call/branch, skip overwritten decomposed sub-lanes or retry
            // storing only the surviving slice.
            if (index is null && StoreContext is { } sc
                && (extra > 0 || size is 2 or 4 or 8 or 16)
                && OverwrittenBytesAnalyzer.AnalyzeStore(sc.Graph, sc.Block, sc.Index) is { FullyOverwritten: false } slice)
            {
                if (extra > 0)
                {
                    var laneStart = extra;
                    var laneEnd = extra + size;
                    var sliceStart = slice.ByteOffset;
                    var sliceEnd = slice.ByteOffset + slice.ByteLength;
                    if (laneEnd <= sliceStart || laneStart >= sliceEnd)
                        return;
                }
                else if (slice.ByteLength == 12
                    && OverwrittenBytesAnalyzer.TryExtractThreeFloats(value, slice.ByteOffset, out var f0, out var f1, out var f2))
                {
                    var saveLen = ctx.IL.Count;
                    if (mem.Store(ctx, baseExpr, null, 1, disp + slice.ByteOffset, 4, f0)
                        && mem.Store(ctx, baseExpr, null, 1, disp + slice.ByteOffset + 4, 4, f1)
                        && mem.Store(ctx, baseExpr, null, 1, disp + slice.ByteOffset + 8, 4, f2))
                        return;
                    while (ctx.IL.Count > saveLen) ctx.IL.RemoveAt(ctx.IL.Count - 1);
                }
                else if (OverwrittenBytesAnalyzer.TrySliceValue(value, size, slice.ByteOffset, slice.ByteLength, out var sliced)
                    && mem.Store(ctx, baseExpr, null, 1, disp + slice.ByteOffset, slice.ByteLength, sliced))
                {
                    return;
                }
            }
        }
        regs.NoteStoreForm(null, ins.MemoryIndex == Register.None ? "untracked-base" : "untracked-indexed");
        // A native store through a non-reference base could alias a
        // frame slot; a reference base is a heap object and cannot.
        if (!ins.IsIPRelativeMemoryOperand && regs.Get(ins.MemoryBase).Kind != ValueKind.Ref)
            regs.NoteAliasingNativeStore();
        EmitNativeStore(ctx, ins, value);
    }

    private static bool IsAlignedSameLocalChunk(Expr? earlier, Expr? later, long delta) =>
        earlier is StructChunkExpr prevChunk
        && later is StructChunkExpr nextChunk
        && prevChunk.Source is LocalExpr prevLocal
        && nextChunk.Source is LocalExpr nextLocal
        && prevLocal.Local == nextLocal.Local
        && prevChunk.Offset + delta == nextChunk.Offset;

    private void ClearEarlierOverlaps(long key, Expr? incoming = null)
    {
        regs.ClearOverlappingPointerSlots(key);
        for (var delta = 1; delta < 16; delta++)
        {
            var earlier = key - delta;
            if (IsAlignedSameLocalChunk(regs.GetSlot(earlier), incoming, delta)) continue;
            if (regs.GetSlotWidth(earlier) > delta
                || regs.GetSlot(earlier) is LocalExpr { Kind: ValueKind.Struct } local
                    && mem.ValueSize(local.Type!) > delta)
            {
                regs.ClearSlot(earlier, "overlap-earlier");
            }
        }
    }

    private void EmitNativeStore(EmitContext ctx, in Instruction ins, Expr value)
    {
        // Store-decline ceiling by generic shape: base expression/provenance,
        // displacement bucket, access size, and stored value kind.
        var baseExpr = ins.MemoryBase == Register.None ? null : regs.Get(ins.MemoryBase);
        var disp = unchecked((long)ins.MemoryDisplacement64);
        Diagnostics.ShapeCounters.Hit(
            $"store-decline:base={baseExpr?.GetType().Name ?? "none"}/{baseExpr?.Kind}"
            + $":prov={(baseExpr is LocalExpr local ? regs.GetLocalProvenance(local.Local).Kind.ToString() : "-")}"
            + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 0x40 ? "small" : disp < 0 ? "neg" : "other")}"
            + $":size{Math.Max(1, ins.MemorySize.GetSize())}:value={value.GetType().Name}/{value.Kind}"
            + $":idx{(ins.MemoryIndex == Register.None ? "no" : "yes")}"
            + $":iprel{(ins.IsIPRelativeMemoryOperand ? "yes" : "no")}");
        Diagnostics.ShapeCounters.Hit(
            $"store-decline-type:base={(mem is null ? "untyped" : mem.TypeCategory(baseExpr?.Type))}"
            + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 0x80 ? disp.ToString("X") : "other")}"
            + $":size{Math.Max(1, ins.MemorySize.GetSize())}"
            + $":value={(value is ConstExpr { Value: 0 } ? "zero" : value is ConstExpr ? "const" : value.GetType().Name)}"
            + $":iprel{(ins.IsIPRelativeMemoryOperand ? "yes" : "no")}");
        if (Diagnostics.ShapeCounters.Enabled)
        {
            var kind = value is PackedLanesExpr lanes && !lanes.CoversWholeValue() ? "partial-lanes"
                : ins.IsIPRelativeMemoryOperand ? "ip-relative"
                : ins.MemoryIndex != Register.None ? "indexed"
                : ins.MemoryBase == Register.None ? "absolute"
                : baseExpr is StackAddrPlaceholder ? "stack-address"
                : baseExpr is AddressExpr ? "managed-address"
                : baseExpr is null or NativeExpr ? "unknown-base"
                : baseExpr.Type is { } type && CallEmitter.HasOpenGenericParam(type) ? "open-generic"
                : baseExpr.Kind == ValueKind.Ref ? "reference"
                : baseExpr.Kind == ValueKind.Struct ? "struct" : "scalar";
            Diagnostics.ShapeCounters.Hit("unresolved-store:marker:" + kind);
        }
        Fallbacks++;
        FallbackSites.Add(ins.IP);
        ctx.IL.Add(CilOpCodes.Ldstr, $"{ins} ; value = {value.Describe()}");
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
    }

    private void MaterializeReferencesTo(EmitContext ctx, CilLocalVariable target, int mutOffset, int mutSize, ref Expr storedValue)
    {
        CilLocalVariable? copiedStruct = null;
        foreach (var (_, e) in regs.Registers)
        {
            if (e is AddressExpr || !ReferencesLocal(e, target, mutOffset, mutSize)) continue;
            if (e is StructChunkExpr ch && ch.Source is LocalExpr chl && chl.Local == target)
            {
                copiedStruct ??= SnapshotStructLocal(ctx, target);
                var repChunk = new StructChunkExpr(new LocalExpr(copiedStruct), ch.Offset, ch.Size);
                regs.ReplaceAll(e, repChunk);
                OnExprMaterialized?.Invoke(e, repChunk);
                if (ReferenceEquals(storedValue, e)) storedValue = repChunk;
                continue;
            }
            if (e is PackedFloatsExpr pf)
            {
                var single = pf.Type!;
                var l0 = ReferencesLocal(pf.Lane0, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pf.Lane0, single) : pf.Lane0;
                var l1 = ReferencesLocal(pf.Lane1, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pf.Lane1, single) : pf.Lane1;
                var mat = new PackedFloatsExpr(l0, l1, single, pf.WholeSource) { UpperZero = pf.UpperZero };
                regs.ReplaceAll(e, mat);
                OnExprMaterialized?.Invoke(e, mat);
                if (ReferenceEquals(storedValue, e)) storedValue = mat;
                continue;
            }
            if (e is PackedFloat4Expr pf4)
            {
                var single = pf4.Type!;
                var l0 = ReferencesLocal(pf4.Lane0, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pf4.Lane0, single) : pf4.Lane0;
                var l1 = ReferencesLocal(pf4.Lane1, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pf4.Lane1, single) : pf4.Lane1;
                var l2 = ReferencesLocal(pf4.Lane2, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pf4.Lane2, single) : pf4.Lane2;
                var l3 = ReferencesLocal(pf4.Lane3, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pf4.Lane3, single) : pf4.Lane3;
                var mat4 = new PackedFloat4Expr(l0, l1, l2, l3, single, pf4.WholeSource);
                regs.ReplaceAll(e, mat4);
                OnExprMaterialized?.Invoke(e, mat4);
                if (ReferenceEquals(storedValue, e)) storedValue = mat4;
                continue;
            }
            if (e is PackedIntsExpr pi)
            {
                var i32 = regs.TypeFor(new ConstExpr(0, ValueKind.I4));
                var lo = ReferencesLocal(pi.Lo, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pi.Lo, pi.Lo.Type ?? i32) : pi.Lo;
                var hi = ReferencesLocal(pi.Hi, target, mutOffset, mutSize) ? MaterializeScalar(ctx, pi.Hi, pi.Hi.Type ?? i32) : pi.Hi;
                var mat = new PackedIntsExpr(lo, hi, pi.WholeSource);
                regs.ReplaceAll(e, mat);
                OnExprMaterialized?.Invoke(e, mat);
                if (ReferenceEquals(storedValue, e)) storedValue = mat;
                continue;
            }
            if (e is PackedLanesExpr pl)
            {
                var matParts = new PackedLane[pl.Parts.Count];
                for (var i = 0; i < pl.Parts.Count; i++)
                {
                    var part = pl.Parts[i];
                    var matVal = part.Value is not AddressExpr
                        && RegisterTracker.IsStorable(part.Value)
                        && ReferencesLocal(part.Value, target, mutOffset, mutSize)
                        ? MaterializeScalar(ctx, part.Value, regs.TypeFor(part.Value))
                        : part.Value;
                    matParts[i] = new PackedLane(part.Offset, part.Width, matVal);
                }
                var mat = new PackedLanesExpr(matParts, pl.TotalSize);
                regs.ReplaceAll(e, mat);
                OnExprMaterialized?.Invoke(e, mat);
                if (ReferenceEquals(storedValue, e)) storedValue = mat;
                continue;
            }
            var rep = MaterializeScalar(ctx, e, regs.TypeFor(e));
            regs.ReplaceAll(e, rep);
            OnExprMaterialized?.Invoke(e, rep);
            if (ReferenceEquals(storedValue, e)) storedValue = rep;
        }
        if (storedValue is not AddressExpr && storedValue is not StructChunkExpr && ReferencesLocal(storedValue, target, mutOffset, mutSize))
        {
            var rep = MaterializeScalar(ctx, storedValue, regs.TypeFor(storedValue));
            OnExprMaterialized?.Invoke(storedValue, rep);
            storedValue = rep;
        }
    }

    private CilLocalVariable SnapshotStructLocal(EmitContext ctx, CilLocalVariable target)
    {
        var tmp = regs.NewLocal(target.VariableType);
        ctx.IL.Add(CilOpCodes.Ldloc, target);
        ctx.IL.Add(CilOpCodes.Stloc, tmp);
        return tmp;
    }

    private Expr MaterializeScalar(EmitContext ctx, Expr expr, AsmResolver.DotNet.Signatures.TypeSignature targetType)
    {
        var tmp = regs.NewLocal(expr.Type ?? targetType);
        Expr.EmitAs(ctx, expr, tmp.VariableType);
        ctx.IL.Add(CilOpCodes.Stloc, tmp);
        return new LocalExpr(tmp);
    }

    private bool ReferencesSpillLocal(Expr e) => e switch
    {
        LocalExpr l => regs.IsSpillLocal(l.Local),
        StructChunkExpr ch => ReferencesSpillLocal(ch.Source),
        FieldExpr f => ReferencesSpillLocal(f.Instance),
        BinaryExpr b => ReferencesSpillLocal(b.Left) || ReferencesSpillLocal(b.Right),
        UnaryExpr u => ReferencesSpillLocal(u.Operand),
        ConvExpr c => ReferencesSpillLocal(c.Operand),
        CompareExpr c => ReferencesSpillLocal(c.Left) || ReferencesSpillLocal(c.Right),
        CondSelectExpr cs => ReferencesSpillLocal(cs.Cond)
            || ReferencesSpillLocal(cs.TrueVal)
            || ReferencesSpillLocal(cs.FalseVal),
        ArrayElementExpr ae => ReferencesSpillLocal(ae.Array) || ReferencesSpillLocal(ae.Index),
        UnboxExpr ue => ReferencesSpillLocal(ue.Value),
        IsInstExpr ii => ReferencesSpillLocal(ii.Operand),
        _ => false,
    };

    private bool ReferencesLocal(Expr e, CilLocalVariable target, int mutOffset, int mutSize) => e switch
    {
        LocalExpr l => l.Local == target,
        UnboxExpr ue => ReferencesLocal(ue.Value, target, mutOffset, mutSize),
        IsInstExpr ii => ReferencesLocal(ii.Operand, target, mutOffset, mutSize),
        StructChunkExpr ch when ch.Source is LocalExpr chl && chl.Local == target =>
            ch.Offset < mutOffset + mutSize && mutOffset < ch.Offset + ch.Size,
        FieldExpr f when f.Instance is LocalExpr fl && fl.Local == target =>
            FieldOverlaps(target.VariableType, f, mutOffset, mutSize),
        FieldExpr f => ReferencesLocal(f.Instance, target, mutOffset, mutSize),
        BinaryExpr b => ReferencesLocal(b.Left, target, mutOffset, mutSize) || ReferencesLocal(b.Right, target, mutOffset, mutSize),
        UnaryExpr u => ReferencesLocal(u.Operand, target, mutOffset, mutSize),
        ConvExpr c => ReferencesLocal(c.Operand, target, mutOffset, mutSize),
        CompareExpr c => ReferencesLocal(c.Left, target, mutOffset, mutSize) || ReferencesLocal(c.Right, target, mutOffset, mutSize),
        CondSelectExpr cs => ReferencesLocal(cs.Cond, target, mutOffset, mutSize)
            || ReferencesLocal(cs.TrueVal, target, mutOffset, mutSize)
            || ReferencesLocal(cs.FalseVal, target, mutOffset, mutSize),
        PackedFloatsExpr pf => ReferencesLocal(pf.Lane0, target, mutOffset, mutSize) || ReferencesLocal(pf.Lane1, target, mutOffset, mutSize),
        PackedFloat4Expr pf4 => ReferencesLocal(pf4.Lane0, target, mutOffset, mutSize)
            || ReferencesLocal(pf4.Lane1, target, mutOffset, mutSize)
            || ReferencesLocal(pf4.Lane2, target, mutOffset, mutSize)
            || ReferencesLocal(pf4.Lane3, target, mutOffset, mutSize),
        PackedIntsExpr pi => ReferencesLocal(pi.Lo, target, mutOffset, mutSize) || ReferencesLocal(pi.Hi, target, mutOffset, mutSize),
        PackedLanesExpr pl => pl.Parts.Any(p => ReferencesLocal(p.Value, target, mutOffset, mutSize)),
        PackedBytesExpr pb => ReferencesLocal(pb.Lo, target, mutOffset, mutSize) || ReferencesLocal(pb.Hi, target, mutOffset, mutSize),
        StructChunkExpr ch => ReferencesLocal(ch.Source, target, mutOffset, mutSize),
        ArrayElementExpr ae => ReferencesLocal(ae.Array, target, mutOffset, mutSize) || ReferencesLocal(ae.Index, target, mutOffset, mutSize),
        _ => false,
    };

    private static bool IsZeroConst(Expr value) => value switch
    {
        ConstExpr { Value: 0 } => true,
        FloatExpr { Value: 0 } => true,
        Const128Expr { Lo: 0, Hi: 0 } => true,
        VectorConstExpr vc => vc.Lanes.All(l => l == 0f),
        _ => false,
    };

    private bool FieldOverlaps(AsmResolver.DotNet.Signatures.TypeSignature structType, FieldExpr f, int mutOffset, int mutSize)
    {
        var td = mem.TypeDefOf(structType);
        if (td < 0) return true;
        foreach (var rf in mem.FieldsOf(td, structType))
        {
            if (rf.IsStatic || mem.FieldRef(rf, structType) is not { } fr) continue;
            if (fr.Name == f.Field.Name)
            {
                var fSize = Math.Max(1, mem.ValueSize(f.Type ?? mem.FieldType(rf, structType)));
                return rf.Offset < mutOffset + mutSize && mutOffset < rf.Offset + fSize;
            }
        }
        return true;
    }
}
