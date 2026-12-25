using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class RegisterTracker
{
    /// <summary>
    /// Spills live-out registers to typed locals so successor blocks observe the same values (one local per register
    /// and type). Stable values are additionally recorded as-is so agreeing successors can re-create them. Must be
    /// called before the block's terminating branch is emitted (CIL stack is empty at every branch).
    /// </summary>
    public void SpillLiveOut(EmitContext ctx, NativeBlock block)
    {
        if (!_currentEntryReachable && _inlinedBlocks.Contains(block) && _exit.ContainsKey(block))
            return;
        Slots?.SaveExit(block);
        _exitRspDelta[block] = RspDelta;
        var exit = _exit[block] = [];
        if (!_exitSpills.TryGetValue(block, out var blockSpills))
            _exitSpills[block] = blockSpills = [];
        Dictionary<CilLocalVariable, CilInstruction>? scalarStores = null;
        foreach (var r in block.LiveOut)
        {
            if (!_regs.TryGetValue(r, out var e)) continue;
            exit[r] = e;
            if (e is PackedFloatsExpr pf)
            {
                var single = pf.Type ?? corlib.Single;
                var pair = block.Successors
                    .Select(s => _entryFloatPairs.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var ep) ? ep : default((CilLocalVariable Lo, CilLocalVariable Hi)?))
                    .FirstOrDefault(p => p is not null) ?? SpillFloatPairFor(r, single);
                if (pf.Lane0 is not LocalExpr l0 || l0.Local != pair.Lo)
                {
                    Expr.EmitAs(ctx, pf.Lane0, pair.Lo.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Lo);
                }
                if (pf.Lane1 is not LocalExpr l1 || l1.Local != pair.Hi)
                {
                    Expr.EmitAs(ctx, pf.Lane1, pair.Hi.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Hi);
                }
                exit[r] = _regs[r] = new PackedFloatsExpr(new LocalExpr(pair.Lo), new LocalExpr(pair.Hi), single);
                continue;
            }
            if (e is PackedFloat4Expr pf4)
            {
                var single = pf4.Type ?? corlib.Single;
                if (block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null) is { } targetStruct
                    && Expr.KindOf(targetStruct.VariableType) == ValueKind.Struct
                    && Mem is not null && Mem.ValueSize(targetStruct.VariableType) == 16
                    && PackedFloatHelpers.TryStorePackedFloat4ToStructLocal(ctx, Mem, targetStruct, pf4))
                {
                    exit[r] = _regs[r] = new LocalExpr(targetStruct);
                    continue;
                }
                var quad = block.Successors
                    .Select(s => _entryFloat4s.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var eq)
                        ? eq
                        : default((CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)?))
                    .FirstOrDefault(q => q is not null) ?? SpillFloat4For(r, single);
                var srcLanes = new[] { pf4.Lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3 };
                var dstLocals = new[] { quad.L0, quad.L1, quad.L2, quad.L3 };
                for (var li = 0; li < 4; li++)
                {
                    if (srcLanes[li] is not LocalExpr ll || ll.Local != dstLocals[li])
                    {
                        Expr.EmitAs(ctx, srcLanes[li], dstLocals[li].VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, dstLocals[li]);
                    }
                }
                exit[r] = _regs[r] = new PackedFloat4Expr(
                    new LocalExpr(quad.L0), new LocalExpr(quad.L1),
                    new LocalExpr(quad.L2), new LocalExpr(quad.L3), single);
                continue;
            }
            if (e.Kind == ValueKind.Struct && Mem is not null && e.Type is not null && Mem.ValueSize(e.Type) == 16
                && block.Successors.Select(s => _entryFloat4s.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var eq)
                    ? eq
                    : default((CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)?))
                    .FirstOrDefault(q => q is not null) is { } entryQuad
                && PackedFloatHelpers.TryStoreStructToFloat4Locals(ctx, Mem, e, entryQuad))
            {
                exit[r] = _regs[r] = new PackedFloat4Expr(
                    new LocalExpr(entryQuad.L0), new LocalExpr(entryQuad.L1),
                    new LocalExpr(entryQuad.L2), new LocalExpr(entryQuad.L3), corlib.Single);
                continue;
            }
            if (e is PackedIntsExpr pi)
            {
                var pair = block.Successors
                    .Select(s => _entryIntPairs.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var ep) ? ep : default((CilLocalVariable Lo, CilLocalVariable Hi)?))
                    .FirstOrDefault(p => p is not null) ?? SpillIntPairFor(r);
                if (pi.Lo is not LocalExpr l0 || l0.Local != pair.Lo)
                {
                    Expr.EmitAs(ctx, pi.Lo, pair.Lo.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Lo);
                }
                if (pi.Hi is not LocalExpr l1 || l1.Local != pair.Hi)
                {
                    Expr.EmitAs(ctx, pi.Hi, pair.Hi.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Hi);
                }
                exit[r] = _regs[r] = new PackedIntsExpr(new LocalExpr(pair.Lo), new LocalExpr(pair.Hi));
                continue;
            }
            if (e is PackedLanesExpr pl || TryProjectPackedZero(block, r, e, out pl))
            {
                var spilledParts = new PackedLane[pl.Parts.Count];
                for (var i = 0; i < pl.Parts.Count; i++)
                {
                    var part = pl.Parts[i];
                    if (!IsStorable(part.Value))
                    {
                        spilledParts[i] = part;
                        continue;
                    }
                    var laneLocal = SpillLaneLocalFor(r, pl.TotalSize, part, SpillType(part.Value));
                    if (part.Value is not LocalExpr plLocal || plLocal.Local != laneLocal)
                    {
                        Expr.EmitAs(ctx, part.Value, laneLocal.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, laneLocal);
                    }
                    spilledParts[i] = new PackedLane(part.Offset, part.Width, new LocalExpr(laneLocal));
                }
                exit[r] = _regs[r] = new PackedLanesExpr(spilledParts, pl.TotalSize);
                continue;
            }
            if (!IsStorable(e)) { continue; }
            if (e is NewObjExpr { IsMaterialized: false } pendingAlloc
                && !block.Successors.Any(s => _entryLocals.GetValueOrDefault(s)?.ContainsKey(r) == true))
            {
                _pendingNewObjExits[(block, r)] = (ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null, pendingAlloc);
                exit[r] = pendingAlloc;
                continue;
            }
            var type = SpillType(e);
            // A successor lifted earlier (loop header via back edge) already reads a specific local for r: store into
            // that one, even if this value has another width (mov ebx, 1 … add rbx, 2), or the loop never sees updates.
            var local = block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null)
                        ?? SpillLocalFor(r, type);
            var anchor = ctx.IL.Count > 0 ? ctx.IL[^1] : null;
            CilInstruction? stlocInstr = null;
            if (!(e is LocalExpr le && le.Local == local))
            {
                if (e is ConvExpr { Type.ElementType: ElementType.I8,
                        Operand: LocalExpr { Type.ElementType: ElementType.I4 } source } conversion
                    && scalarStores?.TryGetValue(source.Local, out var overwrite) == true)
                {
                    var snapshot = NewLocal(source.Type);
                    var insertAt = IndexOfRef(ctx.IL, overwrite);
                    ctx.IL.Insert(insertAt, new CilInstruction(CilOpCodes.Ldloc, source.Local));
                    ctx.IL.Insert(insertAt + 1, new CilInstruction(CilOpCodes.Stloc, snapshot));
                    e = new ConvExpr(new LocalExpr(snapshot), conversion.Type);
                }
                var emitExpr = e;
                if (e.Kind == ValueKind.Struct && Expr.KindOf(local.VariableType) is ValueKind.I4 or ValueKind.R4 && Mem is not null
                    && TryExtractFirstField(Mem, e, local.VariableType) is { } firstField)
                {
                    emitExpr = firstField;
                }
                Expr.EmitAs(ctx, emitExpr, local.VariableType);
                stlocInstr = ctx.IL.Add(CilOpCodes.Stloc, local);
                if (local.VariableType.ElementType == ElementType.I4)
                    (scalarStores ??= []).TryAdd(local, stlocInstr);
            }
            if (!blockSpills.TryGetValue(r, out var recList))
                blockSpills[r] = recList = [];
            if (stlocInstr is not null || recList.Count == 0 || recList[^1].Local != local)
            {
                recList.Add(new SpillRecord(local, stlocInstr, anchor, e, ctx.IL));
                RecordSpillOrigin(local, e);
            }
            if (!IsRematerializable(e)) exit[r] = _regs[r] = new LocalExpr(local);
        }
        SaveSlots(ctx, block);
    }

    private void SaveSlots(EmitContext ctx, NativeBlock block)
    {
        if (AllowDeferredJoins && _inlinedBlocks.Contains(block))
            MergeInlinedEntrySlotExit(block);
        if (_exitSlotRecords.ContainsKey(block)) return;

        foreach (var s in block.Successors)
        {
            if (!_entrySlotLocals.TryGetValue(s, out var entryMap)) continue;
            foreach (var (k, phiLocal) in entryMap)
            {
                if (!_slots.TryGetValue(k, out var val) || !IsStorable(val) || val is NativeExpr) continue;
                if (val is LocalExpr le && le.Local == phiLocal) continue;
                if (ChooseSlotPhiType([new LocalExpr(phiLocal), val]) is null) continue;
                EmitSlotPhiValue(ctx, val, phiLocal.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, phiLocal); NotePhiStore(phiLocal);
                RecordLocalProvenance(phiLocal, val);
                _slots[k] = new LocalExpr(phiLocal);
                _slotLocals[k] = phiLocal;
                _slotProvenance[k] = GetLocalProvenance(phiLocal);
                _slotArgs.Remove(k);
            }
        }

        var minKey = -RspDelta;
        var snapSlots = _slots.Where(kv => kv.Key >= minKey).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapWidths = _slotWidths.Where(kv => kv.Key >= minKey).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapLocals = _slotLocals.Where(kv => kv.Key >= minKey).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapArgs = _slotArgs.Where(kv => kv.Key >= minKey).ToDictionary(kv => kv.Key, kv => kv.Value);
        var snapProvenance = _slotProvenance.Where(kv => kv.Key >= minKey).ToDictionary(kv => kv.Key, kv => kv.Value);
        _exitSlotRecords[block] = new SlotExitRecord(snapSlots, snapWidths, snapLocals, snapArgs, snapProvenance, ctx, ctx.IL.Count > 0 ? ctx.IL[^1] : null);
    }

    private void MaterializePendingJoinPredecessors(List<NativeBlock> preds, Register r)
    {
        foreach (var pred in preds)
        {
            if (!_pendingNewObjExits.TryGetValue((pred, r), out var pe) || pe.Pending.IsMaterialized) continue;
            var local = SpillLocalFor(r, pe.Pending.Type);
            MaterializePendingNewObjExit(pred, r, local);
        }
    }

    private void MaterializePendingNewObjExit(NativeBlock pred, Register r, CilLocalVariable target)
    {
        if (!_pendingNewObjExits.TryGetValue((pred, r), out var pe)) return;
        if (_pendingNewObjParents.Remove(pe.Pending, out var parents))
        {
            foreach (var (gp, gr) in parents)
                MaterializePendingNewObjExit(gp, gr, target);
            var localExpr = new LocalExpr(target);
            if (_exit.TryGetValue(pred, out var exitMap)) exitMap[r] = localExpr;
            if (!_exitSpills.TryGetValue(pred, out var blockSpills))
                _exitSpills[pred] = blockSpills = [];
            if (!blockSpills.TryGetValue(r, out var recList))
                blockSpills[r] = recList = [];
            recList.Add(new SpillRecord(target, null, pe.Anchor, localExpr, pe.Ctx.IL));
            _pendingNewObjExits.Remove((pred, r));
            return;
        }
        var tempBody = new CilMethodBody();
        var tempCtx = new EmitContext(tempBody.Instructions, pe.Ctx.Module, pe.Ctx.Intrinsics)
        {
            Log = pe.Ctx.Log,
            InfoLog = pe.Ctx.InfoLog,
        };
        var mat = pe.Pending.MaterializeInto(tempCtx, target);
        if (tempBody.Instructions.Count > 0)
            InsertAfter(pe.Ctx.IL, pe.Anchor, [.. tempBody.Instructions]);
        var stloc = tempBody.Instructions.Count > 0 ? tempBody.Instructions[^1] : null;
        if (_exit.TryGetValue(pred, out var predExit)) predExit[r] = mat;
        if (!_exitSpills.TryGetValue(pred, out var spills))
            _exitSpills[pred] = spills = [];
        if (!spills.TryGetValue(r, out var recs))
            spills[r] = recs = [];
        recs.Add(new SpillRecord(mat.Local, stloc, pe.Anchor, pe.Pending, pe.Ctx.IL));
        _pendingNewObjExits.Remove((pred, r));
    }

    private void RestoreSlots(NativeBlock block, List<NativeBlock> preds, bool allDone)
    {
        // Slots at or above the entry RSP are this function's home area: the shadow space of the incoming arguments
        // and the `this` a prologue spills there. A frame adjustment never moves them, so the argument a read returns
        // is the same on every path — including blocks the CFG reaches without a listed predecessor (jump-table
        // targets, shared epilogues). Ordinary values and locals are not kept: the home area doubles as scratch space
        // (`mov [rsp+18h],eax` spills a temporary into it), so carrying those across a join would resurrect a dead
        // store, and a stale temporary changes the shape of the lifted body. Frame-local slots below the entry RSP
        // stay path dependent and are rebuilt from the predecessor records.
        var homeSlots = _slots.Where(kv => kv.Key >= 0 && kv.Value is ArgExpr).ToDictionary(kv => kv.Key, kv => kv.Value);
        var homeArgs = _slotArgs.Where(kv => kv.Key >= 0).ToDictionary(kv => kv.Key, kv => kv.Value);
        _slots.Clear();
        _slotWidths.Clear();
        _slotLocals.Clear();
        _slotArgs.Clear();
        _slotProvenance.Clear();
        void KeepHomeSlots()
        {
            if (!KeepHomeSlotsEnabled) return;
            foreach (var (k, v) in homeSlots) _slots.TryAdd(k, v);
            foreach (var (k, v) in homeArgs) _slotArgs.TryAdd(k, v);
            // Home-slot provenance: a descriptor marker written to a home slot on
            // every recorded path (agreeing identity, never poisoned by a
            // disagreeing write) is restored even when this block has no
            // predecessor record for the slot. Disagreement declined at merge
            // time and restores nothing.
            foreach (var (k, provenance) in _homeSlotProvenance)
                if (ExcludedDeferredJoins?.Contains(new(block.Va, Register.None, k)) != true
                    && provenance.Marker is { } marker && _slots.TryAdd(k, marker))
                    _slotProvenance[k] = provenance;
        }

        var records = preds
            .Where(_exitSlotRecords.ContainsKey)
            .Select(p => _exitSlotRecords[p])
            .ToList();
        if (records.Count == 0)
        {
            KeepHomeSlots();
            return;
        }

        if (records.Count == 1)
        {
            var rec = records[0];
            foreach (var (k, v) in rec.Slots)
                if (allDone || v is not MarkerExpr || TryDeferEntrySlot(block, k, v, records.Count)) _slots[k] = v;
            foreach (var (k, w) in rec.SlotWidths)
                if (_slots.TryGetValue(k, out var slotVal) && (allDone || w == 2 && TryDeferSlotWidth(block, k, w, slotVal)))
                    _slotWidths[k] = w;
            foreach (var (k, l) in rec.SlotLocals) _slotLocals[k] = l;
            foreach (var (k, a) in rec.SlotArgs) _slotArgs[k] = a;
            foreach (var (k, provenance) in rec.SlotProvenance)
                if (_slots.ContainsKey(k)) _slotProvenance[k] = provenance;

            if (!allDone)
            {
                var entryMap = _entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [];
                foreach (var k in rec.Slots.Keys.Where(k => k >= -RspDelta))
                {
                    if (rec.Slots[k] is LocalExpr le)
                        entryMap[k] = le.Local;
                }
            }
            KeepHomeSlots();
            return;
        }

        KeepHomeSlots();
        var minKey = -RspDelta;
        // Ceiling detail: frame slots present on some predecessors only cannot
        // join; count them by presence fraction and value kind.
        if (ShapeCounters.Enabled)
            foreach (var k in records.SelectMany(r => r.Slots.Keys).Distinct().Where(k => k >= minKey))
            {
                var present = records.Count(r => r.Slots.ContainsKey(k));
                if (present < records.Count)
                    ShapeCounters.Hit(
                        $"slot-phi-missing:present{present}of{records.Count}:kind{records.First(r => r.Slots.ContainsKey(k)).Slots[k].Kind}"
                        + $":key{(k < 0 ? "neg" : k < 0x20 ? "shadow" : k < 0x100 ? "frame" : "high")}"
                        + $":preds{Math.Min(preds.Count, 8)}");
            }
        var commonKeys = records[0].Slots.Keys
            .Where(k => k >= minKey && records.All(r => r.Slots.ContainsKey(k)))
            .ToList();

        foreach (var k in commonKeys)
        {
            var vals = records.Select(r => r.Slots[k]).ToList();
            var first = vals[0];
            if (vals.All(v => SameValue(v, first)))
            {
                if (!allDone && first is MarkerExpr && !TryDeferEntrySlot(block, k, first, records.Count)) continue;
                _slots[k] = first;
                if (allDone && records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                    && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var commonWidth])
                    _slotWidths[k] = commonWidth;
                if (records.All(r => r.SlotLocals.ContainsKey(k))
                    && records.Select(r => r.SlotLocals[k]).Distinct().ToList() is [var commonLocal])
                    _slotLocals[k] = commonLocal;
                if (records.All(r => r.SlotArgs.ContainsKey(k))
                    && records.Select(r => r.SlotArgs[k]).Distinct().ToList() is [var commonArg])
                    _slotArgs[k] = commonArg;
                if (!allDone && first is LocalExpr le)
                    (_entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [])[k] = le.Local;
                _slotProvenance[k] = records
                    .Select(r => r.SlotProvenance.GetValueOrDefault(k, ValueProvenance.Of(r.Slots[k], this)))
                    .Aggregate(ValueProvenance.Merge);
                continue;
            }

            // Differing expressions with agreeing marker provenance (same descriptor
            // identity on every predecessor) restore the marker; disagreeing
            // provenance declines below to residue.
            var mergedProvenance = records
                .Select(r => r.SlotProvenance.GetValueOrDefault(k, ValueProvenance.Of(r.Slots[k], this)))
                .Aggregate(ValueProvenance.Merge);
            if (allDone && mergedProvenance.Marker is { } slotMarker)
            {
                _slots[k] = slotMarker;
                _slotProvenance[k] = mergedProvenance;
                continue;
            }

            // On x64, restrict differing stack values to scalar slots (and, outside iterator
            // bodies, reference slots of one type, possibly mixed with a null constant on
            // some predecessor) with all incoming states present.
            var scalarUniform = first.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
                && vals.All(v => v.Kind == first.Kind);
            var refNonNull = vals.Where(v => v is not ConstExpr).Select(v => v.Type).OfType<TypeSignature>().Distinct(SignatureComparer.Default).Count();
            var hasNullRefType = vals.Any(v => v is not ConstExpr && v.Type is null);
            // Differing reference types do not join into an object phi local:
            // downstream typed uses then decline
            // and residue grows. Their per-arm types stay in provenance union
            // for consumers that can answer for every arm.
            var refUniform = KeepHomeSlotsEnabled
                && vals.Any(v => v.Kind == ValueKind.Ref)
                && vals.All(v => v.Kind == ValueKind.Ref || v is ConstExpr { Value: 0 })
                && refNonNull + (hasNullRefType ? 1 : 0) <= 1;
            // Differing scalar kinds in one slot (int bits on one arm, double
            // bits on another) join as an integer bits local of the slot
            // width: every arm's bits are exact, and a later typed read
            // reinterprets the same bits. Reference arms never join this way.
            var scalarBitsWidth = records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var bitsWidth]
                && vals.All(v => v.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
                && (bitsWidth == 8 || bitsWidth == 4 && vals.All(v => v.Kind is ValueKind.I4 or ValueKind.R4))
                ? bitsWidth : 0;
            if (ArgumentLocations.Abi != NativeAbi.Win32
                && (!allDone || !(scalarUniform || refUniform || scalarBitsWidth > 0)))
            {
                ShapeCounters.Hit(
                    $"slot-phi-decline:{(!allDone ? "not-all-done" : "kind-mix")}"
                    + $":kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}"
                    + $":types{vals.Select(v => v.Type?.FullName).Where(t => t is not null).Distinct().Count()}");
                continue;
            }

            if (vals.All(v => v is PackedFloatsExpr))
            {
                var pairs = vals.Cast<PackedFloatsExpr>().ToList();
                var single = pairs[0].Type ?? corlib.Single;
                var lo = NewLocal(single);
                var hi = NewLocal(single);
                foreach (var rec in records)
                {
                    var pf = (PackedFloatsExpr)rec.Slots[k];
                    SpliceSlotPhiStore(rec, pf.Lane0, lo);
                    SpliceSlotPhiStore(rec, pf.Lane1, hi);
                }
                _slots[k] = new PackedFloatsExpr(new LocalExpr(lo), new LocalExpr(hi), single);
                continue;
            }

            if (vals.All(v => v is PackedFloat4Expr))
            {
                var quads = vals.Cast<PackedFloat4Expr>().ToList();
                var single = quads[0].Type ?? corlib.Single;
                var l0 = NewLocal(single);
                var l1 = NewLocal(single);
                var l2 = NewLocal(single);
                var l3 = NewLocal(single);
                foreach (var rec in records)
                {
                    var pf4 = (PackedFloat4Expr)rec.Slots[k];
                    SpliceSlotPhiStore(rec, pf4.Lane0, l0);
                    SpliceSlotPhiStore(rec, pf4.Lane1, l1);
                    SpliceSlotPhiStore(rec, pf4.Lane2, l2);
                    SpliceSlotPhiStore(rec, pf4.Lane3, l3);
                }
                _slots[k] = new PackedFloat4Expr(new LocalExpr(l0), new LocalExpr(l1), new LocalExpr(l2), new LocalExpr(l3), single);
                continue;
            }

            if (vals.All(v => v is PackedIntsExpr))
            {
                var pairs = vals.Cast<PackedIntsExpr>().ToList();
                var lo = NewLocal(corlib.Int32);
                var hi = NewLocal(corlib.Int32);
                foreach (var rec in records)
                {
                    var pi = (PackedIntsExpr)rec.Slots[k];
                    SpliceSlotPhiStore(rec, pi.Lo, lo);
                    SpliceSlotPhiStore(rec, pi.Hi, hi);
                }
                _slots[k] = new PackedIntsExpr(new LocalExpr(lo), new LocalExpr(hi));
                continue;
            }

            if (!vals.All(v => IsStorable(v) && v is not NativeExpr))
                ShapeCounters.Hit(
                    $"slot-phi-decline:not-storable:kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}"
                    + $":native{(vals.Any(v => v is NativeExpr) ? "yes" : "no")}");
            if (vals.All(v => IsStorable(v) && v is not NativeExpr))
            {
                var phiType = scalarBitsWidth > 0 && !scalarUniform
                    ? scalarBitsWidth == 8 ? corlib.Int64 : corlib.Int32
                    : ChooseSlotPhiType(vals);
                if (scalarBitsWidth > 0 && !scalarUniform && phiType is not null)
                    ShapeCounters.Hit($"slot-phi-scalar-bits:width{scalarBitsWidth}:kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}");
                if (phiType is null)
                {
                    ShapeCounters.Hit(
                        $"slot-phi-decline:no-phi-type:kinds{string.Join("+", vals.Select(v => v.Kind.ToString()).Distinct().Order())}");
                    continue;
                }
                var phiLocal = NewLocal(phiType);
                (_entrySlotLocals.TryGetValue(block, out var em) ? em : _entrySlotLocals[block] = [])[k] = phiLocal;
                foreach (var rec in records)
                {
                    var val = rec.Slots[k];
                    if (val is LocalExpr le && le.Local == phiLocal) continue;
                    SpliceSlotPhiStore(rec, val, phiLocal);
                }
                _slots[k] = new LocalExpr(phiLocal);
                _slotLocals[k] = phiLocal;
                RecordPhiProvenance(phiLocal, vals);
                _slotProvenance[k] = GetLocalProvenance(phiLocal);
                if (records.All(r => r.SlotWidths.TryGetValue(k, out var w) && w > 0)
                    && records.Select(r => r.SlotWidths[k]).Distinct().ToList() is [var phiWidth])
                    _slotWidths[k] = phiWidth;
            }
        }
    }

    private TypeSignature? ChooseSlotPhiType(IReadOnlyList<Expr> vals) =>
        JoinPhiHelpers.ChooseSlotPhiType(vals, corlib, Mem);

    private List<CilInstruction> SpliceSlotPhiStore(SlotExitRecord rec, Expr val, CilLocalVariable phiLocal)
    {
        var tempBody = new CilMethodBody();
        var tempCtx = new EmitContext(tempBody.Instructions, rec.Ctx.Module, rec.Ctx.Intrinsics)
        {
            Log = rec.Ctx.Log,
            InfoLog = rec.Ctx.InfoLog,
        };
        EmitSlotPhiValue(tempCtx, val, phiLocal.VariableType);
        tempBody.Instructions.Add(CilOpCodes.Stloc, phiLocal); NotePhiStore(phiLocal);
        var instrs = tempBody.Instructions.ToArray();
        InsertAfter(rec.Ctx.IL, rec.Anchor, instrs);
        if (instrs.Length > 0) rec.Anchor = instrs[^1];
        return [.. instrs];
    }

    private static void EmitSlotPhiValue(EmitContext ctx, Expr val, TypeSignature targetType) =>
        JoinPhiHelpers.EmitPhiValue(ctx, val, targetType);

}
