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
    /// Checks every deferred join decision against all predecessors' exit records.
    /// A predecessor with no exit record (padding, or inlined into another block) fails
    /// validation, so the caller can retry without the contradicted assumptions.
    /// </summary>
    internal bool ValidateDeferredJoins(Action<string>? onConflict = null, ISet<DeferredJoinSite>? rejected = null,
        IDictionary<DeferredJoinSite, TypeSignature>? inferredTypes = null)
    {
        var valid = true;
        foreach (var (block, reg, value) in _deferredJoins)
            foreach (var pred in block.Predecessors.Where(p => p.IsEntryReachable))
            {
                var actual = _exit.GetValueOrDefault(pred)?.GetValueOrDefault(reg)
                    ?? _inlineEdgeInputs.GetValueOrDefault((pred, block))?.GetValueOrDefault(reg);
                if (CanDeferMethodInfo(value)
                    ? _inlinedBlocks.Contains(pred) || !AreStructurallyEqual(value,
                        _inlineMethodInfoInputs.TryGetValue((pred, block), out var edge)
                            ? edge.Registers.GetValueOrDefault(reg) : actual)
                    : !MatchesDeferredRegister(value, actual))
                {
                    onConflict?.Invoke($"Deferred register {reg} at 0x{block.Va:X} disagrees with predecessor 0x{pred.Va:X}.");
                    if (rejected is null) return false;
                    var site = new DeferredJoinSite(block.Va, reg);
                    rejected.Add(site);
                    if (inferredTypes is not null
                        && value is ConstExpr { Value: 0 }
                        && actual is { Kind: ValueKind.Ref, Type: { } refType })
                        inferredTypes[site] = refType;
                    valid = false;
                    break;
                }
            }
        foreach (var (block, key, value) in _deferredEntrySlots)
            foreach (var pred in block.Predecessors)
                if (!AreStructurallyEqual(value, EntrySlotExit(pred, block, key)))
                {
                    onConflict?.Invoke($"Deferred stack slot {key} at 0x{block.Va:X} disagrees with predecessor 0x{pred.Va:X}.");
                    if (rejected is null) return false;
                    rejected.Add(new(block.Va, Register.None, key));
                    valid = false;
                    break;
                }
        foreach (var (join, guard, success, local, type, guardSeq) in _tentativeNarrowedJoins)
        {
            var reason = TentativeNarrowingDecline(join, guard, success, local, type, guardSeq);
            if (reason is null)
            {
                ShapeCounters.Hit("narrowed-type:join-dominance-local-validated");
                continue;
            }
            ShapeCounters.Hit($"narrowed-type:join-dominance-local-rejected:{reason}");
            onConflict?.Invoke($"Tentative local narrowing at 0x{join.Va:X} failed validation ({reason}).");
            if (rejected is null) return false;
            rejected.Add(new(join.Va, Register.None, 0, body.LocalVariables.IndexOf(local)));
            valid = false;
        }
        foreach (var (block, key, local) in _tentativeSlotReads)
        {
            var reason = TentativeSlotReadDecline(key, local);
            if (reason is null)
            {
                ShapeCounters.Hit("orphan-slot-recover:validated");
                continue;
            }
            ShapeCounters.Hit($"orphan-slot-recover:rejected:{reason}");
            onConflict?.Invoke($"Tentative single-write slot read at 0x{block.Va:X} failed validation ({reason}).");
            if (rejected is null) return false;
            rejected.Add(new(block.Va, Register.None, key));
            valid = false;
        }
        foreach (var (block, key, width, expected) in _deferredSlotWidths)
            foreach (var pred in block.Predecessors.Where(p => p.IsEntryReachable))
            {
                var ok = _exitSlotRecords.TryGetValue(pred, out var predRec)
                    && predRec.SlotWidths.TryGetValue(key, out var predWidth)
                    && predWidth == width
                    && predRec.Slots.TryGetValue(key, out var predVal)
                    && (expected is LocalExpr ? predVal.Kind == expected.Kind : AreStructurallyEqual(expected, predVal));
                if (!ok)
                {
                    onConflict?.Invoke($"Deferred slot width {key} at 0x{block.Va:X} disagrees with predecessor 0x{pred.Va:X}.");
                    if (rejected is null) return false;
                    rejected.Add(new(block.Va, Register.None, key));
                    valid = false;
                    break;
                }
            }
        return valid;
    }

    /// <summary>
    /// Post-lift proof for a tentative local-identity dominance narrowing,
    /// by store analysis over the guarded region: no killing store to the
    /// local may sit on a path from the success block to the join, every
    /// region block must have been entered after the guard edge was
    /// recorded (killing stores are tracked only from then on, so an
    /// earlier-entered or never-entered region block leaves its stores
    /// unproven), and the local must never have been phi-stored. Returns
    /// the decline reason, or null when the no-store proof holds.
    /// </summary>
    private string? TentativeNarrowingDecline(NativeBlock join, NativeBlock guard, NativeBlock success,
        CilLocalVariable local, TypeSignature type, int guardSeq)
    {
        if (_phiStoredLocals.Contains(local)) return "phi-store";
        var preds = join.Predecessors.Where(p => p.IsEntryReachable).ToList();
        if (preds.Count == 0) return "snapshot";
        // Guarded region: blocks reachable from the success block without
        // passing the join that can still reach the join without passing it.
        var forward = new HashSet<NativeBlock>();
        var queue = new Queue<NativeBlock>();
        if (!ReferenceEquals(success, join)) { forward.Add(success); queue.Enqueue(success); }
        while (queue.Count > 0)
            foreach (var succ in queue.Dequeue().Successors)
                if (!ReferenceEquals(succ, join) && forward.Add(succ)) queue.Enqueue(succ);
        var backward = new HashSet<NativeBlock>();
        foreach (var pred in join.Predecessors)
            if (!ReferenceEquals(pred, join) && backward.Add(pred)) queue.Enqueue(pred);
        while (queue.Count > 0)
            foreach (var pred in queue.Dequeue().Predecessors)
                if (!ReferenceEquals(pred, join) && backward.Add(pred)) queue.Enqueue(pred);
        forward.IntersectWith(backward);
        if (forward.Any(block => !_blockEnterSeq.TryGetValue(block, out var seq) || seq <= guardSeq))
            return "region-order";
        if (_narrowedLocalKillingStores.Any(store => store.Local == local
                && (store.Block is null || forward.Contains(store.Block))))
            return "store";
        var origin = GetSpillOrigin(local);
        foreach (var block in forward)
            if (_exitSpills.TryGetValue(block, out var spills))
                foreach (var records in spills.Values)
                    foreach (var rec in records)
                    {
                        if (rec.Local != local) continue;
                        if (rec.Value is LocalExpr self && self.Local == local) continue;
                        if (origin is null || !AreStructurallyEqual(rec.Value, origin))
                            return "spill-record";
                    }
        return null;
    }

    private CilInstruction PhiStoreInstruction(CilLocalVariable local)
    {
        NotePhiStore(local);
        return new CilInstruction(CilOpCodes.Stloc, local);
    }

    private bool TryDeferSlotWidth(NativeBlock block, long key, int width, Expr value)
    {
        if (!AllowDeferredJoins || ArgumentLocations.Abi != NativeAbi.Win64 || width <= 0
            || ExcludedDeferredJoins?.Contains(new(block.Va, Register.None, key)) == true)
            return false;
        _deferredSlotWidths.Add((block, key, width, value));
        return true;
    }

    private static bool MatchesDeferredRegister(Expr expected, Expr? actual) => expected switch
    {
        PackedLanesExpr packed => ContainsPackedLanes(actual, packed),
        NewObjExpr merged => actual is NewObjExpr { IsMaterialized: false } actualNew
            && actualNew.Definition == merged.Definition
            && SignatureComparer.Default.Equals(actualNew.Type, merged.Type),
        _ => AreStructurallyEqual(expected, actual),
    };

    private Expr? EntrySlotExit(NativeBlock predecessor, NativeBlock target, long key)
    {
        if (_inlinedBlocks.Contains(predecessor))
            return _inlinedEntrySlotExits.GetValueOrDefault(predecessor)?.GetValueOrDefault(key);
        return _inlineMethodInfoInputs.TryGetValue((predecessor, target), out var edge)
            ? edge.Slots.GetValueOrDefault(key) : _exitSlotRecords.GetValueOrDefault(predecessor)?.Slots.GetValueOrDefault(key);
    }

    private bool TryDeferEntrySlot(NativeBlock block, long key, Expr value, int knownExits)
    {
        if (!AllowDeferredJoins || ArgumentLocations.Abi != NativeAbi.Win64 || block.Successors.Count == 0 || key < 8 || key % 8 != 0
            || ExcludedDeferredJoins?.Contains(new(block.Va, Register.None, key)) == true
            || value is not MarkerExpr { Marker: MarkerKind.MethodInfo, IsEntryMethodInfo: true } marker
            || knownExits != block.Predecessors.Count(_exit.ContainsKey)) return false;
        _deferredEntrySlots.Add((block, key, marker));
        return true;
    }

    private bool TryReconcileSpills(
        NativeBlock block,
        Register r,
        List<(NativeBlock Pred, List<SpillRecord>? Records)> predSpills,
        out CilLocalVariable unified)
    {
        unified = null!;
        var allRecs = predSpills.SelectMany(x => x.Records!).ToList();
        var distinctLocals = allRecs.Select(rec => rec.Local).Distinct().ToList();

        // A cleared register is the default value of a packed nullable. Keep the aggregate so a later
        // high-half read still sees its payload.
        if (distinctLocals.Where(l => l.VariableType is GenericInstanceTypeSignature g
                && g.GenericType.FullName == "System.Nullable`1").ToList() is [var nullable]
            && allRecs.All(rec => rec.Local == nullable || rec.Value is ConstExpr { Value: 0 }))
        {
            unified = NewLocal(nullable.VariableType);
            foreach (var rec in allRecs)
            {
                if (rec.Local == nullable)
                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                        new CilInstruction(CilOpCodes.Ldloc, nullable),
                        PhiStoreInstruction(unified));
                else
                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                        new CilInstruction(CilOpCodes.Ldloca, unified),
                        new CilInstruction(CilOpCodes.Initobj, Expr.TypeToken(unified.VariableType)));
            }
            return true;
        }

        // Rule A: All ValueKind.I4 locals (enum/bool/int32 mismatches across branches).
        if (distinctLocals.All(l => Expr.KindOf(l.VariableType) == ValueKind.I4))
        {
            unified = ChooseUnifiedI4Local(distinctLocals, allRecs);
            RetargetI4Records(block, r, predSpills, unified);
            return true;
        }

        // Rule B: Struct whose offset-0 field matches a scalar I4/R4 local (e.g. InputBinding vs KeyCode).
        if (Mem is not null)
        {
            var scalarLocals = distinctLocals.Where(l => Expr.KindOf(l.VariableType) is ValueKind.I4 or ValueKind.R4).ToList();
            var structLocals = distinctLocals.Where(l => Expr.KindOf(l.VariableType) == ValueKind.Struct).ToList();
            if (scalarLocals.Count > 0 && structLocals.Count > 0
                && scalarLocals.Count + structLocals.Count == distinctLocals.Count)
            {
                CilLocalVariable? phiLocal = null;
                if (scalarLocals.Count == 1)
                    phiLocal = scalarLocals[0];
                else if (scalarLocals.All(l => Expr.KindOf(l.VariableType) == ValueKind.I4))
                    phiLocal = ChooseUnifiedI4Local(scalarLocals, allRecs.Where(rec => Expr.KindOf(rec.Local.VariableType) == ValueKind.I4));

                if (phiLocal is not null)
                {
                    var phiKind = Expr.KindOf(phiLocal.VariableType);
                    var phiSize = Mem.ValueSize(phiLocal.VariableType);
                    var firstFields = new Dictionary<CilLocalVariable, FieldExpr>();
                    var allMatch = true;
                    foreach (var sl in structLocals)
                    {
                        if (Mem.TypeDefOf(sl.VariableType) is var std && std >= 0
                            && Mem.StructField(new LocalExpr(sl), std, 0, desiredSize: phiSize) is FieldExpr f0
                            && f0.Kind == phiKind)
                        {
                            firstFields[sl] = f0;
                        }
                        else
                        {
                            allMatch = false;
                            break;
                        }
                    }
                    if (allMatch)
                    {
                        foreach (var (pred, recs) in predSpills)
                        {
                            if (recs is null) continue;
                            for (var i = 0; i < recs.Count; i++)
                            {
                                var rec = recs[i];
                                if (rec.Local == phiLocal) continue;
                                var canRetargetInPlace = !pred.Successors.Any(s =>
                                    s != block && _entryLocals.TryGetValue(s, out var em) && em.TryGetValue(r, out var sl) && sl == rec.Local);
                                if (firstFields.TryGetValue(rec.Local, out var f0))
                                {
                                    if (rec.Stloc is not null && canRetargetInPlace)
                                    {
                                        var idx = IndexOfRef(rec.Instructions, rec.Stloc);
                                        if (idx >= 0)
                                        {
                                            rec.Instructions.Insert(idx, new CilInstruction(CilOpCodes.Ldfld, f0.Field));
                                            rec.Stloc.Operand = phiLocal; NotePhiStore(phiLocal);
                                            recs[i] = rec with { Local = phiLocal };
                                            continue;
                                        }
                                    }
                                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                                        new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                                        new CilInstruction(CilOpCodes.Ldfld, f0.Field),
                                        PhiStoreInstruction(phiLocal));
                                    recs[i] = rec with { Local = phiLocal };
                                }
                                else if (rec.Stloc is not null && canRetargetInPlace)
                                {
                                    rec.Stloc.Operand = phiLocal; NotePhiStore(phiLocal);
                                    recs[i] = rec with { Local = phiLocal };
                                }
                                else
                                {
                                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                                        new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                                        PhiStoreInstruction(phiLocal));
                                    recs[i] = rec with { Local = phiLocal };
                                }
                            }
                        }
                        unified = phiLocal;
                        return true;
                    }
                }
            }
        }

        // Rule C: Ref local + ConstExpr(0) null spill.
        // A managed by-reference local holds an address. The object-reference rules
        // below may store null or reinterpret raw bits as an object, neither of
        // which produces a managed address of the pointee type.
        if (distinctLocals.Any(l => l.VariableType is ByReferenceTypeSignature)) return false;
        var refLocals = distinctLocals.Where(l => Expr.KindOf(l.VariableType) == ValueKind.Ref).ToList();
        if (refLocals.Count == 1)
        {
            var refLocal = refLocals[0];
            if (allRecs.All(rec => rec.Local == refLocal || rec.Value is ConstExpr { Value: 0 }))
            {
                foreach (var (_, recs) in predSpills)
                {
                    if (recs is null) continue;
                    for (var i = 0; i < recs.Count; i++)
                    {
                        var rec = recs[i];
                        if (rec.Local == refLocal) continue;
                        InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                            new CilInstruction(CilOpCodes.Ldnull),
                            PhiStoreInstruction(refLocal));
                        recs[i] = rec with { Local = refLocal };
                    }
                }
                unified = refLocal;
                return true;
            }
        }

        // Rule D: several reference locals of one type (plus optional null spills): unify into a
        // fresh phi local, copying each predecessor's spill into it. Outside iterator bodies only,
        // for the same reason as the home-slot carve-out.
        if (KeepHomeSlotsEnabled && refLocals.Count > 1
            && refLocals.All(l => SignatureComparer.Default.Equals(l.VariableType, refLocals[0].VariableType))
            && allRecs.All(rec => refLocals.Contains(rec.Local) || rec.Value is ConstExpr { Value: 0 }))
        {
            var phiLocal = NewLocal(refLocals[0].VariableType);
            foreach (var (_, recs) in predSpills)
            {
                if (recs is null) continue;
                for (var i = 0; i < recs.Count; i++)
                {
                    var rec = recs[i];
                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                        rec.Value is ConstExpr { Value: 0 } ? new CilInstruction(CilOpCodes.Ldnull) : new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                        PhiStoreInstruction(phiLocal));
                    recs[i] = rec with { Local = phiLocal };
                }
            }
            unified = phiLocal;
            return true;
        }

        // Rule E: a single reference local joins with integral spills — the same register
        // carried a reference on one path and an integer on another. The reference local is
        // the unified value; integral predecessors are spliced through the standard phi
        // conversion, which reinterprets their bits as the reference type (the register
        // held exactly those bits). Outside iterator bodies, as for Rule D. Excluded when
        // the reference type still contains generic parameters: downstream uses may
        // require the parameter type itself, which a reinterpreted integral predecessor
        // cannot supply (it would surface as an object-typed argument there).
        if (KeepHomeSlotsEnabled && refLocals.Count == 1
            && !ContainsGenericParameter(refLocals[0].VariableType)
            && distinctLocals.All(l => Expr.KindOf(l.VariableType) is ValueKind.Ref or ValueKind.I4 or ValueKind.I8)
            && allRecs.All(rec => rec.Local == refLocals[0] || rec.Value is LocalExpr || rec.Value is ConstExpr { Value: 0 })
            && predSpills.All(x => _exitSlotRecords.ContainsKey(x.Pred)))
        {
            var unifiedLocal = refLocals[0];
            foreach (var (pred, recs) in predSpills)
            {
                if (recs is null) continue;
                var srcCtx = _exitSlotRecords[pred].Ctx;
                for (var i = 0; i < recs.Count; i++)
                {
                    var rec = recs[i];
                    if (rec.Local == unifiedLocal) continue;
                    var tempBody = new CilMethodBody();
                    var tempCtx = new EmitContext(tempBody.Instructions, srcCtx.Module, srcCtx.Intrinsics)
                    {
                        Log = srcCtx.Log,
                        InfoLog = srcCtx.InfoLog,
                    };
                    JoinPhiHelpers.EmitPhiValue(tempCtx, new LocalExpr(rec.Local), unifiedLocal.VariableType);
                    tempBody.Instructions.Add(PhiStoreInstruction(unifiedLocal));
                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor, [.. tempBody.Instructions]);
                    recs[i] = rec with { Local = unifiedLocal };
                }
            }
            unified = unifiedLocal;
            return true;
        }

        return false;
    }

    private static bool ContainsGenericParameter(TypeSignature? type) => type switch
    {
        GenericParameterSignature => true,
        GenericInstanceTypeSignature generic => generic.TypeArguments.Any(ContainsGenericParameter),
        SzArrayTypeSignature array => ContainsGenericParameter(array.BaseType),
        ByReferenceTypeSignature byRef => ContainsGenericParameter(byRef.BaseType),
        PointerTypeSignature pointer => ContainsGenericParameter(pointer.BaseType),
        _ => false,
    };

    private CilLocalVariable ChooseUnifiedI4Local(List<CilLocalVariable> distinctLocals, IEnumerable<SpillRecord> records) =>
        JoinPhiHelpers.ChooseUnifiedI4Local(distinctLocals, records.Select(rec => (rec.Local, rec.Value)), Mem);

    private void RetargetI4Records(
        NativeBlock block,
        Register r,
        List<(NativeBlock Pred, List<SpillRecord>? Records)> predSpills,
        CilLocalVariable unified)
    {
        foreach (var (pred, recs) in predSpills)
        {
            if (recs is null) continue;
            for (var i = 0; i < recs.Count; i++)
            {
                var rec = recs[i];
                if (rec.Local == unified) continue;
                var canRetargetInPlace = !pred.Successors.Any(s =>
                    s != block && _entryLocals.TryGetValue(s, out var em) && em.TryGetValue(r, out var sl) && sl == rec.Local);
                if (rec.Stloc is not null && canRetargetInPlace)
                {
                    rec.Stloc.Operand = unified; NotePhiStore(unified);
                    recs[i] = rec with { Local = unified };
                }
                else
                {
                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                        new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                        PhiStoreInstruction(unified));
                    recs[i] = rec with { Local = unified };
                }
            }
        }
    }

    private static int IndexOfRef(CilInstructionCollection list, CilInstruction item)
    {
        for (var i = 0; i < list.Count; i++)
            if (ReferenceEquals(list[i], item)) return i;
        return -1;
    }

    private static void InsertAfter(CilInstructionCollection list, CilInstruction? anchor, params CilInstruction[] instrs)
    {
        var idx = anchor is null ? 0 : IndexOfRef(list, anchor) + 1;
        if (idx <= 0 && anchor is not null) idx = list.Count;
        foreach (var ins in instrs)
            list.Insert(idx++, ins);
    }

    private static Expr? TryExtractFirstField(MemoryResolver mem, Expr structExpr, TypeSignature targetType)
    {
        if (structExpr.Type is null || mem.TypeDefOf(structExpr.Type) is not (var td and >= 0)) return null;
        var targetSize = mem.ValueSize(targetType);
        return mem.StructField(structExpr, td, 0, desiredSize: targetSize) is FieldExpr f0 && f0.Kind == Expr.KindOf(targetType)
            ? f0
            : null;
    }

}
