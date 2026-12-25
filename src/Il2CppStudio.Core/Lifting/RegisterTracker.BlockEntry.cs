using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class RegisterTracker
{
    // ------------------------------------------------------------------ block boundaries

    /// <summary>
    /// Resets state at a block start. Each live-in register takes the value its predecessors left: a stable value
    /// (address, constant, argument…) when every already-lifted predecessor agrees on it and none is still pending
    /// (back edge), otherwise the register's spill local. Previously the last block lifted in layout order decided,
    /// which was wrong at joins.
    /// </summary>
    public void EnterBlock(NativeBlock block, bool isEntry)
    {
        _blockEnterSeq.TryAdd(block, _liftSeq++);
        _currentEntryReachable = isEntry || block.IsEntryReachable;
        _inEntryBlock = isEntry;
        if (isEntry) _entryBlock = block;
        _provenBoxTypes.Clear();
        // Slot write epochs are linear-lift facts; they do not merge across blocks.
        _slotWriteEpoch.Clear();
        _slotWrittenThisBlock.Clear();
        ClearStoreForms();
        if (!isEntry)
        {
            _regs.Clear();
            foreach (var p in block.Predecessors)
                if (_exitRspDelta.TryGetValue(p, out var predDelta)) { RspDelta = predDelta; break; }
            // Frame-depth meet diagnostic: predecessors reaching one block
            // share one native frame depth, so distinct exit deltas mean a
            // tracking gap on some path and slot keys below may be wrong.
            if (ShapeCounters.Enabled)
            {
                var deltas = block.Predecessors
                    .Where(p => _exitRspDelta.ContainsKey(p))
                    .Select(p => _exitRspDelta[p]).Distinct().ToList();
                if (deltas.Count > 1)
                    ShapeCounters.Hit(
                        $"rspdelta-join-disagree:preds{Math.Min(block.Predecessors.Count, 8)}"
                        + $":distinct{Math.Min(deltas.Count, 8)}"
                        + $":chosen{(RspDelta == 0 ? "zero" : "nonzero")}"
                        + $":haszero{(deltas.Contains(0) ? "yes" : "no")}");
                if (block.Predecessors.Count > 1 && RspDelta == 0)
                    ShapeCounters.Hit(
                        $"rspdelta-join-zero:preds{Math.Min(block.Predecessors.Count, 8)}"
                        + $":lifted{Math.Min(block.Predecessors.Count(p => _exitRspDelta.ContainsKey(p)), 8)}"
                        + $":distinct{Math.Min(deltas.Count, 8)}");
            }
        }
        if (!isEntry && block.Predecessors.Count == 0)
            ShapeCounters.Hit(
                $"orphan-block:reachable{(block.IsEntryReachable ? "yes" : "no")}"
                + $":succ{Math.Min(block.Successors.Count, 4)}"
                + $":livein{Math.Min(block.LiveIn.Count, 8)}"
                + $":trap{(block.IsTrap ? "yes" : "no")}"
                + $":rspdelta{(RspDelta == 0 ? "zero" : RspDelta > 0 ? "pos" : "neg")}");
        var preds = block.Predecessors.Where(p => p.IsEntryReachable).ToList();
        if (preds.Count == 0) preds = block.Predecessors;
        if (!isEntry && preds.Count == 1 && _pendingProvenBoxTypes.TryGetValue(block, out var proven))
            _provenBoxTypes.AddRange(proven);
        // Guard narrowing: snapshot the previous block's exit state, then
        // inherit on a single-predecessor edge (pending success-edge
        // entries, or the sole predecessor's exit snapshot). At a join, an
        // entry survives only when every predecessor proves it: the
        // predecessor's exit snapshot carries it, or the predecessor is
        // the guard block whose success edge targets this join. A
        // predecessor not lifted yet has no snapshot and declines the
        // meet, since an unguarded path may reach this block through it.
        if (_currentBlock is not null && !ReferenceEquals(_currentBlock, block))
            _exitNarrowedTypes[_currentBlock] = [.. _narrowedTypes];
        _narrowedTypes.Clear();
        _currentBlock = block;
        if (!isEntry && preds.Count == 1)
        {
            if (_pendingNarrowedTypes.TryGetValue(block, out var pending))
                foreach (var entry in pending)
                    _narrowedTypes.Add((entry.Object, entry.Type));
            if (_exitNarrowedTypes.TryGetValue(preds[0], out var inherited))
                foreach (var entry in inherited)
                    if (!_narrowedTypes.Any(e => AreStructurallyEqual(e.Object, entry.Object)
                            && SignatureComparer.Default.Equals(e.Type, entry.Type)))
                        _narrowedTypes.Add(entry);
            if (_narrowedTypes.Count > 0)
                ShapeCounters.Hit($"narrowed-type:inherited:{_narrowedTypes.Count}");
        }
        else if (!isEntry && preds.Count > 1)
        {
            var pending = _pendingNarrowedTypes.GetValueOrDefault(block) ?? [];
            bool SameEntry((Expr Object, TypeSignature Type) a, (Expr Object, TypeSignature Type) b) =>
                AreStructurallyEqual(a.Object, b.Object)
                && SignatureComparer.Default.Equals(a.Type, b.Type);
            bool PredProves(NativeBlock pred, (Expr Object, TypeSignature Type) entry) =>
                pending.Any(e => ReferenceEquals(e.Source, pred) && SameEntry((e.Object, e.Type), entry))
                || _exitNarrowedTypes.TryGetValue(pred, out var exit)
                    && exit.Any(e => SameEntry(e, entry));
            var candidates = pending.Select(e => (e.Object, e.Type))
                .Concat(preds.SelectMany(p => _exitNarrowedTypes.GetValueOrDefault(p) ?? []))
                .ToList();
            foreach (var entry in candidates)
                if (!_narrowedTypes.Any(e => SameEntry(e, entry))
                    && preds.All(p => PredProves(p, entry)))
                    _narrowedTypes.Add(entry);
            // Dominance proof: a guard success edge that every entry path
            // to this join traverses proves the narrowing at the join
            // regardless of predecessor snapshots, for argument identity
            // only (see _guardEdges). A by-reference argument can be
            // reseated through its alias, so it declines with the locals.
            foreach (var edge in _guardEdges)
            {
                var entry = (edge.Object, edge.Type);
                if (_narrowedTypes.Any(e => SameEntry(e, entry))) continue;
                if (!GuardEdgeDominates(edge.Guard, edge.Success, block)) continue;
                if (edge.Object is ArgExpr { Type: not ByReferenceTypeSignature })
                {
                    _narrowedTypes.Add(entry);
                    ShapeCounters.Hit("narrowed-type:join-dominance:objectArgExpr");
                }
                else if (edge.Object is LocalExpr localIdentity
                    && preds.Any(pred => !_exitNarrowedTypes.ContainsKey(pred)
                        && !pending.Any(e => ReferenceEquals(e.Source, pred)))
                    && TryTentativeLocalNarrowing(block, edge.Guard, edge.Success, localIdentity, edge.Type, edge.Seq))
                {
                    // Tentative: validated after the lift against every
                    // predecessor snapshot and the guarded region's stores.
                    _narrowedTypes.Add(entry);
                    ShapeCounters.Hit("narrowed-type:join-dominance-local-tentative");
                }
                else
                    ShapeCounters.Hit(
                        $"narrowed-type:join-dominance-decline:object{edge.Object.GetType().Name}");
            }
            if (_narrowedTypes.Count > 0)
                ShapeCounters.Hit(
                    $"narrowed-type:join-meet:preds{Math.Min(preds.Count, 8)}:entries{_narrowedTypes.Count}");
            else if (pending.Count > 0
                     || preds.Any(p => _exitNarrowedTypes.GetValueOrDefault(p)?.Count > 0))
            {
                ShapeCounters.Hit($"narrowed-type:join-decline:preds{Math.Min(preds.Count, 8)}");
                // Decline composition for a dominance proof: how many
                // predecessors are unlifted (no exit snapshot yet) versus
                // lifted without the entry, and what identity the best
                // candidate carries. An argument identity cannot be
                // reassigned, so an edge-dominance proof would be sound
                // for it; a local identity needs a no-store proof too.
                var unlifted = preds.Count(p => !_exitNarrowedTypes.ContainsKey(p)
                    && !pending.Any(e => ReferenceEquals(e.Source, p)));
                var candidate = candidates.FirstOrDefault();
                ShapeCounters.Hit(
                    $"narrowed-type:join-decline-detail:preds{Math.Min(preds.Count, 8)}"
                    + $":unlifted{Math.Min(unlifted, 8)}"
                    + $":pending{(pending.Count > 0 ? "yes" : "no")}"
                    + $":object{(candidate.Object is null ? "none" : candidate.Object.GetType().Name)}");
            }
        }
        bool HasPredExit(NativeBlock p) => _exit.ContainsKey(p) || _inlineEdgeInputs.ContainsKey((p, block));
        Expr? PredExitValue(NativeBlock p, Register r) =>
            _exit.TryGetValue(p, out var ex) ? ex.GetValueOrDefault(r)
            : _inlineEdgeInputs.TryGetValue((p, block), out var ie) ? ie.GetValueOrDefault(r) : null;
        bool IsCompletePred(NativeBlock p) => HasPredExit(p) && !IsIncompleteInlinedJoin(p);
        if (!isEntry) RestoreSlots(block, preds, preds.All(_exit.ContainsKey));
        Slots?.EnterBlock(block, isEntry);
        var allDone = preds.All(IsCompletePred);
        var predExitCount = preds.Count(HasPredExit);
        foreach (var r in block.LiveIn)
        {
            if (isEntry && _regs.ContainsKey(r)) continue;
            var values = preds.Where(HasPredExit).Select(p => PredExitValue(p, r)).Where(v => v is not null).ToList();
            if (values.Count > 0 && values.All(v => v is PackedFloatsExpr))
            {
                var pairs = values.Cast<PackedFloatsExpr>().ToList();
                var single = pairs[0].Type ?? corlib.Single;
                (CilLocalVariable Lo, CilLocalVariable Hi) pairLocals;
                if (allDone && pairs.All(p => p.Lane0 is LocalExpr && p.Lane1 is LocalExpr)
                    && pairs.Select(p => (((LocalExpr)p.Lane0).Local, ((LocalExpr)p.Lane1).Local)).Distinct().ToList() is [var singlePair])
                    pairLocals = singlePair;
                else
                    pairLocals = SpillFloatPairFor(r, single);
                _regs[r] = new PackedFloatsExpr(new LocalExpr(pairLocals.Lo), new LocalExpr(pairLocals.Hi), single);
                (_entryFloatPairs.TryGetValue(block, out var fpm) ? fpm : _entryFloatPairs[block] = [])[r] = pairLocals;
                continue;
            }
            if (values.Count > 0 && values.All(v => v is PackedFloat4Expr))
            {
                var quads = values.Cast<PackedFloat4Expr>().ToList();
                var single = quads[0].Type ?? corlib.Single;
                (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3) qLocals;
                if (allDone && quads.All(q => q.Lane0 is LocalExpr && q.Lane1 is LocalExpr && q.Lane2 is LocalExpr && q.Lane3 is LocalExpr)
                    && quads.Select(q => (((LocalExpr)q.Lane0).Local, ((LocalExpr)q.Lane1).Local, ((LocalExpr)q.Lane2).Local, ((LocalExpr)q.Lane3).Local))
                        .Distinct().ToList() is [var singleQuad])
                    qLocals = singleQuad;
                else
                    qLocals = SpillFloat4For(r, single);
                _regs[r] = new PackedFloat4Expr(
                    new LocalExpr(qLocals.L0), new LocalExpr(qLocals.L1),
                    new LocalExpr(qLocals.L2), new LocalExpr(qLocals.L3), single);
                (_entryFloat4s.TryGetValue(block, out var f4m) ? f4m : _entryFloat4s[block] = [])[r] = qLocals;
                continue;
            }
            if (values.Count > 0 && values.All(v => v is PackedIntsExpr))
            {
                var pairs = values.Cast<PackedIntsExpr>().ToList();
                (CilLocalVariable Lo, CilLocalVariable Hi) pairLocals;
                if (allDone && pairs.All(p => p.Lo is LocalExpr && p.Hi is LocalExpr)
                    && pairs.Select(p => (((LocalExpr)p.Lo).Local, ((LocalExpr)p.Hi).Local)).Distinct().ToList() is [var singlePair])
                    pairLocals = singlePair;
                else
                    pairLocals = SpillIntPairFor(r);
                _regs[r] = new PackedIntsExpr(new LocalExpr(pairLocals.Lo), new LocalExpr(pairLocals.Hi));
                (_entryIntPairs.TryGetValue(block, out var ipm) ? ipm : _entryIntPairs[block] = [])[r] = pairLocals;
                continue;
            }
            if (values.Any(value => value is PackedLanesExpr))
            {
                if (values.Count == predExitCount
                    && (allDone || AllowDeferredJoins && ExcludedDeferredJoins?.Contains(new(block.Va, r)) != true)
                    && values.All(value => value is PackedLanesExpr)
                    && values.Cast<PackedLanesExpr>().MinBy(value => value.Parts.Count) is { } packed
                    && values.All(value => ContainsPackedLanes(value, packed)))
                {
                    _regs[r] = packed;
                    if (!allDone)
                    {
                        _deferredJoins.Add((block, r, packed));
                        _deferredPackedEntries[(block, r)] = packed;
                    }
                }
                continue;
            }
            if (values.Count > 0 && values.All(v => v is NewObjExpr { IsMaterialized: false })
                && values.Cast<NewObjExpr>().ToList() is var pendingNewObjs
                && pendingNewObjs.All(n => n.Definition == pendingNewObjs[0].Definition
                    && SignatureComparer.Default.Equals(n.Type, pendingNewObjs[0].Type))
                && (allDone || values.Count == preds.Count
                    || (AllowDeferredJoins && ExcludedDeferredJoins?.Contains(new(block.Va, r)) != true)))
            {
                var merged = new NewObjExpr(pendingNewObjs[0].Type, pendingNewObjs[0].Definition, this);
                _pendingNewObjParents[merged] = preds.Where(_exit.ContainsKey).Select(p => (p, r)).ToList();
                _regs[r] = merged;
                if (!allDone && values.Count < preds.Count)
                    _deferredJoins.Add((block, r, merged));
                continue;
            }
            if (values.Count > 0 && values.Any(v => v is NewObjExpr { IsMaterialized: false }))
            {
                MaterializePendingJoinPredecessors(preds, r);
                values = preds.Where(HasPredExit).Select(p => PredExitValue(p, r)).Where(v => v is not null).ToList();
            }
            if (values.Count > 0 && values[0] is { } first && IsRematerializable(first)
                && (first is MarkerExpr marker
                    ? values.Count == preds.Count
                        || !allDone && (marker.IsEntryMethodInfo || marker.Marker != MarkerKind.MethodInfo)
                        && values.Count == predExitCount
                        && IsInvariantAcrossUnlifted(block, r, first, requireKnownEntry: true)
                    : allDone || !IsStorable(first) || IsInvariantAcrossUnlifted(block, r, first))
                && values.All(v => SameValue(v!, first)))
            {
                _regs[r] = first;
            }
            else if (AllowDeferredJoins && values.Count > 0 && values[0] is { } deferredFirst
                && ExcludedDeferredJoins?.Contains(new(block.Va, r)) != true
                && (deferredFirst is ConstExpr && IsRematerializable(deferredFirst) && IsStorable(deferredFirst)
                    || !allDone && ArgumentLocations.Abi == NativeAbi.Win64 && CanDeferMethodInfo(deferredFirst)
                    && values.Count == predExitCount)
                && values.All(v => SameValue(v!, deferredFirst)))
            {
                _regs[r] = deferredFirst;
                _deferredJoins.Add((block, r, deferredFirst));
            }
            else
            {
                var predSpills = preds.Where(_exitSpills.ContainsKey)
                    .Select(p => (Pred: p, Records: _exitSpills[p].GetValueOrDefault(r)))
                    .Where(x => x.Records is { Count: > 0 })
                    .ToList();
                var distinctLocals = predSpills.SelectMany(x => x.Records!).Select(rec => rec.Local).Distinct().ToList();
                var preferredType = PreferredJoinTypes?.GetValueOrDefault(new(block.Va, r));
                if (preferredType is not null
                    && Expr.KindOf(preferredType) == ValueKind.Ref
                    && distinctLocals.Count == 1
                    && Expr.KindOf(distinctLocals[0].VariableType) != ValueKind.Ref
                    && predSpills.All(x => x.Records!.All(rec => rec.Value is ConstExpr { Value: 0 })))
                {
                    var refLocal = SpillLocalFor(r, preferredType);
                    foreach (var (_, recs) in predSpills)
                        for (var i = 0; i < recs!.Count; i++)
                        {
                            var rec = recs[i];
                            InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                                new CilInstruction(CilOpCodes.Ldnull),
                                new CilInstruction(CilOpCodes.Stloc, refLocal));
                            recs[i] = rec with { Local = refLocal };
                        }
                    _regs[r] = new LocalExpr(refLocal);
                }
                else if (distinctLocals.Count == 1)
                    _regs[r] = new LocalExpr(distinctLocals[0]);
                else if (distinctLocals.Count > 1 && TryReconcileSpills(block, r, predSpills, out var unifiedLocal))
                {
                    RecordPhiProvenance(unifiedLocal,
                        predSpills.SelectMany(x => x.Records!).Select(rec => rec.Value));
                    _regs[r] = new LocalExpr(unifiedLocal);
                }
                else if (values.OfType<LocalExpr>().Select(l => l.Local).Distinct().ToList() is [var singleLocal])
                    _regs[r] = new LocalExpr(singleLocal);
                else if (values.FirstOrDefault(v => IsStorable(v!)) is { } storable)
                    _regs[r] = new LocalExpr(SpillLocalFor(r, preferredType ?? SpillType(storable)));
                else if (_spillLocals.TryGetValue(r, out var list) && list.Count > 0)
                    _regs[r] = new LocalExpr(list[^1]);
                else if (values.FirstOrDefault() is { } any && any is not MarkerExpr && IsRematerializable(any))
                    _regs[r] = any;   // no local exists: best available (logged by the caller when values disagree)
            }
            if (_regs.TryGetValue(r, out var bound))
            {
                var entryLocal = bound is LocalExpr bl ? bl.Local
                    : bound is StructChunkExpr { Offset: 0, Source: LocalExpr sl } sc
                      && Mem is not null && sc.Size >= Mem.ValueSize(sl.Local.VariableType) ? sl.Local
                    : null;
                if (entryLocal is not null)
                    (_entryLocals.TryGetValue(block, out var m) ? m : _entryLocals[block] = [])[r] = entryLocal;
            }
        }
    }

    private static bool SameValue(Expr a, Expr b) => AreStructurallyEqual(a, b);

    private static bool IsEntryMethodInfo(Expr value) => value is MarkerExpr { Marker: MarkerKind.MethodInfo, IsEntryMethodInfo: true };

    private static bool CanDeferMethodInfo(Expr value) => IsEntryMethodInfo(value)
        || value is MarkerExpr { Marker: MarkerKind.MethodInfo, Base: null, Usage.Kind: Registration.MetadataUsageKind.MethodRef };

    internal static bool AreStructurallyEqual(Expr? a, Expr? b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is null || b is null) return false;
        return (a, b) switch
        {
            (LocalExpr x, LocalExpr y) => x.Local == y.Local,
            (AddressExpr x, AddressExpr y) => AreStructurallyEqual(x.Target, y.Target),
            (StackAddrPlaceholder x, StackAddrPlaceholder y) => x.Key == y.Key,
            (ConstExpr x, ConstExpr y) => x.Value == y.Value && x.Kind == y.Kind,
            (FloatExpr x, FloatExpr y) => BitConverter.DoubleToInt64Bits(x.Value) == BitConverter.DoubleToInt64Bits(y.Value)
                && x.Kind == y.Kind && x.FullXmmZero == y.FullXmmZero,
            (ArgExpr x, ArgExpr y) => x.Parameter == y.Parameter,
            (MarkerExpr x, MarkerExpr y) => x.Marker == y.Marker && x.Index == y.Index && x.Usage == y.Usage
                && x.IsEntryMethodInfo == y.IsEntryMethodInfo
                && (x.Usage is not null || x.Base is not null || x.Origin is not null || x.ResolvedType is not null)
                && (ReferenceEquals(x.ResolvedType, y.ResolvedType) || SignatureComparer.Default.Equals(x.ResolvedType, y.ResolvedType))
                && AreStructurallyEqual(x.Base, y.Base)
                && (ReferenceEquals(x.Base, x.Origin) && ReferenceEquals(y.Base, y.Origin) || AreStructurallyEqual(x.Origin, y.Origin)),
            (StringExpr x, StringExpr y) => string.Equals(x.Value, y.Value, StringComparison.Ordinal),
            (ThisStructExpr x, ThisStructExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type),
            (StaticFieldExpr x, StaticFieldExpr y) => x.Field == y.Field,
            (FieldExpr x, FieldExpr y) => x.Field == y.Field && AreStructurallyEqual(x.Instance, y.Instance),
            (ArrayElementExpr x, ArrayElementExpr y) => AreStructurallyEqual(x.Array, y.Array) && AreStructurallyEqual(x.Index, y.Index),
            (UnboxExpr x, UnboxExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type) && AreStructurallyEqual(x.Value, y.Value),
            (IsInstExpr x, IsInstExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type) && AreStructurallyEqual(x.Operand, y.Operand),
            (ArrayLengthExpr x, ArrayLengthExpr y) => AreStructurallyEqual(x.Array, y.Array),
            (StringLengthExpr x, StringLengthExpr y) => AreStructurallyEqual(x.String, y.String),
            (StringCharExpr x, StringCharExpr y) => AreStructurallyEqual(x.String, y.String) && AreStructurallyEqual(x.Index, y.Index),
            (UnaryExpr x, UnaryExpr y) => x.Op.Code == y.Op.Code && AreStructurallyEqual(x.Operand, y.Operand),
            (ConvExpr x, ConvExpr y) => SignatureComparer.Default.Equals(x.Type, y.Type) && AreStructurallyEqual(x.Operand, y.Operand),
            (BinaryExpr x, BinaryExpr y) => x.Op.Code == y.Op.Code && x.Kind == y.Kind
                && ((AreStructurallyEqual(x.Left, y.Left) && AreStructurallyEqual(x.Right, y.Right))
                    || (x.Op.Code is CilCode.Add or CilCode.Mul or CilCode.And or CilCode.Or or CilCode.Xor
                        && AreStructurallyEqual(x.Left, y.Right) && AreStructurallyEqual(x.Right, y.Left))),
            (StructChunkExpr x, StructChunkExpr y) => x.Offset == y.Offset && x.Size == y.Size && AreStructurallyEqual(x.Source, y.Source),
            (PackedFloatsExpr x, PackedFloatsExpr y) => AreStructurallyEqual(x.Lane0, y.Lane0) && AreStructurallyEqual(x.Lane1, y.Lane1),
            (PackedFloat4Expr x, PackedFloat4Expr y) => AreStructurallyEqual(x.Lane0, y.Lane0) && AreStructurallyEqual(x.Lane1, y.Lane1)
                && AreStructurallyEqual(x.Lane2, y.Lane2) && AreStructurallyEqual(x.Lane3, y.Lane3),
            (PackedIntsExpr x, PackedIntsExpr y) => AreStructurallyEqual(x.Lo, y.Lo) && AreStructurallyEqual(x.Hi, y.Hi),
            (PackedLanesExpr x, PackedLanesExpr y) => ArePackedLanesEqual(x, y),
            _ => false,
        };
    }

    private static bool ArePackedLanesEqual(PackedLanesExpr x, PackedLanesExpr y)
    {
        if (!x.HasSameLayout(y)) return false;
        for (var i = 0; i < x.Parts.Count; i++)
            if (!AreStructurallyEqual(x.Parts[i].Value, y.Parts[i].Value)) return false;
        return true;
    }

    private static bool ContainsPackedLanes(Expr? candidate, PackedLanesExpr required)
    {
        if (candidate is not PackedLanesExpr available || available.TotalSize != required.TotalSize)
            return false;
        if (available.HasSameLayout(required)) return ArePackedLanesEqual(available, required);
        return available.Parts.Count > required.Parts.Count && required.Parts.Count > 0
            && required.Parts.All(part => available.Parts.Any(other => other.Offset == part.Offset
                && other.Width == part.Width && AreStructurallyEqual(part.Value, other.Value)));
    }

    private bool IsIncompleteInlinedJoin(NativeBlock p) =>
        _inlinedBlocks.Contains(p)
        && p.Predecessors.Count(pp => pp.IsEntryReachable) > 1
        && p.Predecessors.Any(pp => pp.IsEntryReachable && !_exit.ContainsKey(pp) && !_inlineEdgeInputs.ContainsKey((pp, p)));

    private bool IsInvariantAcrossUnlifted(NativeBlock block, Register r, Expr first, bool requireKnownEntry = false)
    {
        if (block.Def.Contains(r)) return false;
        var seen = new HashSet<NativeBlock>();
        var stack = new Stack<NativeBlock>();
        foreach (var p in block.Predecessors)
            if ((!_exit.ContainsKey(p) || IsIncompleteInlinedJoin(p)) && p != block && seen.Add(p))
                stack.Push(p);
        while (stack.Count > 0)
        {
            var cur = stack.Pop();
            if (requireKnownEntry && cur.Predecessors.Count == 0) return false;
            var redefined = cur.Def.Contains(r);
            if (redefined)
            {
                if (UnliftedDefinitionMatches?.Invoke(cur, r, first) != true) return false;
                continue;   // the proven write leaves `first` at the block exit regardless of incoming paths
            }
            foreach (var pp in cur.Predecessors)
            {
                if (_exit.TryGetValue(pp, out var ppExit))
                {
                    if (!ppExit.TryGetValue(r, out var pv) || !SameValue(pv, first))
                        return false;
                }
                else if (pp != block && seen.Add(pp))
                    stack.Push(pp);
            }
        }
        return true;
    }

    /// <summary>Side-effect-free, stable values that are re-created in successors instead of being stored to a local.</summary>
    private static bool IsRematerializable(Expr e) =>
        e is AddressExpr or StackAddrPlaceholder or MarkerExpr or ConstExpr or FloatExpr or StringExpr or ArgExpr
            or StructChunkExpr;

    /// <summary>Values that can also be kept in an ordinary typed local (addresses and runtime markers cannot).</summary>
    public static bool IsStorable(Expr e) => e is not (AddressExpr or StackAddrPlaceholder or MarkerExpr or StructChunkExpr);

    /// <summary>Register values and stack frame depth at the end of each lifted block (after spilling).</summary>
    private readonly Dictionary<NativeBlock, Dictionary<Register, Expr>> _exit = [];

    private readonly Dictionary<NativeBlock, long> _exitRspDelta = [];

    /// <summary>Current register → expression bindings (copy), e.g. to detect which values a spill replaced by locals.</summary>
    public Dictionary<Register, Expr> Snapshot() => new(_regs);

}
