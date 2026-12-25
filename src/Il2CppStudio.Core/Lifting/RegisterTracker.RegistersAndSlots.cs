using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class RegisterTracker
{
    // ------------------------------------------------------------------ registers

    public Expr Get(Register r)
    {
        var n = BlockGraph.Normalize(r);
        if (_regs.TryGetValue(n, out var e)) return Narrow(r, e);
        Diagnostics.ShapeCounters.Hit($"unknown-register:{n.ToString().ToLowerInvariant()}");
        return Narrow(r, new NativeExpr(n.ToString().ToLowerInvariant()) { Producer = "unknown-register" });
    }

    public bool TryGet(Register r, out Expr e) => _regs.TryGetValue(BlockGraph.Normalize(r), out e!);

    /// <summary>Expanded-expression cap: beyond this a body declines as budget residue.</summary>
    internal const long MaxExpandedExprNodes = 100_000;

    internal static void GuardExprSize(Expr value)
    {
        if (value.ExpandedSizeCapped(MaxExpandedExprNodes + 1) > MaxExpandedExprNodes)
            throw new LiftBudgetException(MaxExpandedExprNodes * 1024, MaxExpandedExprNodes * 1024);
    }

    public void Set(Register r, Expr value)
    {
        GuardExprSize(value);
        _regs[BlockGraph.Normalize(r)] = value;
    }

    public void Clobber(Register r) => _regs.Remove(BlockGraph.Normalize(r));

    /// <summary>Snapshot of the current register → value map.</summary>
    public IReadOnlyList<KeyValuePair<Register, Expr>> Registers => [.. _regs];

    /// <summary>CIL type used to hold <paramref name="e"/> in a local.</summary>
    public TypeSignature TypeFor(Expr e) => SpillType(e);

    /// <summary>Replaces every register / stack slot currently holding <paramref name="old"/> (by reference) with <paramref name="replacement"/>.</summary>
    public void ReplaceAll(Expr old, Expr replacement)
    {
        foreach (var r in _regs.Where(e => ReferenceEquals(e.Value, old)).Select(e => e.Key).ToList()) _regs[r] = replacement;
        foreach (var k in _slots.Where(e => ReferenceEquals(e.Value, old)).Select(e => e.Key).ToList()) _slots[k] = replacement;
    }

    /// <summary>Replaces every register / stack slot holding an expression equivalent to <paramref name="old"/> with <paramref name="replacement"/>.</summary>
    public void ReplaceStructurallyEqual(Expr old, Expr replacement)
    {
        var matchStructure = IsCompoundOrMemory(old);
        foreach (var r in _regs.Where(e => ReferenceEquals(e.Value, old) || (matchStructure && AreStructurallyEqual(e.Value, old))).Select(e => e.Key).ToList())
            _regs[r] = replacement;
        foreach (var k in _slots.Where(e => ReferenceEquals(e.Value, old) || (matchStructure && AreStructurallyEqual(e.Value, old))).Select(e => e.Key).ToList())
        {
            _slots[k] = replacement;
            if (replacement is LocalExpr le) { _slotLocals[k] = le.Local; _slotArgs.Remove(k); }
        }
    }

    internal static bool IsCompoundOrMemory(Expr e) =>
        e is BinaryExpr or UnaryExpr or ConvExpr or CompareExpr
            or FieldExpr or StaticFieldExpr or ArrayElementExpr or ArrayLengthExpr or StringLengthExpr or StringCharExpr
            or ThisStructExpr or StructChunkExpr or PackedFloatsExpr or PackedFloat4Expr or PackedIntsExpr or PackedLanesExpr
            or IndirectExpr or IndirectStructExpr or AddressExpr or CondSelectExpr;

    public void ClobberVolatiles(IEnumerable<Register> regs)
    {
        foreach (var r in regs) _regs.Remove(r);
        // A call boundary: stack slots written before it may hold a previous
        // call's outgoing arguments, so freshness proofs must not cross it.
        _callEpoch++;
        NoteStoreForm(null, "call");
        // A field/element reload may observe a mutated value after a call;
        // only value-identity narrowing survives the boundary.
        _narrowedTypes.RemoveAll(e => !IsValueIdentity(e.Object));
    }

    private int _callEpoch;

    private readonly Dictionary<long, int> _slotWriteEpoch = [];

    // Write-history for stack-argument provenance: whether a slot key was
    // ever written by a tracked store in this body, and whether the write
    // happened in the block currently being lifted. A read of a slot that
    // was never written means the write went through an untracked address
    // form; a slot written earlier but absent now was dropped by a join
    // merge or an overlapping clear. Counts only; no value is recovered
    // from history alone.
    private readonly HashSet<long> _slotEverWritten = [];
    private readonly HashSet<long> _slotWrittenThisBlock = [];

    // Per-slot write census for stack-read declines: how many tracked
    // writes the slot received in this body and which generic value
    // forms they carried. A predecessor-less (orphan/handler) block
    // reading a slot with a single write form is the parent-frame
    // recovery candidate; many forms mean no single value proves.
    // Counts only.
    private readonly Dictionary<long, (int Writes, HashSet<string> Forms)> _slotWriteForms = [];
    private readonly Dictionary<long, int> _slotWriteCounts = [];
    private readonly Dictionary<long, (Expr Value, string BlockForm, int Width)> _slotLastWrite = [];

    // Single-write slot recovery evidence: every tracked slot write and
    // clear (key + width/reason), every slot whose address was taken,
    // and untracked native stores whose base could alias the frame.
    // A read of a frame slot absent from the current block state (a
    // predecessor-less handler block, or a merge that dropped it) may
    // tentatively return the local its single tracked write stored;
    // post-lift validation (ValidateDeferredJoins) proves no other
    // write, clear, address-taken use or aliasing store could have
    // changed the slot, and no other store re-seated the local.
    private readonly List<(long Key, int Width, Expr Value)> _slotWrites = [];
    private readonly List<(long Key, string Reason)> _slotClears = [];
    private readonly HashSet<long> _slotAddressTaken = [];
    private int _aliasingNativeStores;
    private readonly List<(NativeBlock Block, long Key, Expr Value)> _tentativeSlotReads = [];

    internal void NoteSlotAddressTaken(long key) => _slotAddressTaken.Add(key);

    internal void NoteAliasingNativeStore() => _aliasingNativeStores++;

    /// <summary>
    /// Tentative recovery of a frame-slot read the current block state
    /// does not carry: the slot's only tracked write so far stored a
    /// reference local or a constant, so the read is that value.
    /// Recorded for
    /// post-lift validation; a failed proof rejects the site and the
    /// body is re-lifted without it, exactly like a deferred join.
    /// </summary>
    internal Expr? TryRecoverSingleWriteSlot(long key, int size)
    {
        if (!AllowDeferredJoins || ArgumentLocations.Abi != NativeAbi.Win64
            || Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_ORPHAN_SLOT") == "1"
            || size != ArgumentLocations.PointerSize || key >= 0
            || _currentBlock is null || !_currentBlock.IsEntryReachable || _currentBlock.IsTrap
            || ExcludedDeferredJoins?.Contains(new(_currentBlock.Va, Register.None, key)) == true)
            return null;
        if (_slotWriteCounts.GetValueOrDefault(key) != 1
            || !_slotLastWrite.TryGetValue(key, out var write)
            || write.Width != ArgumentLocations.PointerSize
            || write.Value is not (LocalExpr { Kind: ValueKind.Ref } or ConstExpr))
            return null;
        var value = write.Value;
        if (!_tentativeSlotReads.Any(t => ReferenceEquals(t.Block, _currentBlock) && t.Key == key))
            _tentativeSlotReads.Add((_currentBlock, key, value));
        if (ShapeCounters.Enabled)
            ShapeCounters.Hit(
                $"orphan-slot-recover:preds{Math.Min(_currentBlock.Predecessors.Count, 8)}"
                + $":writeblock={write.BlockForm}:value={value.GetType().Name}/{value.Kind}"
                + (value is LocalExpr local
                    ? $":localstores{Math.Min(body.Instructions.Count(i => IsStoreTo(i, local.Local)), 8)}"
                        + $":localindex{(local.Local.Index < 4 ? "low" : "high")}"
                    : ""));
        return value;
    }

    /// <summary>Post-lift proof for a tentative single-write slot read;
    /// returns the decline reason, or null when the proof holds.</summary>
    private string? TentativeSlotReadDecline(long key, Expr value)
    {
        // Every tracked write overlapping the slot must be the same
        // exact-width store of the same value (a spill repeated on
        // another arm still leaves that value in the slot).
        var overlapping = _slotWrites.Where(w => w.Key < key + ArgumentLocations.PointerSize
            && key < w.Key + (w.Width > 0 ? w.Width : ArgumentLocations.PointerSize)).ToList();
        bool SameValue(Expr other) => (value, other) switch
        {
            (LocalExpr a, LocalExpr b) => a.Local == b.Local,
            (ConstExpr a, ConstExpr b) => a.Value == b.Value && a.Kind == b.Kind,
            _ => false,
        };
        if (overlapping.Count == 0
            || overlapping.Any(w => w.Key != key || w.Width != ArgumentLocations.PointerSize
                || !SameValue(w.Value)))
        {
            ShapeCounters.Hit("orphan-slot-overlap:"
                + string.Join("+", overlapping.Take(4).Select(w =>
                    $"delta{w.Key - key}:width{w.Width}:{w.Value.GetType().Name}/{w.Value.Kind}"
                    + (w.Value is LocalExpr o && value is LocalExpr v
                        ? (o.Local == v.Local ? ":same-local" : ":other-local") : ""))));
            return "overlap-write";
        }
        // A clear at the slot itself is an overwrite the write census
        // did not record (struct init, return buffer, push-rsp). Inner
        // plumbing clears from the slot's own store (wide-inner and
        // overlap clears at key+1..) are not overwrites; a struct
        // init/field clear overlapping any part of the slot is.
        var clear = _slotClears.FirstOrDefault(c =>
            c.Key >= key && c.Key < key + ArgumentLocations.PointerSize
            && (c.Key == key || c.Reason is not ("wide-inner" or "overlap-earlier" or "overlap-pointer")));
        if (clear.Reason is not null) return $"clear-{clear.Reason}";
        if (_slotAddressTaken.Any(k => k >= key - 64 && k < key + ArgumentLocations.PointerSize))
            return "address-taken";
        if (_aliasingNativeStores > 0) return "aliasing-store";
        if (value is not LocalExpr { Local: var local }) return null;
        if (_phiStoredLocals.Contains(local)) return "phi-store";
        var stores = 0;
        foreach (var ins in body.Instructions)
        {
            if (IsStoreTo(ins, local)) stores++;
            else if (ins.OpCode.Code is CilCode.Ldloca or CilCode.Ldloca_S
                && ReferenceEquals(ins.Operand, local)) return "local-address-taken";
        }
        if (stores != 1)
        {
            var origin = GetSpillOrigin(local);
            ShapeCounters.Hit($"orphan-slot-local:stores{Math.Min(stores, 8)}"
                + $":origin={origin?.GetType().Name ?? "none"}/{origin?.Kind.ToString() ?? "none"}"
                + $":localtype={(local.VariableType is GenericInstanceTypeSignature ? "generic-instance" : local.VariableType.IsValueType ? "struct" : "class")}"
                + $":ldlocs{Math.Min(body.Instructions.Count(i =>
                    IsLoadOf(i, local)), 8)}");
            return $"local-stores{Math.Min(stores, 8)}";
        }
        return null;
    }

    internal string SlotWriteForm(long key)
    {
        var block = _currentBlock;
        var form = _slotWriteForms.TryGetValue(key, out var census)
            ? $"writes{Math.Min(census.Writes, 8)}:forms{(census.Forms.Count == 1 ? census.Forms.First() : census.Forms.Count.ToString())}"
            : "writes0:formsnone";
        // Last-write provenance: which block form wrote the slot and, for
        // a local value, how many emitted stores that local carries so
        // far. A single write from the entry block of a local that is
        // never re-stored is the parent-frame recovery proof shape for a
        // predecessor-less handler block; anything else declines.
        var last = _slotLastWrite.TryGetValue(key, out var write)
            ? $":lastblock={write.BlockForm}:lastvalue={write.Value.GetType().Name}/{write.Value.Kind}"
                + (write.Value is LocalExpr local
                    ? $":localstores{Math.Min(body.Instructions.Count(i =>
                        IsStoreTo(i, local.Local)), 8)}"
                    : "")
            : ":lastblock=none";
        return form + last
            + $":key{(key < 0 ? "neg" : "nonneg")}"
            + $":writewidth{(_slotLastWrite.TryGetValue(key, out var w) ? w.Width : -1)}"
            + $":deferred{(AllowDeferredJoins ? "yes" : "no")}"
            + $":preds{(block is null ? "none" : Math.Min(block.Predecessors.Count, 8).ToString())}"
            + $":trap{(block?.IsTrap == true ? "yes" : "no")}"
            + $":reachable{(block?.IsEntryReachable == true ? "yes" : "no")}"
            + $":succ{(block is null ? "none" : Math.Min(block.Successors.Count, 8).ToString())}";
    }

    // Memory-store forms seen in the block being lifted, for stack-argument
    // write provenance: which form wrote (or failed to write) the slot a
    // call later reads. Keyed by canonical slot when the address resolved
    // to one; untracked address forms record a null key. Counts only.
    private readonly List<(long? Key, string Form)> _storeFormsThisBlock = [];

    internal void NoteStoreForm(long? key, string form)
    {
        if (_storeFormsThisBlock.Count < 256) _storeFormsThisBlock.Add((key, form));
    }

    internal void ClearStoreForms() => _storeFormsThisBlock.Clear();

    /// <summary>Store forms in this block at or near <paramref name="key"/>, plus untracked forms.</summary>
    internal string StoreFormsNear(long key)
    {
        var near = _storeFormsThisBlock
            .Where(f => f.Key is { } k && k >= key - 16 && k <= key + 24)
            .Select(f => $"{f.Form}@{f.Key!.Value - key:+0;-0;0}")
            .Distinct().Take(6).ToList();
        var untracked = _storeFormsThisBlock.Count(f => f.Key is null);
        return $"near{(near.Count == 0 ? "none" : string.Join("+", near))}:untracked{Math.Min(untracked, 8)}";
    }

    internal string SlotWriteHistory(long key) =>
        _slotWrittenThisBlock.Contains(key) ? "this-block"
        : _slotEverWritten.Contains(key)
            ? $"earlier:{_slotLastClear.GetValueOrDefault(key, "merge")}" : "never";

    private readonly Dictionary<long, string> _slotLastClear = [];

    /// <summary>How many entry-reachable predecessors of the current block
    /// carry the slot in their exit record, out of how many have a record.
    /// Distinguishes a merge-dropped slot (present on some arms) from a
    /// slot no arm tracked.</summary>
    internal string SlotPredPresence(long key)
    {
        if (_currentBlock is null) return "nopreds";
        var preds = _currentBlock.Predecessors.Where(p => p.IsEntryReachable).ToList();
        if (preds.Count == 0) preds = _currentBlock.Predecessors;
        var lifted = preds.Count(p => _exitSlotRecords.ContainsKey(p));
        var present = preds.Count(p => _exitSlotRecords.TryGetValue(p, out var rec) && rec.Slots.ContainsKey(key));
        return $"preds{Math.Min(preds.Count, 8)}:lifted{Math.Min(lifted, 8)}:present{Math.Min(present, 8)}"
            + $":{(ReferenceEquals(_currentBlock, _entryBlock) ? "entry" : "nonentry")}";
    }

    /// <summary>True when the slot's tracked value was written after the most recent call boundary
    /// in this block's linear lift. Slots restored/merged across block boundaries have no recorded
    /// write epoch and are never fresh: their write may predate an intervening call.</summary>
    internal bool IsSlotFresh(long key) =>
        _slotWriteEpoch.TryGetValue(key, out var epoch) && epoch == _callEpoch;

    /// <summary>Applies sub-register semantics: reading a 32-bit register of a 64-bit integer yields an int32 view.</summary>
    private Expr Narrow(Register r, Expr e)
    {
        if (e is PackedIntsExpr pi)
        {
            if (r.IsGPR32()) return pi.Lo;
            if (r.IsGPR64() || !r.IsGPR()) return pi;
        }
        // A 16-bit read of a packed adjacent-U16-pair word (Or with the high lane
        // shifted 16) yields only the low lane: the shift already discards the
        // high bits a plain I4 pass-through would leak into the result.
        if (r.IsGPR16() && e is BinaryExpr { Op.Code: CilCode.Or, Kind: ValueKind.I4, Left: { Kind: ValueKind.I4 } low,
                Right: BinaryExpr { Op.Code: CilCode.Shl, Left: { Kind: ValueKind.I4 } high, Right: ConstExpr { Value: 16 } } shift }
            && shift.Kind == ValueKind.I4 && low is FieldExpr && high is FieldExpr
            && low.Type is CorLibTypeSignature { ElementType: ElementType.U2 }
            && high.Type is CorLibTypeSignature { ElementType: ElementType.U2 }
            && ReferenceEquals(low is FieldExpr lf ? lf.Instance : null, high is FieldExpr hf ? hf.Instance : null))
            return low;
        if (!r.IsGPR() || r.IsGPR64() || e.Kind != ValueKind.I8 || e is StructChunkExpr or PackedFloatsExpr) return e;
        if (e is ConstExpr c) return new ConstExpr(r.IsGPR32() ? (int)c.Value : r.IsGPR16() ? (short)c.Value : (sbyte)c.Value, ValueKind.I4, c.FromFloatBits);
        return new ConvExpr(e, corlib.Int32);
    }

    // ------------------------------------------------------------------ stack slots

    /// <summary>Canonical slot key for [rsp+disp] at the current frame depth (independent of later pushes).</summary>
    public long SlotKey(long rspDisplacement) => rspDisplacement - RspDelta;

    internal IReadOnlyDictionary<long, Expr> SlotsRaw => _slots;

    public Expr? GetSlot(long key) => _slots.GetValueOrDefault(key)
        ?? (_slotLocals.TryGetValue(key, out var l) ? new LocalExpr(l) : _slotArgs.TryGetValue(key, out var a) ? a : null);

    public int GetSlotWidth(long key) => _slotWidths.GetValueOrDefault(key);

    internal static bool IsPointerSlotValue(Expr value) => value is MarkerExpr or AddressExpr or StackAddrPlaceholder
        || value.Kind == ValueKind.Ref || value.Type is ByReferenceTypeSignature or PointerTypeSignature;

    internal void ClearOverlappingPointerSlots(long key)
    {
        for (var delta = 1; delta < ArgumentLocations.PointerSize; delta++)
            if (GetSlot(key - delta) is { } value && IsPointerSlotValue(value)) ClearSlot(key - delta, "overlap-pointer");
    }

    /// <summary>Forgets the value tracked at a stack slot (it was overwritten by a wider store).</summary>
    public void ClearSlot(long key, string reason = "clear")
    {
        _slotLastClear[key] = reason;
        _slotClears.Add((key, reason));
        _slots.Remove(key); _slotWidths.Remove(key); _slotLocals.Remove(key); _slotArgs.Remove(key); _slotProvenance.Remove(key); _slotWriteEpoch.Remove(key); _calleeSaveValues.Remove(key); }

    /// <summary>Remembers a prologue `mov [frame+disp], reg` that only saves a callee-saved register.</summary>
    internal void NoteCalleeSave(long key, Register reg) => _calleeSaves.Add((key, reg.GetFullRegister()));

    // Value an elided callee-save store wrote to its slot. The store is ABI
    // plumbing, but the slot it wrote can be the outgoing stack-argument
    // slot a later call reads; whether that read is the saved value is the
    // open proof, so the value is kept for counting, not returned.
    private readonly Dictionary<long, Expr> _calleeSaveValues = [];

    internal void NoteCalleeSaveValue(long key, Expr value) => _calleeSaveValues[key] = value;

    internal Expr? CalleeSaveValue(long key) => _calleeSaveValues.GetValueOrDefault(key);

    /// <summary>True for the epilogue load that restores the register saved by <see cref="NoteCalleeSave"/>.</summary>
    internal bool IsCalleeSaveRestore(long key, Register reg) => _calleeSaves.Contains((key, reg.GetFullRegister()));

    public void SetSlot(long key, Expr value, int width = 0)
    {
        GuardExprSize(value);
        // Overwriting a stack slot whose tracked local is guard-narrowed
        // reseats that local's slot value without a spill store: record it
        // as a killing store for the dominance no-store proof, unless the
        // value written is the local itself or its spill origin.
        if (_slotLocals.TryGetValue(key, out var slotLocal)
            && _guardEdges.Any(e => e.Object is LocalExpr ge && ge.Local == slotLocal)
            && !(value is LocalExpr self && self.Local == slotLocal)
            && !(GetSpillOrigin(slotLocal) is { } origin && AreStructurallyEqual(value, origin)))
            _narrowedLocalKillingStores.Add((_currentBlock, slotLocal));
        _slots[key] = value;
        _slotWriteEpoch[key] = _callEpoch;
        {
            _slotWriteCounts[key] = _slotWriteCounts.GetValueOrDefault(key) + 1;
            if (Diagnostics.ShapeCounters.Enabled)
            {
                var writeForm = $"{value.GetType().Name}/{value.Kind}";
                if (_slotWriteForms.TryGetValue(key, out var census))
                {
                    census.Forms.Add(writeForm);
                    _slotWriteForms[key] = (census.Writes + 1, census.Forms);
                }
                else _slotWriteForms[key] = (1, [writeForm]);
            }
            _slotLastWrite[key] = (value, _currentBlock is null ? "none"
                : ReferenceEquals(_currentBlock, _entryBlock) ? "entry"
                : _currentBlock.Predecessors.Count == 0 ? "orphan"
                : _currentBlock.IsTrap ? "trap" : "normal", width);
            _slotWrites.Add((key, width, value));
        }
        _slotEverWritten.Add(key);
        _slotWrittenThisBlock.Add(key);
        _slotProvenance[key] = ValueProvenance.Of(value, this);
        // Home-slot provenance is only established by an entry-block (prologue)
        // write, which every path executes; later writes can only poison it.
        if (key >= 0 && (_inEntryBlock || _homeSlotProvenance.ContainsKey(key)))
            _homeSlotProvenance[key] = _homeSlotProvenance.TryGetValue(key, out var homeExisting)
                ? ValueProvenance.Merge(homeExisting, _slotProvenance[key])
                : _slotProvenance[key];
        if (width > 0) _slotWidths[key] = width;
        else _slotWidths.Remove(key);
        if (value is LocalExpr le) { _slotLocals[key] = le.Local; _slotArgs.Remove(key); }
        else if (value is ArgExpr ae) { _slotArgs[key] = ae; _slotLocals.Remove(key); }
        else { _slotLocals.Remove(key); _slotArgs.Remove(key); }
    }

    public void SetSlotLocal(long key, CilLocalVariable local) { _slotLocals[key] = local; _slotArgs.Remove(key); }

}
