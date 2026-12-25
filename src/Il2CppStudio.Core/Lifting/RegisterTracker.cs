using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Symbolic machine state for one basic block: general-purpose and XMM registers map to expression trees,
/// stack slots (canonicalized to entry-RSP-relative offsets) map to scalar expressions. Values that cross a
/// block boundary are spilled to one typed local per register, chosen on first spill.
/// </summary>
public sealed class RegisterTracker(CilMethodBody body, CorLibTypeFactory corlib)
{
    private readonly Dictionary<Register, Expr> _regs = [];
    private readonly Dictionary<long, Expr> _slots = [];
    private readonly Dictionary<long, int> _slotWidths = [];
    private readonly Dictionary<long, CilLocalVariable> _slotLocals = [];
    private readonly Dictionary<long, ArgExpr> _slotArgs = [];
    private readonly Dictionary<Register, List<CilLocalVariable>> _spillLocals = [];
    private readonly HashSet<CilLocalVariable> _spillLocalSet = [];
    private readonly Dictionary<Register, (CilLocalVariable Lo, CilLocalVariable Hi)> _spillFloatPairs = [];
    private readonly Dictionary<Register, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)> _spillFloat4s = [];
    private readonly Dictionary<Register, (CilLocalVariable Lo, CilLocalVariable Hi)> _spillIntPairs = [];
    private readonly Dictionary<(Register Register, int TotalSize, int Offset, int Width), List<CilLocalVariable>> _spillLanes = [];
    private sealed record SpillRecord(CilLocalVariable Local, CilInstruction? Stloc, CilInstruction? Anchor, Expr Value, CilInstructionCollection Instructions);
    private sealed class SlotExitRecord(
        Dictionary<long, Expr> slots,
        Dictionary<long, int> slotWidths,
        Dictionary<long, CilLocalVariable> slotLocals,
        Dictionary<long, ArgExpr> slotArgs,
        Dictionary<long, ValueProvenance> slotProvenance,
        EmitContext ctx,
        CilInstruction? anchor)
    {
        public Dictionary<long, Expr> Slots { get; } = slots;
        public Dictionary<long, int> SlotWidths { get; } = slotWidths;
        public Dictionary<long, CilLocalVariable> SlotLocals { get; } = slotLocals;
        public Dictionary<long, ArgExpr> SlotArgs { get; } = slotArgs;
        public Dictionary<long, ValueProvenance> SlotProvenance { get; } = slotProvenance;
        public EmitContext Ctx { get; } = ctx;
        public CilInstruction? Anchor { get; set; } = anchor;
    }
    private readonly Dictionary<NativeBlock, Dictionary<Register, List<SpillRecord>>> _exitSpills = [];
    private readonly Dictionary<CilLocalVariable, Expr?> _spillOrigins = [];
    private readonly Dictionary<CilLocalVariable, ValueProvenance> _localProvenance = [];
    private readonly Dictionary<long, ValueProvenance> _slotProvenance = [];
    private readonly Dictionary<long, ValueProvenance> _homeSlotProvenance = [];
    private bool _inEntryBlock;

    /// <summary>Provenance recorded for a local, merged over every spill/phi store into it.</summary>
    internal ValueProvenance GetLocalProvenance(CilLocalVariable local) =>
        _localProvenance.GetValueOrDefault(local, ValueProvenance.Unknown);

    /// <summary>Marker identity proven for an expression through spill/phi/home-slot provenance, if any.</summary>
    internal MarkerExpr? ProvenanceMarker(Expr? expr) => expr switch
    {
        MarkerExpr marker => marker,
        LocalExpr local => GetLocalProvenance(local.Local).Marker,
        _ => null,
    };

    /// <summary>
    /// Typed reference view of a long-typed spill local whose per-arm provenance
    /// proves every arm is a reference or null: the common reference type when
    /// arms agree, otherwise object. Emitted as an indirect load through the
    /// local's address — exact bits, no intrinsic, no guessed cast. Null when
    /// any arm is scalar/marker/unknown.
    /// </summary>
    internal Expr? ProvenanceRefView(Expr? expr)
    {
        if (expr is not LocalExpr { Kind: ValueKind.I8 } local) return null;
        var provenance = GetLocalProvenance(local.Local);
        if (!provenance.IsRefLike) return null;
        var type = provenance.CommonRefType ?? corlib.Object;
        return new IndirectExpr(new AddressExpr(local), type);
    }

    private void RecordLocalProvenance(CilLocalVariable local, Expr value)
    {
        var provenance = ValueProvenance.Of(value, this);
        _localProvenance[local] = _localProvenance.TryGetValue(local, out var existing)
            ? ValueProvenance.Merge(existing, provenance)
            : provenance;
    }

    internal void RecordPhiProvenance(CilLocalVariable local, IEnumerable<Expr> values)
    {
        var merged = values.Select(v => ValueProvenance.Of(v, this))
            .Aggregate((ValueProvenance?)null, (acc, next) => acc is null ? next : ValueProvenance.Merge(acc, next));
        if (merged is not null)
            _localProvenance[local] = _localProvenance.TryGetValue(local, out var existing)
                ? ValueProvenance.Merge(existing, merged)
                : merged;
    }
    private readonly Dictionary<NativeBlock, SlotExitRecord> _exitSlotRecords = [];
    private readonly Dictionary<NativeBlock, List<(Expr Object, int TypeDefIndex)>> _pendingProvenBoxTypes = [];
    private readonly List<(Expr Object, int TypeDefIndex)> _provenBoxTypes = [];

    /// <summary>Records that <paramref name="boxedObj"/> was proven to be a boxed instance of <paramref name="typeDefIndex"/> on the current path (and optionally on entry to <paramref name="target"/>).</summary>
    internal void RecordProvenBoxType(NativeBlock? target, Expr boxedObj, int typeDefIndex)
    {
        if (typeDefIndex < 0) return;
        _provenBoxTypes.Add((boxedObj, typeDefIndex));
        if (target is null) return;
        if (!_pendingProvenBoxTypes.TryGetValue(target, out var list))
            _pendingProvenBoxTypes[target] = list = [];
        list.Add((boxedObj, typeDefIndex));
    }

    /// <summary>Returns the proven boxed value type def index for <paramref name="obj"/> in the current block, if any.</summary>
    internal bool TryGetProvenBoxType(Expr obj, out int typeDefIndex)
    {
        var needle = obj is LocalExpr le && GetSpillOrigin(le.Local) is { } origin ? origin : obj;
        for (var i = _provenBoxTypes.Count - 1; i >= 0; i--)
        {
            var (candidate, td) = _provenBoxTypes[i];
            var c = candidate is LocalExpr cle && GetSpillOrigin(cle.Local) is { } corigin ? corigin : candidate;
            if (ReferenceEquals(candidate, obj) || AreStructurallyEqual(candidate, obj)
                || ReferenceEquals(c, needle) || AreStructurallyEqual(c, needle))
            {
                typeDefIndex = td;
                return true;
            }
        }
        typeDefIndex = -1;
        return false;
    }

    // Guard-narrowed reference types: an isinst type-test branch proves the
    // tested value's runtime type on the success edge, but the value itself
    // keeps its declared (often object) type, so inlined field loads through
    // it decline. The narrowing is recorded for the success block only and
    // inherited through single-predecessor chains. At a join it survives
    // only as a meet: every predecessor must prove the same narrowing, via
    // its exit snapshot or by being the guard block whose success edge
    // targets the join; a predecessor not lifted yet, or carrying no such
    // proof, drops it. Entries keyed
    // by a field/element reload are cleared at call boundaries (the field may
    // have been mutated); entries keyed by a local/argument value identity
    // survive calls and die only when that local is stored a different value.
    private readonly Dictionary<NativeBlock, List<(NativeBlock? Source, Expr Object, TypeSignature Type)>> _pendingNarrowedTypes = [];
    private readonly Dictionary<NativeBlock, List<(Expr Object, TypeSignature Type)>> _exitNarrowedTypes = [];
    private readonly List<(Expr Object, TypeSignature Type)> _narrowedTypes = [];
    private NativeBlock? _currentBlock;

    /// <summary>Records a guard-proven runtime type for entry to <paramref name="target"/> (the success edge).</summary>
    internal void RecordNarrowedType(NativeBlock? target, Expr obj, TypeSignature type)
    {
        if (target is null || obj.Kind != ValueKind.Ref || Expr.KindOf(type) != ValueKind.Ref) return;
        if (!_pendingNarrowedTypes.TryGetValue(target, out var list))
            _pendingNarrowedTypes[target] = list = [];
        if (!list.Any(e => ReferenceEquals(e.Source, _currentBlock)
                && AreStructurallyEqual(e.Object, obj)
                && SignatureComparer.Default.Equals(e.Type, type)))
            list.Add((_currentBlock, obj, type));
        ShapeCounters.Hit($"narrowed-type:recorded:{obj.GetType().Name}");
    }

    private static bool IsValueIdentity(Expr obj) => obj is LocalExpr or ArgExpr;

    /// <summary>
    /// Typed view of a deref/store base whose runtime type a guard proved:
    /// an isinst to the narrowed type (exact for a proven value, null stays
    /// null so the following field access throws as the native load would).
    /// Null when no narrowing matches the base or its spill origin.
    /// </summary>
    internal Expr? NarrowedView(Expr baseExpr)
    {
        if (baseExpr.Kind != ValueKind.Ref || _narrowedTypes.Count == 0) return null;
        var origin = baseExpr is LocalExpr le ? GetSpillOrigin(le.Local) : null;
        for (var i = _narrowedTypes.Count - 1; i >= 0; i--)
        {
            var (candidate, type) = _narrowedTypes[i];
            var candidateOrigin = candidate is LocalExpr cle ? GetSpillOrigin(cle.Local) : null;
            var matched = AreStructurallyEqual(candidate, baseExpr)
                || origin is not null && AreStructurallyEqual(candidate, origin)
                || candidateOrigin is not null && AreStructurallyEqual(candidateOrigin, baseExpr)
                || origin is not null && candidateOrigin is not null
                    && AreStructurallyEqual(candidateOrigin, origin);
            if (!matched) continue;
            if (baseExpr.Type is { } baseType && SignatureComparer.Default.Equals(baseType, type))
                return null;
            ShapeCounters.Hit($"narrowed-type:view:{baseExpr.GetType().Name}:via{(IsValueIdentity(candidate) ? "value" : "reload")}");
            return new IsInstExpr(baseExpr, type);
        }
        return null;
    }

    /// <summary>Returns the unique expression originally spilled into <paramref name="local"/>, or null if ambiguous/unknown.</summary>
    internal Expr? GetSpillOrigin(CilLocalVariable local) => _spillOrigins.GetValueOrDefault(local);

    private void RecordSpillOrigin(CilLocalVariable local, Expr value)
    {
        RecordLocalProvenance(local, value);
        if (value is LocalExpr { Local: var other } && other == local) return;
        // Guard narrowing: storing a narrowed value into a local converts the
        // entry to that local's value identity (call-proof); storing anything
        // else into a narrowed local kills its entry.
        for (var i = _narrowedTypes.Count - 1; i >= 0; i--)
        {
            var (candidate, type) = _narrowedTypes[i];
            if (candidate is LocalExpr cle && cle.Local == local)
            {
                if (!AreStructurallyEqual(value, candidate)
                    && !(GetSpillOrigin(local) is { } prior && AreStructurallyEqual(value, prior)))
                    _narrowedTypes.RemoveAt(i);
            }
            else if (AreStructurallyEqual(candidate, value)
                     || value is LocalExpr vle && GetSpillOrigin(vle.Local) is { } valueOrigin
                        && AreStructurallyEqual(candidate, valueOrigin))
            {
                var localExpr = new LocalExpr(local);
                if (!_narrowedTypes.Any(e => e.Object is LocalExpr eLocal && eLocal.Local == local
                        && SignatureComparer.Default.Equals(e.Type, type)))
                    _narrowedTypes.Add((localExpr, type));
            }
        }
        if (!_spillOrigins.TryGetValue(local, out var existing))
            _spillOrigins[local] = value;
        else if (existing is not null && !AreStructurallyEqual(existing, value))
        {
            _spillOrigins[local] = null;
        }
    }
    private readonly Dictionary<NativeBlock, Dictionary<long, CilLocalVariable>> _entrySlotLocals = [];
    private readonly HashSet<(long Key, Register Reg)> _calleeSaves = [];

    /// <summary>
    /// False for the <c>MoveNext</c> body of a compiler-generated iterator. Those bodies are rebuilt into <c>yield</c>
    /// form from their exact dispatch shape, so resolving a home-slot value there is better left to the coroutine pass.
    /// </summary>
    public bool KeepHomeSlotsEnabled { get; set; } = true;

    /// <summary>
    /// When enabled, a register join whose lifted predecessors agree on a rematerializable
    /// constant binds it tentatively even if a later predecessor is not lifted yet (layout
    /// order); the driver validates the decision against every predecessor's exit record
    /// after the lift and re-lifts without optimism if any predecessor disagrees.
    /// </summary>
    public bool AllowDeferredJoins { get; set; }
    internal readonly record struct DeferredJoinSite(ulong BlockVa, Register Register, long Slot = 0);
    internal IReadOnlySet<DeferredJoinSite>? ExcludedDeferredJoins { get; init; }
    internal IReadOnlyDictionary<DeferredJoinSite, TypeSignature>? PreferredJoinTypes { get; init; }
    internal Func<NativeBlock, Register, Expr, bool>? UnliftedDefinitionMatches { get; set; }

    private readonly List<(NativeBlock Block, Register Reg, Expr Value)> _deferredJoins = [];
    private readonly Dictionary<(NativeBlock Block, Register Register), PackedLanesExpr> _deferredPackedEntries = [];
    private readonly List<(NativeBlock Block, long Key, MarkerExpr Value)> _deferredEntrySlots = [];
    private readonly List<(NativeBlock Block, long Key, int Width, Expr Value)> _deferredSlotWidths = [];
    private readonly Dictionary<(NativeBlock Block, Register Register), (EmitContext Ctx, CilInstruction? Anchor, NewObjExpr Pending)> _pendingNewObjExits = [];
    private readonly Dictionary<NewObjExpr, List<(NativeBlock Block, Register Register)>> _pendingNewObjParents = [];
    private readonly HashSet<NativeBlock> _inlinedBlocks = [];
    private readonly Dictionary<NativeBlock, Dictionary<long, Expr>> _inlinedEntrySlotExits = [];
    private readonly Dictionary<(NativeBlock Predecessor, NativeBlock Target),
        (Dictionary<Register, Expr> Registers, Dictionary<long, Expr> Slots)> _inlineMethodInfoInputs = [];
    private bool _currentEntryReachable = true;
    private readonly Dictionary<(NativeBlock Predecessor, NativeBlock Target), Dictionary<Register, Expr>> _inlineEdgeInputs = [];

    internal void NoteInlineEdge(NativeBlock predecessor, NativeBlock target)
    {
        if (!AllowDeferredJoins || ArgumentLocations.Abi != NativeAbi.Win64) return;
        var liveIn = new Dictionary<Register, Expr>();
        foreach (var r in target.LiveIn)
            if (_regs.TryGetValue(r, out var val))
                liveIn[r] = val;
        _inlineEdgeInputs[(predecessor, target)] = liveIn;
        if (_inlinedBlocks.Add(target) && _exitSlotRecords.TryGetValue(target, out var previous))
            _inlinedEntrySlotExits[target] = EntryMethodSlots(previous.Slots);
        if (_inlinedBlocks.Contains(predecessor))
        {
            MergeInlinedEntrySlotExit(predecessor);
            return;
        }
        _inlineMethodInfoInputs[(predecessor, target)] = (
            _regs.Where(pair => target.LiveIn.Contains(pair.Key) && CanDeferMethodInfo(pair.Value)).ToDictionary(),
            EntryMethodSlots(_slots));
    }

    private static Dictionary<long, Expr> EntryMethodSlots(Dictionary<long, Expr> slots) =>
        slots.Where(pair => pair.Key >= 8 && IsEntryMethodInfo(pair.Value)).ToDictionary();

    private void MergeInlinedEntrySlotExit(NativeBlock block)
    {
        if (!_inlinedEntrySlotExits.TryGetValue(block, out var commonSlots))
            _inlinedEntrySlotExits[block] = EntryMethodSlots(_slots);
        else
            foreach (var key in commonSlots.Keys.ToArray())
                if (!AreStructurallyEqual(commonSlots[key], _slots.GetValueOrDefault(key))) commonSlots.Remove(key);
    }

    public StructSlotTable? Slots { get; set; }
    public MemoryResolver? Mem { get; set; }

    /// <summary>Bytes pushed / allocated below the entry RSP (positive = deeper).</summary>
    public long RspDelta { get; set; }

    /// <summary>Register that holds a copy of the entry RSP (`mov rax, rsp` frame idiom), and its delta when copied.</summary>
    public Register FrameCopy { get; set; } = Register.None;
    public long FrameCopyDelta { get; set; }

    public CilLocalVariable NewLocal(TypeSignature type)
    {
        var l = new CilLocalVariable(type);
        body.LocalVariables.Add(l);
        return l;
    }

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
        // A field/element reload may observe a mutated value after a call;
        // only value-identity narrowing survives the boundary.
        _narrowedTypes.RemoveAll(e => !IsValueIdentity(e.Object));
    }

    private int _callEpoch;
    private readonly Dictionary<long, int> _slotWriteEpoch = [];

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
            if (GetSlot(key - delta) is { } value && IsPointerSlotValue(value)) ClearSlot(key - delta);
    }

    /// <summary>Forgets the value tracked at a stack slot (it was overwritten by a wider store).</summary>
    public void ClearSlot(long key) { _slots.Remove(key); _slotWidths.Remove(key); _slotLocals.Remove(key); _slotArgs.Remove(key); _slotProvenance.Remove(key); _slotWriteEpoch.Remove(key); }

    /// <summary>Remembers a prologue `mov [frame+disp], reg` that only saves a callee-saved register.</summary>
    internal void NoteCalleeSave(long key, Register reg) => _calleeSaves.Add((key, reg.GetFullRegister()));

    /// <summary>True for the epilogue load that restores the register saved by <see cref="NoteCalleeSave"/>.</summary>
    internal bool IsCalleeSaveRestore(long key, Register reg) => _calleeSaves.Contains((key, reg.GetFullRegister()));

    public void SetSlot(long key, Expr value, int width = 0)
    {
        GuardExprSize(value);
        _slots[key] = value;
        _slotWriteEpoch[key] = _callEpoch;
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

    // ------------------------------------------------------------------ block boundaries

    /// <summary>
    /// Resets state at a block start. Each live-in register takes the value its predecessors left: a stable value
    /// (address, constant, argument…) when every already-lifted predecessor agrees on it and none is still pending
    /// (back edge), otherwise the register's spill local. Previously the last block lifted in layout order decided,
    /// which was wrong at joins.
    /// </summary>
    public void EnterBlock(NativeBlock block, bool isEntry)
    {
        _currentEntryReachable = isEntry || block.IsEntryReachable;
        _inEntryBlock = isEntry;
        _provenBoxTypes.Clear();
        // Slot write epochs are linear-lift facts; they do not merge across blocks.
        _slotWriteEpoch.Clear();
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
            if (_narrowedTypes.Count > 0)
                ShapeCounters.Hit(
                    $"narrowed-type:join-meet:preds{Math.Min(preds.Count, 8)}:entries{_narrowedTypes.Count}");
            else if (pending.Count > 0
                     || preds.Any(p => _exitNarrowedTypes.GetValueOrDefault(p)?.Count > 0))
                ShapeCounters.Hit($"narrowed-type:join-decline:preds{Math.Min(preds.Count, 8)}");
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
                ctx.IL.Add(CilOpCodes.Stloc, phiLocal);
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

    private static List<CilInstruction> SpliceSlotPhiStore(SlotExitRecord rec, Expr val, CilLocalVariable phiLocal)
    {
        var tempBody = new CilMethodBody();
        var tempCtx = new EmitContext(tempBody.Instructions, rec.Ctx.Module, rec.Ctx.Intrinsics)
        {
            Log = rec.Ctx.Log,
            InfoLog = rec.Ctx.InfoLog,
        };
        EmitSlotPhiValue(tempCtx, val, phiLocal.VariableType);
        tempBody.Instructions.Add(CilOpCodes.Stloc, phiLocal);
        var instrs = tempBody.Instructions.ToArray();
        InsertAfter(rec.Ctx.IL, rec.Anchor, instrs);
        if (instrs.Length > 0) rec.Anchor = instrs[^1];
        return [.. instrs];
    }

    private static void EmitSlotPhiValue(EmitContext ctx, Expr val, TypeSignature targetType) =>
        JoinPhiHelpers.EmitPhiValue(ctx, val, targetType);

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
                        new CilInstruction(CilOpCodes.Stloc, unified));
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
                                            rec.Stloc.Operand = phiLocal;
                                            recs[i] = rec with { Local = phiLocal };
                                            continue;
                                        }
                                    }
                                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                                        new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                                        new CilInstruction(CilOpCodes.Ldfld, f0.Field),
                                        new CilInstruction(CilOpCodes.Stloc, phiLocal));
                                    recs[i] = rec with { Local = phiLocal };
                                }
                                else if (rec.Stloc is not null && canRetargetInPlace)
                                {
                                    rec.Stloc.Operand = phiLocal;
                                    recs[i] = rec with { Local = phiLocal };
                                }
                                else
                                {
                                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                                        new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                                        new CilInstruction(CilOpCodes.Stloc, phiLocal));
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
                            new CilInstruction(CilOpCodes.Stloc, refLocal));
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
                        new CilInstruction(CilOpCodes.Stloc, phiLocal));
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
                    tempBody.Instructions.Add(CilOpCodes.Stloc, unifiedLocal);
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
                    rec.Stloc.Operand = unified;
                    recs[i] = rec with { Local = unified };
                }
                else
                {
                    InsertAfter(rec.Instructions, rec.Stloc ?? rec.Anchor,
                        new CilInstruction(CilOpCodes.Ldloc, rec.Local),
                        new CilInstruction(CilOpCodes.Stloc, unified));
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

    /// <summary>Locals each lifted block reads its live-in registers from (decided in <see cref="EnterBlock"/>).</summary>
    private readonly Dictionary<NativeBlock, Dictionary<Register, CilLocalVariable>> _entryLocals = [];
    private readonly Dictionary<NativeBlock, Dictionary<Register, (CilLocalVariable Lo, CilLocalVariable Hi)>> _entryFloatPairs = [];
    private readonly Dictionary<NativeBlock, Dictionary<Register, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)>> _entryFloat4s = [];
    private readonly Dictionary<NativeBlock, Dictionary<Register, (CilLocalVariable Lo, CilLocalVariable Hi)>> _entryIntPairs = [];
    private CilLocalVariable SpillLaneLocalFor(Register register, int totalSize, PackedLane part, TypeSignature type)
    {
        var key = (register, totalSize, part.Offset, part.Width);
        if (!_spillLanes.TryGetValue(key, out var locals)) _spillLanes[key] = locals = [];
        if (locals.FirstOrDefault(local => SignatureComparer.Default.Equals(local.VariableType, type)) is { } existing)
            return existing;
        var created = NewLocal(type);
        locals.Add(created);
        return created;
    }

    private bool TryProjectPackedZero(NativeBlock block, Register register, Expr value, out PackedLanesExpr packed)
    {
        packed = null!;
        if (value is not (FloatExpr { FullXmmZero: true } or Const128Expr { Lo: 0, Hi: 0 })
            || block.Successors is not [var successor]
            || !_deferredPackedEntries.TryGetValue((successor, register), out var target)
            || target.TotalSize != 16)
            return false;

        var parts = new List<PackedLane>(target.Parts.Count);
        foreach (var part in target.Parts)
        {
            if (part.Value is not LocalExpr local) return false;
            Expr? zero = (local.Type.ElementType, part.Width) switch
            {
                (ElementType.I4, 4) => new ConstExpr(0, ValueKind.I4),
                (ElementType.I8, 8) => new ConstExpr(0, ValueKind.I8),
                (ElementType.I or ElementType.U, 8) when ArgumentLocations.PointerSize == 8 =>
                    new ConvExpr(new ConstExpr(0, ValueKind.I4), local.Type),
                _ => null,
            };
            if (zero is null) return false;
            parts.Add(part with { Value = zero });
        }
        packed = new PackedLanesExpr(parts, target.TotalSize);
        return true;
    }

    private (CilLocalVariable Lo, CilLocalVariable Hi) SpillFloatPairFor(Register r, TypeSignature single)
    {
        if (_spillFloatPairs.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(single), NewLocal(single));
        _spillFloatPairs[r] = created;
        return created;
    }

    private (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3) SpillFloat4For(Register r, TypeSignature single)
    {
        if (_spillFloat4s.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(single), NewLocal(single), NewLocal(single), NewLocal(single));
        _spillFloat4s[r] = created;
        return created;
    }

    private (CilLocalVariable Lo, CilLocalVariable Hi) SpillIntPairFor(Register r)
    {
        if (_spillIntPairs.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(corlib.Int32), NewLocal(corlib.Int32));
        _spillIntPairs[r] = created;
        return created;
    }

    /// <summary>
    /// Pre-creates or retrieves the spill local of a register for a specific type. 32- and 64-bit integers share one
    /// local per register: x86-64 freely mixes <c>eax</c>/<c>rax</c> writes of the same variable (mov eax, [x] …
    /// movsxd rax, [x]), and separate locals would let a join read a stale width.
    /// </summary>
    public bool IsSpillLocal(CilLocalVariable local) => _spillLocalSet.Contains(local);

    public CilLocalVariable SpillLocalFor(Register r, TypeSignature type)
    {
        if (!_spillLocals.TryGetValue(r, out var list)) _spillLocals[r] = list = [];
        if (list.FirstOrDefault(l => SignatureComparer.Default.Equals(l.VariableType, type)) is { } existing) return existing;
        if (ArgumentLocations.Abi == NativeAbi.SysV && IsInteger(type) && list.FirstOrDefault(l => IsInteger(l.VariableType)) is { } sameRegisterInteger)
            return sameRegisterInteger;   // Clang mixes eax/rax widths across joins; MSVC output keeps one local per type (distinct variables stay distinct)
        var created = NewLocal(type);
        list.Add(created);
        _spillLocalSet.Add(created);
        return created;
    }

    private static bool IsInteger(TypeSignature t) => t.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4 or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8;

    private TypeSignature SpillType(Expr e) =>
        // A chunk proven to be a whole struct spills as that struct, not as
        // a long: the successor then reads the typed value, and no native
        // chunk residue is emitted for the spill.
        e is StructChunkExpr { ProvenValue.Type: { } provenType }
            && Expr.KindOf(provenType) == ValueKind.Struct
            ? provenType
            : e.Type ?? e.Kind switch
    {
        ValueKind.I4 => corlib.Int32,
        ValueKind.R4 => corlib.Single,
        ValueKind.R8 => corlib.Double,
        ValueKind.Ref => corlib.Object,
        ValueKind.Native => corlib.IntPtr,
        _ => corlib.Int64,
    };
}
