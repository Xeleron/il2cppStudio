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
public sealed partial class RegisterTracker(CilMethodBody body, CorLibTypeFactory corlib)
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
    private readonly Dictionary<CilLocalVariable, TypeSignature> _freshAllocationLocals = [];

    /// <summary>Records a local created solely to hold a fresh allocation of
    /// <paramref name="type"/> before any constructor ran on it.</summary>
    internal void NoteFreshAllocationLocal(CilLocalVariable local, TypeSignature type) =>
        _freshAllocationLocals[local] = type;

    /// <summary>The allocation type of a fresh-allocation local, or null.</summary>
    internal TypeSignature? FreshAllocationType(CilLocalVariable local) =>
        _freshAllocationLocals.GetValueOrDefault(local);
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
    private NativeBlock? _entryBlock;

    // Every guard edge recorded in this body, for the dominance proof at
    // joins: when every path from the entry block to a join traverses one
    // guard's success edge, the narrowing holds at the join even when a
    // predecessor arm lost its exit snapshot or has not been lifted yet
    // (a loop back edge inside the guarded region). Argument identity
    // cannot be reassigned, so dominance alone proves it. A local identity
    // is applied only tentatively, when some predecessor is still unlifted
    // (the loop back edge; extending it to all-lifted joins was measured
    // net-negative: intrinsics rose with no restored gain, because a
    // narrowed view can lose field loads the local type already proved),
    // and validated after the lift by store
    // analysis over the guarded region: no killing store to the local may
    // sit on a success-to-join path, every region block must have been
    // entered after the guard edge was recorded (so its stores were
    // tracked), and the local must never have been phi-stored. Predecessor
    // snapshots are not required: an arm that entered through an earlier
    // join may have lost the entry there without any store. A failed
    // validation rejects the
    // site and the body is re-lifted without it, exactly like a deferred
    // join. A reload identity dies at call boundaries and still declines.
    private readonly List<(NativeBlock Guard, NativeBlock Success, Expr Object, TypeSignature Type, int Seq)> _guardEdges = [];
    // Lift-order sequence: killing stores are recorded only once a guard
    // edge exists, so the no-store proof requires every guarded-region
    // block to have been entered after the guard edge was recorded.
    private int _liftSeq;
    private readonly Dictionary<NativeBlock, int> _blockEnterSeq = [];
    private readonly Dictionary<(NativeBlock Guard, NativeBlock Success), HashSet<NativeBlock>> _reachableWithoutGuardEdge = [];
    private readonly List<(NativeBlock Join, NativeBlock Guard, NativeBlock Success, CilLocalVariable Local, TypeSignature Type, int GuardSeq)> _tentativeNarrowedJoins = [];
    // Killing stores to a guard-narrowed local, by block, for the no-store
    // validation above. Recorded only for locals a guard edge names, so the
    // list stays proportional to guard sites, not to every spill.
    private readonly List<(NativeBlock? Block, CilLocalVariable Local)> _narrowedLocalKillingStores = [];
    // Locals a phi store wrote into, anywhere in the body. Phi stores bypass
    // the spill-store kill logic, so a tentative local narrowing whose local
    // was ever phi-stored declines validation rather than trusting that the
    // store sat outside the guarded region.
    private readonly HashSet<CilLocalVariable> _phiStoredLocals = [];

    internal void NotePhiStore(CilLocalVariable local) => _phiStoredLocals.Add(local);

    // Local load/store recognition including macro forms (stloc.0-3,
    // ldloc.0-3 carry no operand; the index is implicit).
    internal static bool IsStoreTo(CilInstruction ins, CilLocalVariable local) =>
        ins.OpCode.Code switch
        {
            CilCode.Stloc or CilCode.Stloc_S => ReferenceEquals(ins.Operand, local),
            CilCode.Stloc_0 => local.Index == 0,
            CilCode.Stloc_1 => local.Index == 1,
            CilCode.Stloc_2 => local.Index == 2,
            CilCode.Stloc_3 => local.Index == 3,
            _ => false,
        };

    internal static bool IsLoadOf(CilInstruction ins, CilLocalVariable local) =>
        ins.OpCode.Code switch
        {
            CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloca or CilCode.Ldloca_S =>
                ReferenceEquals(ins.Operand, local),
            CilCode.Ldloc_0 => local.Index == 0,
            CilCode.Ldloc_1 => local.Index == 1,
            CilCode.Ldloc_2 => local.Index == 2,
            CilCode.Ldloc_3 => local.Index == 3,
            _ => false,
        };

    /// <summary>
    /// Generic upstream shape of a boxing producer whose assigned type does
    /// not prove the box: for a local, what its spill origin and merged
    /// provenance say the assigned value was, and how that relates to the
    /// target slot type. Counts only; no type name leaves here.
    /// </summary>
    // Cached per (local, target): the shape scans the emitted body, and
    // a mega-body with many declines for one local must not rescan it
    // per decline (allocation budget). First computed shape wins, as
    // with AssignmentShape.
    private readonly Dictionary<(CilLocalVariable, string), string> _boxProducerShapes = [];

    internal string BoxProducerShape(Expr producer, TypeSignature target)
    {
        if (producer is not LocalExpr local)
            return $"producer={producer.GetType().Name}";
        if (_boxProducerShapes.TryGetValue((local.Local, target.FullName), out var cached))
            return cached;
        var shape = BoxProducerShapeUncached(local, target);
        _boxProducerShapes[(local.Local, target.FullName)] = shape;
        return shape;
    }

    private string BoxProducerShapeUncached(LocalExpr local, TypeSignature target)
    {
        var origin = GetSpillOrigin(local.Local);
        var provenance = GetLocalProvenance(local.Local);
        string Relation(TypeSignature? t) => t is null ? "none"
            : SignatureComparer.Default.Equals(t, target) ? "target"
            : t is GenericInstanceTypeSignature g && target is GenericInstanceTypeSignature tg
                && g.GenericType.FullName == tg.GenericType.FullName ? "same-definition"
            : "unrelated";
        return $"producer=LocalExpr:origin={origin?.GetType().Name ?? "none"}"
            + $":originform={(origin?.Type is null ? "untyped" : origin.Type is GenericInstanceTypeSignature ? "generic-instance" : origin.Type.IsValueType ? "struct" : "class")}"
            + $":originrelation={Relation(origin?.Type)}"
            + $":prov={provenance.Kind}:provrelation={Relation(provenance.Type)}"
            + $":arms{Math.Min(provenance.ProvenArms.Count, 8)}"
            + $":localrelation={Relation(local.Local.VariableType)}"
            + $":assign={AssignmentShape(local.Local, Relation)}"
            + $":chain={AssignmentChain(local.Local, Relation)}"
            + $":uses={LocalUses(local.Local)}";
    }

    // Emitted uses of a boxing producer local: what the body does with
    // the value besides boxing it. Uses consistent with the assigned
    // type (its own framework methods) mean the value really is that
    // type and the slot/field resolution is the suspect; uses
    // consistent with the target mean the local type is mistyped.
    // Framework declaring definitions only; other uses stay anonymous.
    private string LocalUses(CilLocalVariable local)
    {
        var forms = new SortedSet<string>();
        var instructions = body.Instructions;
        for (var i = 0; i < instructions.Count; i++)
        {
            // The final load is the boxing emission itself, still being
            // written; it is not a use of the value.
            if (i == instructions.Count - 1) continue;
            if (!IsLoadOf(instructions[i], local)) continue;
            var next = i + 1 < instructions.Count ? instructions[i + 1] : null;
            var form = next?.OpCode.Code switch
            {
                CilCode.Call or CilCode.Callvirt =>
                    (next.Operand as AsmResolver.DotNet.IMethodDescriptor)?.DeclaringType?.FullName
                        is { } declaring && declaring.StartsWith("System.", StringComparison.Ordinal)
                        ? $"call-{declaring.Split('<')[0]}" : "call-other",
                CilCode.Ldfld or CilCode.Ldflda =>
                    (next.Operand as AsmResolver.DotNet.IFieldDescriptor)?.DeclaringType?.FullName
                        is { } declaring && declaring.StartsWith("System.", StringComparison.Ordinal)
                        ? $"field-{declaring.Split('<')[0]}" : "field-other",
                CilCode.Stloc => "stloc",
                CilCode.Box => "box",
                null => "end",
                var code => code.ToString().ToLowerInvariant(),
            };
            forms.Add(form);
            if (forms.Count >= 6) break;
        }
        return forms.Count == 0 ? "none" : string.Join("+", forms.Take(6));
    }

    // Assignment chain behind a boxing producer local: follow single
    // ldloc assignments backwards (bounded, cycle-safe) and name the
    // terminal producer form plus each hop's type form/relation. A chain
    // ending in a call/field/argument whose declared type relates to the
    // target is the proof shape; a chain of unrelated locals means the
    // assigned type itself is the value's type and the decline stands.
    // Generic forms only; no type name leaves here.
    private string AssignmentChain(CilLocalVariable start, Func<TypeSignature?, string> relation)
    {
        static string Form(TypeSignature? t)
        {
            // Framework definition identity (generic arguments stripped)
            // for system types; non-system types stay anonymous forms.
            if (t is not null)
            {
                var def = t is GenericInstanceTypeSignature g ? g.GenericType.FullName : t.FullName;
                if (def.StartsWith("System.", StringComparison.Ordinal)) return def;
            }
            return t switch
            {
                null => "untyped",
                GenericInstanceTypeSignature => "generic-instance",
                _ when t.IsValueType => "struct",
                _ => "class",
            };
        }
        var hops = new List<string>();
        var seen = new HashSet<CilLocalVariable> { start };
        var current = start;
        for (var depth = 0; depth < 4; depth++)
        {
            CilInstruction? prev = null;
            var stores = 0;
            var instructions = body.Instructions;
            for (var i = 0; i < instructions.Count; i++)
            {
                if (!IsStoreTo(instructions[i], current)) continue;
                stores++;
                prev = i > 0 ? instructions[i - 1] : null;
            }
            if (stores != 1 || prev is null)
            {
                hops.Add($"stores{Math.Min(stores, 8)}");
                break;
            }
            switch (prev.OpCode.Code)
            {
                case CilCode.Ldloc or CilCode.Ldloc_S when prev.Operand is CilLocalVariable next:
                    hops.Add($"ldloc-{Form(next.VariableType)}-{relation(next.VariableType)}");
                    if (!seen.Add(next)) { hops.Add("cycle"); return string.Join(">", hops); }
                    current = next;
                    break;
                case CilCode.Call or CilCode.Callvirt:
                    var ret = (prev.Operand as AsmResolver.DotNet.IMethodDescriptor)?.Signature?.ReturnType;
                    hops.Add($"call-{Form(ret)}-{relation(ret)}");
                    return string.Join(">", hops);
                case CilCode.Ldfld or CilCode.Ldsfld:
                    var field = (prev.Operand as AsmResolver.DotNet.IFieldDescriptor)?.Signature?.FieldType;
                    hops.Add($"field-{Form(field)}-{relation(field)}");
                    return string.Join(">", hops);
                case CilCode.Ldarg:
                    hops.Add("ldarg");
                    return string.Join(">", hops);
                case CilCode.Newobj:
                    hops.Add("newobj");
                    return string.Join(">", hops);
                default:
                    hops.Add(prev.OpCode.Code.ToString().ToLowerInvariant());
                    return string.Join(">", hops);
            }
        }
        hops.Add("deep");
        return string.Join(">", hops);
    }

    // Assignment evidence for a boxing producer local: how many stores the
    // emitted body carries into it and what produced the stored value
    // (the instruction before each store). A single assignment from a
    // call/field whose declared type relates to the target is the proof
    // shape an exact box would need; multiple unrelated assignments mean
    // the local's type really is the assigned type and the decline stands.
    // Cached per local; counters only, no name leaves here.
    private readonly Dictionary<CilLocalVariable, string> _assignmentShapes = [];

    private string AssignmentShape(CilLocalVariable local, Func<TypeSignature?, string> relation)
    {
        if (_assignmentShapes.TryGetValue(local, out var cached)) return cached;
        var forms = new SortedSet<string>();
        var stores = 0;
        var instructions = body.Instructions;
        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (!IsStoreTo(ins, local)) continue;
            stores++;
            var prev = i > 0 ? instructions[i - 1] : null;
            var form = prev?.OpCode.Code switch
            {
                AsmResolver.PE.DotNet.Cil.CilCode.Call or AsmResolver.PE.DotNet.Cil.CilCode.Callvirt =>
                    $"call-{relation((prev.Operand as AsmResolver.DotNet.IMethodDescriptor)?.Signature?.ReturnType)}",
                AsmResolver.PE.DotNet.Cil.CilCode.Ldloc or AsmResolver.PE.DotNet.Cil.CilCode.Ldloc_S =>
                    $"ldloc-{relation((prev.Operand as CilLocalVariable)?.VariableType)}",
                AsmResolver.PE.DotNet.Cil.CilCode.Ldfld or AsmResolver.PE.DotNet.Cil.CilCode.Ldsfld =>
                    $"field-{relation((prev.Operand as AsmResolver.DotNet.IFieldDescriptor)?.Signature?.FieldType)}",
                AsmResolver.PE.DotNet.Cil.CilCode.Newobj => "newobj",
                AsmResolver.PE.DotNet.Cil.CilCode.Box => "box",
                AsmResolver.PE.DotNet.Cil.CilCode.Ldnull => "ldnull",
                AsmResolver.PE.DotNet.Cil.CilCode.Ldarg => "ldarg",
                null => "none",
                var code => code.ToString().ToLowerInvariant(),
            };
            forms.Add(form);
        }
        var shape = $"stores{Math.Min(stores, 8)}:{(forms.Count == 0 ? "none" : string.Join("+", forms.Take(4)))}";
        _assignmentShapes[local] = shape;
        return shape;
    }

    internal bool TryTentativeLocalNarrowing(NativeBlock join, NativeBlock guard, NativeBlock success,
        LocalExpr local, TypeSignature type, int guardSeq)
    {
        if (!AllowDeferredJoins || ArgumentLocations.Abi != NativeAbi.Win64
            || Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_LOCAL_DOMINANCE") == "1")
            return false;
        var index = body.LocalVariables.IndexOf(local.Local);
        if (index < 0 || ExcludedDeferredJoins?.Contains(new(join.Va, Register.None, 0, index)) == true)
            return false;
        if (!_tentativeNarrowedJoins.Any(t => ReferenceEquals(t.Join, join) && t.Local == local.Local
                && SignatureComparer.Default.Equals(t.Type, type)))
            _tentativeNarrowedJoins.Add((join, guard, success, local.Local, type, guardSeq));
        return true;
    }

    /// <summary>True when <paramref name="block"/> is unreachable from the
    /// entry block once the guard-to-success edge is removed, i.e. every
    /// entry path to the block traverses that edge. Both branch edges
    /// landing on the success block declines: entry there does not prove
    /// the guard passed.</summary>
    private bool GuardEdgeDominates(NativeBlock guard, NativeBlock success, NativeBlock block)
    {
        if (_entryBlock is null || ReferenceEquals(block, _entryBlock)) return false;
        if (guard.Successors.Count(s => ReferenceEquals(s, success)) != 1) return false;
        if (!_reachableWithoutGuardEdge.TryGetValue((guard, success), out var reachable))
        {
            reachable = [_entryBlock];
            var queue = new Queue<NativeBlock>();
            queue.Enqueue(_entryBlock);
            while (queue.Count > 0)
            {
                var cur = queue.Dequeue();
                foreach (var succ in cur.Successors)
                {
                    if (ReferenceEquals(cur, guard) && ReferenceEquals(succ, success)) continue;
                    if (reachable.Add(succ)) queue.Enqueue(succ);
                }
            }
            _reachableWithoutGuardEdge[(guard, success)] = reachable;
        }
        return !reachable.Contains(block);
    }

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
        if (_currentBlock is { } guard
            && !_guardEdges.Any(e => ReferenceEquals(e.Guard, guard)
                && ReferenceEquals(e.Success, target)
                && AreStructurallyEqual(e.Object, obj)
                && SignatureComparer.Default.Equals(e.Type, type)))
            _guardEdges.Add((guard, target, obj, type, _liftSeq++));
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
        // No-store evidence for tentative local dominance: a store of a
        // different value into a guard-named local is recorded with its
        // block, so post-lift validation can reject a tentative narrowing
        // whose guarded region reassigns the local. Storing the local's own
        // spill origin back is the same value and does not kill.
        if (_guardEdges.Any(e => e.Object is LocalExpr ge && ge.Local == local)
            && !(GetSpillOrigin(local) is { } origin && AreStructurallyEqual(value, origin)))
            _narrowedLocalKillingStores.Add((_currentBlock, local));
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
    internal readonly record struct DeferredJoinSite(ulong BlockVa, Register Register, long Slot = 0, int LocalIndex = -1);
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

}
