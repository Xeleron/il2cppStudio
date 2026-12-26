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

internal enum Arm64HelperKind { Unknown, NoReturn, WriteBarrier, ClassInit, ObjectNew, ArrayCheck, Unbox, MathfRoundToInt, Vector3Distance, Cast, IsInst }

internal sealed partial class Arm64BlockTranslator
{
    private readonly NativeSymbolizer _sym;
    private readonly StubAssemblyBuilder _stubs;
    private readonly ModuleDefinition _module;
    private readonly MethodDefinition _method;
    private readonly MethodShape _shape;
    private readonly MemoryResolver _mem;
    private readonly CilMethodBody _body;
    private readonly CorLibTypeFactory _f;
    private readonly Runtime.RuntimeHelperMap? _helpers;
    private readonly Func<ulong, DiagnosticLocation> _loc;
    private readonly IDiagnosticSink _sink;
    private readonly List<string> _notes;
    private readonly ulong _funcStart, _funcEnd;
    private readonly ConcurrentDictionary<ulong, Arm64HelperKind> _helperCache;
    private readonly IReadOnlyDictionary<ulong, string>? _symbolNames;
    private readonly Dictionary<int, Expr> _regs = [];
    private readonly Dictionary<long, Expr> _slots = [];
    private readonly Dictionary<long, (CilLocalVariable Local, TypeSignature Type, int Size)> _stackStructs = [];
    private readonly Dictionary<(int Reg, string TypeName), CilLocalVariable> _spillLocals = [];
    private readonly Dictionary<int, (CilLocalVariable Lo, CilLocalVariable Hi)> _spillFloatPairs = [];
    private readonly Dictionary<int, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)> _spillFloat4s = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, Expr>> _exit = [];
    private readonly Dictionary<Arm64Block, long> _exitSpDelta = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, CilLocalVariable>> _entryLocals = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, (CilLocalVariable Lo, CilLocalVariable Hi)>> _entryFloatPairs = [];
    private readonly Dictionary<Arm64Block, Dictionary<int, (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)>> _entryFloat4s = [];
    private readonly Dictionary<(Arm64Block Block, int Reg), CilLocalVariable> _joinLocals = [];
    private readonly Dictionary<(Arm64Block Target, Arm64Block Pred), Dictionary<int, Expr>> _edgeZeroFacts = [];
    private readonly Dictionary<int, Expr> _lastRemat = [];
    private readonly HashSet<Expr> _gotValues = new(ReferenceEqualityComparer.Instance);
    private readonly HashSet<CilLocalVariable> _gotLocals = [];
    private readonly Dictionary<CilLocalVariable, MarkerExpr> _gotLocalValues = [];
    private readonly HashSet<CilLocalVariable> _derefedRefLocals = [];
    private readonly Dictionary<CilLocalVariable, long> _byRefOffsetBias = [];
    private readonly Dictionary<long, Expr> _copiedStructSources = [];
    private readonly Dictionary<Arm64Block, (Expr Index, int MaxInc)> _fallthroughBounds = [];
    private (Expr Index, int MaxInc)? _activeBound;
    private readonly HashSet<(long Slot, int RegKey)> _calleeSaveSlots = [];
    private readonly HashSet<(Arm64Block Block, int Reg)> _needsArrayBiasJoin = [];
    private bool _inPrologue;
    private CilLocalVariable? _retBuf;
    private long _spDelta;

    /// <summary>What the current NZCV flags were computed from. Only the conditions each source
    /// determines exactly are modeled; the rest become visible residue instead of a fabricated
    /// unconditional/constant condition.</summary>
    internal enum FlagKind { Unknown, Compare, FloatCompare, Test, ResultSignZero, ResultLogical }
    private FlagKind _flagKind;
    private Expr? _flagLeft, _flagRight;
    private ulong[]? _curBlockLiveAfter;
    private int _curBlockStart, _curInsnIdx;
    private List<Arm64Insn>? _curInsns;
    private int _thunkDepth;
    private readonly IcfCrossCallerProfile? _icfProfile;
    private (Expr StoredVal, Expr FieldExpr, Expr? InverseExpr)? _pendingFieldRewrite;
    // Interface klass marker captured at a collapsed diamond call
    // block's entry, before GOT loads or argument moves in the block
    // reuse the compare register.
    private readonly Dictionary<Arm64Block, Expr> _interfaceMarkers = [];

    internal static void Counter(string key)
    {
        if (ShapeCounters.Enabled) ShapeCounters.Hit(key);
    }

    public int Unsupported { get; private set; }
    public int Unresolved { get; private set; }
    public int Elided { get; private set; }

    public Arm64BlockTranslator(
        NativeSymbolizer sym, StubAssemblyBuilder stubs, ModuleDefinition module, MethodDefinition method,
        MethodShape shape, MemoryResolver mem, CilMethodBody body, Runtime.RuntimeHelperMap? helpers,
        Func<ulong, DiagnosticLocation> loc, IDiagnosticSink sink, List<string> notes, ulong funcStart, ulong funcEnd,
        ConcurrentDictionary<ulong, Arm64HelperKind>? helperCache = null,
        IReadOnlyDictionary<ulong, string>? symbolNames = null,
        IcfCrossCallerProfile? icfProfile = null,
        List<Arm64HierarchyTypeTest>? typeTests = null)
    {
        _sym = sym; _stubs = stubs; _module = module; _method = method; _shape = shape;
        _mem = mem; _body = body; _f = module.CorLibTypeFactory; _helpers = helpers;
        _loc = loc; _sink = sink; _notes = notes; _funcStart = funcStart; _funcEnd = funcEnd;
        _helperCache = helperCache ?? new();
        _symbolNames = symbolNames;
        _icfProfile = icfProfile;
        foreach (var test in typeTests ?? [])
            _typeTestsByHeaderBranch[test.HeaderBranchIdx] = test;
        _mem.BeforeFieldStored = (ctx, val, fieldExpr) =>
        {
            _pendingFieldRewrite = null;
            var isCompound = val is (BinaryExpr or UnaryExpr or MathCallExpr) && val.Kind == fieldExpr.Kind;
            Expr? exclude = isCompound ? val : null;

            var hasAliasedRead = (_flagLeft is not null && ContainsReadOf(_flagLeft, fieldExpr, exclude))
                || (_flagRight is not null && ContainsReadOf(_flagRight, fieldExpr, exclude))
                || _regs.Any(kv => IsRegLiveAfterCurInsn(kv.Key) && ContainsReadOf(kv.Value, fieldExpr, exclude))
                || _slots.Any(kv => ContainsReadOf(kv.Value, fieldExpr, exclude));
            if (!hasAliasedRead)
            {
                if (isCompound)
                    _pendingFieldRewrite = (val, fieldExpr, null);
                return;
            }

            // Integer `field +/- const`: rewrite remaining reads of `field` to `field -/+ const` after the store (avoids temp locals).
            if (isCompound
                && val is BinaryExpr bin
                && (bin.Op.Code == CilCode.Add || bin.Op.Code == CilCode.Sub)
                && SameFieldRef(bin.Left, fieldExpr)
                && bin.Right is ConstExpr { Value: var delta }
                && fieldExpr.Kind is ValueKind.I4 or ValueKind.I8)
            {
                var invOp = bin.Op.Code == CilCode.Add ? CilOpCodes.Sub : CilOpCodes.Add;
                var inv = new BinaryExpr(invOp, fieldExpr, new ConstExpr(delta, fieldExpr.Kind), fieldExpr.Kind);
                _pendingFieldRewrite = (val, fieldExpr, inv);
                return;
            }

            // General case: snapshot old field value into a local before overwriting the field.
            var snap = NewLocal(TypeFor(fieldExpr));
            fieldExpr.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, snap);
            var snapExpr = new LocalExpr(snap);
            foreach (var k in _regs.Keys.ToList())
            {
                if (IsRegLiveAfterCurInsn(k))
                    _regs[k] = RewriteReadOf(_regs[k], fieldExpr, exclude, snapExpr);
            }
            foreach (var k in _slots.Keys.ToList())
                _slots[k] = RewriteReadOf(_slots[k], fieldExpr, exclude, snapExpr);
            if (_flagLeft is not null) _flagLeft = RewriteReadOf(_flagLeft, fieldExpr, exclude, snapExpr);
            if (_flagRight is not null) _flagRight = RewriteReadOf(_flagRight, fieldExpr, exclude, snapExpr);
            if (isCompound)
                _pendingFieldRewrite = (val, fieldExpr, null);
        };
        _mem.OnFieldStored = (val, fieldExpr) =>
        {
            var pending = _pendingFieldRewrite;
            _pendingFieldRewrite = null;
            var isCompound = val is (BinaryExpr or UnaryExpr or MathCallExpr) && val.Kind == fieldExpr.Kind;
            var invExpr = pending is { } p && ReferenceEquals(p.FieldExpr, fieldExpr) ? p.InverseExpr : null;
            if (!isCompound && invExpr is null) return;

            Expr RewritePost(Expr root) => RewritePostFieldStore(root, isCompound ? val : null, fieldExpr, invExpr);
            foreach (var k in _regs.Keys.ToList())
                _regs[k] = RewritePost(_regs[k]);
            foreach (var k in _slots.Keys.ToList())
                _slots[k] = RewritePost(_slots[k]);
            if (_flagLeft is not null) _flagLeft = RewritePost(_flagLeft);
            if (_flagRight is not null) _flagRight = RewritePost(_flagRight);
        };
    }

    private CilLocalVariable NewLocal(TypeSignature type)
    {
        var l = new CilLocalVariable(type);
        _body.LocalVariables.Add(l);
        return l;
    }

    public void EnterBlock(Arm64Block block, bool isEntry)
    {
        _regs.Clear();
        _flagKind = FlagKind.Unknown;
        _flagLeft = _flagRight = null;
        _inPrologue = false;
        _activeBound = isEntry ? null : _fallthroughBounds.GetValueOrDefault(block);
        if (isEntry)
        {
            InitializeEntry();
            return;
        }
        var preds = block.Predecessors;
        if (preds.FirstOrDefault(_exitSpDelta.ContainsKey) is { } predSp)
            _spDelta = _exitSpDelta[predSp];
        var allDone = preds.All(_exit.ContainsKey);
        foreach (var r in block.LiveIn)
        {
            if (preds.Count > 0 && preds.All(p => _edgeZeroFacts.TryGetValue((block, p), out var zmap) && zmap.ContainsKey(r)))
            {
                var zvals = preds.Select(p => _edgeZeroFacts[(block, p)][r]).ToList();
                if (zvals.All(v => SameValue(v, zvals[0])))
                {
                    _regs[r] = zvals[0];
                    continue;
                }
            }
            var values = preds.Where(_exit.ContainsKey).Select(p => _exit[p].GetValueOrDefault(r)).Where(v => v is not null).ToList();
            if (values.Count > 0 && values.All(v => v is PackedFloatsExpr))
            {
                var pairs = values.Cast<PackedFloatsExpr>().ToList();
                var single = pairs[0].Type ?? _f.Single;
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
                var single = quads[0].Type ?? _f.Single;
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
            if (values.Count > 0 && allDone && values.All(v => TryExtractArrayDataBase(v!, _mem.ArrayDataOffset, out var a) && a is LocalExpr)
                && values.Select(v => { TryExtractArrayDataBase(v!, _mem.ArrayDataOffset, out var a); return ((LocalExpr)a!).Local; }).Distinct().ToList() is [var singleArrLocal])
            {
                _regs[r] = new BinaryExpr(CilOpCodes.Add, new LocalExpr(singleArrLocal), new ConstExpr(_mem.ArrayDataOffset, ValueKind.I8), ValueKind.I8);
                continue;
            }
            if (values.Count > 0 && values[0] is { } first && IsRematerializable(first)
                && (allDone || !RegisterTracker.IsStorable(first)) && values.All(v => SameValue(v!, first)))
                _regs[r] = first;
            else if (values.All(v => v is LocalExpr) && values.Cast<LocalExpr>().Select(l => l.Local).Distinct().ToList() is [var singleLocal])
                _regs[r] = new LocalExpr(singleLocal);
            else if (_joinLocals.TryGetValue((block, r), out var joinLocal))
                _regs[r] = new LocalExpr(joinLocal);
            else if (values.Count > 1 && JoinPhiHelpers.ChooseSlotPhiType(values!, _f, _mem) is { } phiType)
                _regs[r] = new LocalExpr(SpillLocalFor(r, phiType));
            else if (values.FirstOrDefault(v => RegisterTracker.IsStorable(v!)) is { } storable)
                _regs[r] = new LocalExpr(SpillLocalFor(r, TypeFor(storable)));
            else if (_spillLocals.Where(kv => kv.Key.Reg == r).Select(kv => kv.Value).LastOrDefault() is { } existing)
                _regs[r] = new LocalExpr(existing);
            else if (values.Count == 1 && values[0] is { } any && IsRematerializable(any))
                _regs[r] = any;
            else if (values.Count == 0 && r is >= 19 and <= 28 && _lastRemat.TryGetValue(r, out var remat))
                _regs[r] = remat;
            if (_regs.TryGetValue(r, out var bound) && bound is LocalExpr bl)
                (_entryLocals.TryGetValue(block, out var m) ? m : _entryLocals[block] = [])[r] = bl.Local;
        }
    }

    private void InitializeEntry()
    {
        _spDelta = 0;
        _inPrologue = true;
        _calleeSaveSlots.Clear();
        _exitSpDelta.Clear();
        _gotLocals.Clear();
        _gotLocalValues.Clear();
        _derefedRefLocals.Clear();
        _byRefOffsetBias.Clear();
        _copiedStructSources.Clear();
        _fallthroughBounds.Clear();
        _edgeZeroFacts.Clear();
        _entryFloatPairs.Clear();
        _entryFloat4s.Clear();
        _spillFloatPairs.Clear();
        _spillFloat4s.Clear();
        _needsArrayBiasJoin.Clear();
        if (!IsHfa(_shape.ReturnType, out _, out _) && _shape.HasReturnBuffer)
        {
            _retBuf = NewLocal(_shape.ReturnType);
            _regs[8] = new AddressExpr(new LocalExpr(_retBuf));
        }
        var entryLayout = Arm64NamedCall.Layout(!_shape.IsStatic,
            _shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        if (!_shape.IsStatic)
        {
            var thisType = _method.DeclaringType!.ToTypeSignature(_shape.DeclaringIsValueType);
            _regs[0] = _shape.DeclaringIsValueType
                ? new AddressExpr(new ThisStructExpr(thisType))
                : new ArgExpr(_method.Parameters.ThisParameter!, thisType);
        }
        for (var i = 0; i < _shape.Parameters.Count && i < _method.Parameters.Count; i++)
        {
            var pt = _shape.Parameters[i];
            var arg = new ArgExpr(_method.Parameters[i], pt);
            var alloc = entryLayout[(_shape.IsStatic ? 0 : 1) + i];
            switch (alloc.Place)
            {
                case Arm64NamedCall.ArgPlace.VReg when IsHfa(pt, out var count, out var isD):
                {
                    var td = _mem.TypeDefOf(pt);
                    for (var c = 0; c < count; c++)
                        _regs[32 + alloc.Index + c] = (td >= 0 ? _mem.StructField(arg, td, c * (isD ? 8 : 4)) : null)
                            ?? new StructChunkExpr(arg, c * (isD ? 8 : 4), isD ? 8 : 4);
                    break;
                }
                case Arm64NamedCall.ArgPlace.VReg:
                    _regs[32 + alloc.Index] = arg;
                    break;
                case Arm64NamedCall.ArgPlace.XReg:
                    _regs[alloc.Index] = Expr.KindOf(pt) == ValueKind.Struct && _mem.ValueSize(pt) > 16
                        ? new AddressExpr(arg) : arg;
                    if (Expr.KindOf(pt) == ValueKind.Struct && _mem.ValueSize(pt) is > 8 and <= 16
                        && alloc.Index + 1 < 8)
                        _regs[alloc.Index + 1] = new StructChunkExpr(arg, 8, _mem.ValueSize(pt) - 8);
                    break;
                default:
                    // Incoming stack argument at [sp + offset] on entry.
                    _slots[alloc.Index] = arg;
                    break;
            }
        }
        var miAlloc = entryLayout[^1];
        if (miAlloc.Place == Arm64NamedCall.ArgPlace.XReg)
            _regs[miAlloc.Index] = new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method");
        else if (miAlloc.Place == Arm64NamedCall.ArgPlace.Stack)
            _slots[miAlloc.Index] = new MarkerExpr(MarkerKind.MethodInfo, _shape.MethodIndex, "method");
    }

    public void TranslateBlock(EmitContext ctx, List<Arm64Insn> insns, Arm64Block b, Arm64Block? nextInEmit, HashSet<Arm64Block> emitted)
    {
        _curInsns = insns;
        _curBlockLiveAfter = ComputeLiveAfterMap(insns, b);
        _curBlockStart = b.Start;
        if (b.InterfaceCall is { } entryIc && !_interfaceMarkers.ContainsKey(b))
            _interfaceMarkers[b] = GetRegRaw(entryIc.IfaceReg);
        for (var i = b.Start; i < b.End; i++)
        {
            _curInsnIdx = i;
            var item = insns[i];
            var pc = item.Address;
            var ins = item.Ins;
            var isLast = i == b.End - 1;
            var m = ins.Mnemonic;

            // The invoke-data pair load (and the variant's vtable-base
            // add feeding it) are dispatch plumbing proven by the
            // diamond collapse; the managed call replaces them.
            if (b.InterfaceCall is { } ic
                && (pc == ic.SkipLdpVa || (ic.SkipAddVa != 0 && pc == ic.SkipAddVa)))
                continue;

            // Proven hierarchy type test: the header already emitted the
            // whole test, so the second-stage walk is skipped.
            if (_provenTypeTestSkip.Contains(i))
            {
                if (_provenTypeTestSuccess.TryGetValue(i, out var success))
                    _regs[success.HierReg] = success.Target;
                continue;
            }
            if (_typeTestsByHeaderBranch.TryGetValue(i, out var typeTest)
                && TryEmitHierarchyTypeTest(ctx, b, typeTest, isLast, nextInEmit, emitted))
            {
                if (isLast) return;
                continue;
            }

            if (isLast && b.InterfaceRedirect is { } redir)
            {
                // Capture the interface marker at the diamond header,
                // where the compare register still carries it, before
                // spill/reload or argument marshalling reuse the register.
                if (redir.InterfaceCall is { } redirIc && !_interfaceMarkers.ContainsKey(redir))
                    _interfaceMarkers[redir] = GetRegRaw(redirIc.IfaceReg);
                SpillLiveOut(ctx, b);
                if (redir != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, redir.Label);
                return;
            }

            if (isLast && b.Successors.Count == 0 && (m == Arm64Mnemonic.B && ins.OperandCount == 1))
            {
                var target = Arm64Lifter.BranchTarget(pc, ins, 0);
                if (target < _funcStart || target >= _funcEnd)
                {
                    Counter($"arm64-call:tail-b:spDelta{_spDelta}:symbol{(_sym.Map.SymbolAt(target) is null ? "no" : "yes")}");
                    EmitCallTarget(ctx, target, pc);
                    EmitReturn(ctx);
                    return;
                }
                // Internal unconditional jump to a pruned trap block
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                return;
            }

            if (m == Arm64Mnemonic.RET)
            {
                EmitReturn(ctx);
                return;
            }

            if (isLast && m == Arm64Mnemonic.BR && b.JumpTable is { } jt)
            {
                SpillLiveOut(ctx, b, branchReadReg: jt.IndexReg);
                Expr.EmitAs(ctx, GetRegRaw(jt.IndexReg), _f.Int32);
                Arm64Block? defBlock = jt.DefaultTargetVa != 0
                    ? b.Successors.FirstOrDefault(s => s.Va == jt.DefaultTargetVa && emitted.Contains(s))
                    : null;
                var labels = new CilInstructionLabel[jt.Targets.Length];
                CilInstructionLabel? fallbackLabel = null;
                for (var ti = 0; ti < jt.Targets.Length; ti++)
                {
                    var tb = b.Successors.FirstOrDefault(s => s.Va == jt.Targets[ti] && emitted.Contains(s)) ?? defBlock;
                    if (tb is null)
                    {
                        fallbackLabel ??= new CilInstructionLabel();
                        labels[ti] = fallbackLabel;
                    }
                    else
                    {
                        labels[ti] = tb.Label;
                    }
                }
                ctx.IL.Add(CilOpCodes.Switch, labels);
                if (defBlock is not null)
                {
                    if (fallbackLabel is not null)
                        fallbackLabel.Instruction = ctx.IL.Add(CilOpCodes.Br, defBlock.Label);
                    else if (defBlock != nextInEmit)
                        ctx.IL.Add(CilOpCodes.Br, defBlock.Label);
                }
                else
                {
                    if (fallbackLabel is not null)
                        fallbackLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                    EmitDefaultReturn(ctx);
                }
                return;
            }

            if (isLast && b.Successors.Count == 0 && m == Arm64Mnemonic.BR)
            {
                var targetExpr = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
                Counter($"arm64-call:tail-br:spDelta{_spDelta}:expr{targetExpr.GetType().Name}{(targetExpr is MarkerExpr tbm ? "/" + tbm.Marker : "")}{(targetExpr is FieldExpr tbf ? "/" + tbf.Field.Name.ToString() : "")}");
                // A collapsed interface diamond ending in a tail branch
                // is the same proven dispatch as the blr form; the
                // managed call's result is this method's result.
                if (TryEmitInterfaceDiamondCall(ctx, b,
                        Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0))))
                {
                    EmitReturn(ctx);
                    return;
                }
                if (TryEmitVTableCall(ctx, targetExpr, b.Predecessors.Count > 1)
                    || TryEmitDelegateCall(ctx, targetExpr))
                {
                    EmitReturn(ctx);
                    return;
                }
                // An unproven tail branch is visible residue, never a
                // silent elision: the callee identity was not established.
                Counter($"arm64-call:tail-br:unresolved:frame{(Arm64NamedCall.TailFrameRestored(_spDelta) ? "restored" : "open")}");
                Unresolved++;
                ctx.IL.Add(CilOpCodes.Ldstr, $"arm64_tail_indirect@{pc - _sym.Registration.Reader.ImageBase:X}");
                EmitFourCallNativeArgs(ctx);
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                ctx.IL.Add(CilOpCodes.Pop);
                EmitReturn(ctx);
                return;
            }

            if (m == Arm64Mnemonic.B && ins.OperandCount == 1)
            {
                SpillLiveOut(ctx, b);
                if (b.Successors.Count == 1 && emitted.Contains(b.Successors[0]) && b.Successors[0] != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, b.Successors[0].Label);
                else if (b.Successors.Count == 0)
                {
                    ctx.IL.Add(CilOpCodes.Ldnull);
                    ctx.IL.Add(CilOpCodes.Throw);
                }
                return;
            }

            if (isLast && TryEmitBranch(ctx, b, ins, pc, nextInEmit, emitted))
                return;

            // Elided trap branch inside a multi-instruction sequence (not ending the block): ignore
            if (IsBranch(ins))
            {
                Elided++;
                continue;
            }

            TranslateInstruction(ctx, pc, ins, b);
            if (ctx.IL.Count > 0 && ctx.IL[^1].OpCode.Code == CilCode.Throw)
                return;
        }
        SpillLiveOut(ctx, b);
        if (b.Successors.Count == 1 && emitted.Contains(b.Successors[0]) && b.Successors[0] != nextInEmit)
            ctx.IL.Add(CilOpCodes.Br, b.Successors[0].Label);
    }

    private bool TryEmitBranch(EmitContext ctx, Arm64Block b, in Arm64Instruction ins, ulong pc, Arm64Block? nextInEmit, HashSet<Arm64Block> emitted)
    {
        var m = ins.Mnemonic;
        if (!IsBranch(ins)) return false;

        Arm64Block? fallthrough = b.Successors.Count >= 1 && b.Successors[^1] != null ? b.Successors.FirstOrDefault(s => s.Va == pc + 4) ?? (b.Successors.Count > 1 ? b.Successors[1] : null) : null;
        if (fallthrough is not null && !emitted.Contains(fallthrough)) fallthrough = null;
        ulong targetVa = m == Arm64Mnemonic.TBZ || m == Arm64Mnemonic.TBNZ
            ? Arm64Lifter.BranchTarget(pc, ins, 2)
            : Arm64Lifter.BranchTarget(pc, ins, 1);
        Arm64Block? target = b.Successors.FirstOrDefault(s => s.Va == targetVa);
        if (target is not null && !emitted.Contains(target)) target = null;

        // Guard branches testing s_Il2CppMethodInitialized jump forward over init helpers when already initialized.
        if (m is Arm64Mnemonic.TBNZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.CBZ)
        {
            var testReg = GetReg((Arm64RegisterOperand)ins.GetOperand(0));
            if (testReg is MarkerExpr { Marker: MarkerKind.InitFlag })
            {
                Elided++;
                SpillLiveOut(ctx, b);
                if (m != Arm64Mnemonic.CBZ && target is not null && target != nextInEmit && (target.Va > pc + 4 || m is Arm64Mnemonic.TBNZ or Arm64Mnemonic.CBNZ))
                    ctx.IL.Add(CilOpCodes.Br, target.Label);
                else if (m == Arm64Mnemonic.CBZ && fallthrough is not null && fallthrough != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
                else if (m != Arm64Mnemonic.CBZ && target is null && fallthrough is not null && fallthrough != nextInEmit)
                    ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
                return true;
            }
        }

        if (target is null)
        {
            // Conditional jump to a trap block was pruned from Successors.
            Elided++;
            SpillLiveOut(ctx, b);
            if (fallthrough is not null && fallthrough != nextInEmit) ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
            return true;
        }

        var branchReg = m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
            ? Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0))
            : -1;
        SpillLiveOut(ctx, b, branchReadReg: branchReg);
        if (branchReg >= 0 && m is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
        {
            var zeroDest = m == Arm64Mnemonic.CBZ ? target : fallthrough;
            if (zeroDest is not null && JoinPhiHelpers.ZeroBranchFact(GetRegRaw(branchReg), isZeroBranch: true) is { } zf)
                (_edgeZeroFacts.TryGetValue((zeroDest, b), out var zmap) ? zmap : _edgeZeroFacts[(zeroDest, b)] = [])[branchReg] = zf;
        }
        Expr? cond = m switch
        {
            Arm64Mnemonic.CBZ => SimplifyCompare(Condition.Eq, GetReg((Arm64RegisterOperand)ins.GetOperand(0)), ZeroLike(GetReg((Arm64RegisterOperand)ins.GetOperand(0)))),
            Arm64Mnemonic.CBNZ => SimplifyCompare(Condition.Ne, GetReg((Arm64RegisterOperand)ins.GetOperand(0)), ZeroLike(GetReg((Arm64RegisterOperand)ins.GetOperand(0)))),
            Arm64Mnemonic.TBZ => BitTestCompare(GetReg((Arm64RegisterOperand)ins.GetOperand(0)), (int)ImmOp(ins, 1), zero: true),
            Arm64Mnemonic.TBNZ => BitTestCompare(GetReg((Arm64RegisterOperand)ins.GetOperand(0)), (int)ImmOp(ins, 1), zero: false),
            Arm64Mnemonic.B when ins.OperandCount == 2 => BuildFlagCompare(((Arm64EnumOperand)ins.GetOperand(0)).AsConditional),
            _ => null,
        };

        if (m == Arm64Mnemonic.B && ins.OperandCount == 2 && fallthrough is not null && fallthrough.Predecessors.Count == 1
            && _flagKind == FlagKind.Compare && _flagLeft is not null && _flagRight is ConstExpr { Value: >= 1 and <= 64 and var bndMax })
        {
            var cc = ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional;
            if (cc is Arm64ConditionalKind.HI or Arm64ConditionalKind.HS)
            {
                var maxInc = cc == Arm64ConditionalKind.HI ? (int)bndMax : (int)bndMax - 1;
                if (maxInc >= 1)
                    _fallthroughBounds[fallthrough] = (_flagLeft, maxInc);
            }
        }

        if (cond is null)
        {
            if (target != nextInEmit) ctx.IL.Add(CilOpCodes.Br, target.Label);
            return true;
        }
        // Inline sealed-type test: exact descriptor equality is isinst.
        if (m == Arm64Mnemonic.B && ins.OperandCount == 2
            && TryResolveExactKlassFlagCompare(
                ((Arm64EnumOperand)ins.GetOperand(0)).AsConditional,
                out var castObj, out var castTarget, out var castEqual))
        {
            new IsInstExpr(castObj, castTarget).Emit(ctx);
            ctx.IL.Add(castEqual ? CilOpCodes.Brtrue : CilOpCodes.Brfalse, target.Label);
            if (fallthrough is not null && fallthrough != nextInEmit)
                ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
            return true;
        }
        cond.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Brtrue, target.Label);
        if (fallthrough is not null && fallthrough != nextInEmit)
            ctx.IL.Add(CilOpCodes.Br, fallthrough.Label);
        return true;
    }

}
