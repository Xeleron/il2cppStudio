using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Flag-producing compares and condition-consuming instructions. Conditional branches to trap blocks
/// (NullCheck / bounds failures) are dropped, IL2CPP runtime checks are folded to the path that skips the
/// initialization helper, and everything else becomes <c>cond; brtrue label</c>.
/// </summary>
public sealed class BranchTranslator(RegisterTracker regs, OperandReader ops, InstructionTranslators arith,
    MemoryResolver? mem = null)
{
    private FlagState _flags;
    private FlagState _fpuFlags;
    private FlagState _ahFloatFlags;
    public int ElidedChecks { get; private set; }

    /// <summary>Register known to equal 0 when ZF == 1 immediately following <c>test r, r</c> or <c>cmp r, 0</c>.</summary>
    public Register ZeroTestRegister { get; private set; }

    internal bool HasUnwitnessedZeroTest => ZeroTestRegister != Register.None
        && _flags is { Source: FlagSource.Test, Left: NativeExpr, Right: ConstExpr { Value: 0 } };

    /// <summary>Clears <see cref="ZeroTestRegister"/> when an instruction overwrites that register before a branch.</summary>
    public void OnRegisterWritten(Register r)
    {
        if (ZeroTestRegister != Register.None && BlockGraph.Normalize(r) == BlockGraph.Normalize(ZeroTestRegister))
            ZeroTestRegister = Register.None;
    }

    /// <summary>Updates flag state; returns true if the instruction was a pure compare (no other effect).</summary>
    /// <summary>
    /// Both operands of a compare can only be literals when the tracked value of the register operand is stale - a
    /// <c>mov</c> the lifter did not follow, or a join whose predecessors disagreed - while the native code compares the
    /// live register. Reading the register keeps the condition faithful (an unused constant never decides a branch).
    /// </summary>
    private static FlagState DistrustStaleConstant(in Instruction ins, FlagState flags)
    {
        if (flags.Left is not (ConstExpr or FloatExpr) || flags.Right is not (ConstExpr or FloatExpr)) return flags;
        var left = flags.Left;
        var right = flags.Right;
        if (ins.OpCount > 0 && ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR())
            left = new NativeExpr(ins.Op0Register.ToString().ToLowerInvariant()) { Producer = "branch-register" };
        else if (ins.OpCount > 1 && ins.Op1Kind == OpKind.Register && ins.Op1Register.IsGPR())
            right = new NativeExpr(ins.Op1Register.ToString().ToLowerInvariant()) { Producer = "branch-register" };
        else return flags;
        return flags with { Left = left, Right = right };
    }

    public bool Observe(in Instruction ins)
    {
        switch (ins.Mnemonic)
        {
            case Mnemonic.Cmp:
                ZeroTestRegister = ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR()
                    && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate16
                        or OpKind.Immediate32 or OpKind.Immediate8to64 or OpKind.Immediate32to64 or OpKind.Immediate64
                    && ins.GetImmediate(1) == 0
                    ? ins.Op0Register : Register.None;
                _flags = DistrustStaleConstant(ins, new(FlagSource.Compare, ops.Read(ins, 0), ops.Read(ins, 1)));
                return true;
            case Mnemonic.Test when ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.AH
                                    && ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate16 or OpKind.Immediate32
                                    && _ahFloatFlags.Source == FlagSource.FloatCompare:
                ZeroTestRegister = Register.None;
                _flags = new(FlagSource.FloatAhMask, _ahFloatFlags.Left, _ahFloatFlags.Right, unchecked((byte)ins.GetImmediate(1)));
                return true;
            case Mnemonic.Test:
                ZeroTestRegister = ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register == ins.Op1Register && ins.Op0Register.IsGPR()
                    ? ins.Op0Register : Register.None;
                _flags = DistrustStaleConstant(ins, new(FlagSource.Test, ops.Read(ins, 0), ops.Read(ins, 1)));
                return true;
            case Mnemonic.Comiss or Mnemonic.Ucomiss or Mnemonic.Comisd or Mnemonic.Ucomisd:
                ZeroTestRegister = Register.None;
                _flags = new(FlagSource.FloatCompare, ops.Read(ins, 0), ops.Read(ins, 1)); return true;
            case Mnemonic.Fcomi or Mnemonic.Fcomip or Mnemonic.Fucomi or Mnemonic.Fucomip:
            {
                ZeroTestRegister = Register.None;
                var rhs = ins.OpCount >= 2 ? ops.Read(ins, 1) : ins.OpCount == 1 ? ops.Read(ins, 0) : regs.Get(Register.ST1);
                _flags = new(FlagSource.FloatCompare, regs.Get(Register.ST0), rhs);
                if (ins.Mnemonic is Mnemonic.Fcomip or Mnemonic.Fucomip) arith.PopX87();
                return true;
            }
            case Mnemonic.Fcom or Mnemonic.Fcomp or Mnemonic.Fucom or Mnemonic.Fucomp or Mnemonic.Fcompp or Mnemonic.Fucompp:
            {
                var rhs = ins.OpCount >= 2 ? ops.Read(ins, 1) : ins.OpCount == 1 ? ops.Read(ins, 0) : regs.Get(Register.ST1);
                _fpuFlags = new(FlagSource.FloatCompare, regs.Get(Register.ST0), rhs);
                if (ins.Mnemonic is Mnemonic.Fcomp or Mnemonic.Fucomp) arith.PopX87();
                else if (ins.Mnemonic is Mnemonic.Fcompp or Mnemonic.Fucompp) { arith.PopX87(); arith.PopX87(); }
                return true;
            }
            case Mnemonic.Lahf:
                _ahFloatFlags = _flags;
                return true;
            case Mnemonic.Fnstsw or Mnemonic.Fstsw:
                _ahFloatFlags = _fpuFlags;
                return true;
            default: return false;
        }
    }

    /// <summary>Called after an arithmetic instruction that modifies flags.</summary>
    public void NoteResult(Register destination = Register.None)
    {
        ZeroTestRegister = Register.None;
        var resultSignBit = destination.IsGPR16() ? 0x8000 : 0;
        // The flags come from the value in <paramref name="destination"/>, so a literal result only means the lifter lost
        // the register (a stale constant). Branching on the register keeps the condition true to the code instead of
        // asserting a literal comparison the program never made.
        _flags = arith.LastResult is ConstExpr or FloatExpr && destination.IsGPR()
            ? new(FlagSource.Result, new NativeExpr(destination.ToString().ToLowerInvariant()) { Producer = "branch-register" }, null, ResultSignBit: resultSignBit)
            : new(FlagSource.Result, arith.LastResult, null, ResultSignBit: resultSignBit);
        _resultRegister = destination;
        if (destination is Register.RAX or Register.EAX or Register.AX or Register.AH)
            _ahFloatFlags = default;
    }

    private Register _resultRegister;
    private Expr? _preSpill;
    private Dictionary<Register, Expr>? _preSpillRegs;

    /// <summary>
    /// Call before spilling live-out registers at a conditional branch. If the flag-setting result still sits in its
    /// destination register and the spill stores it to a local, the condition must read that local afterwards —
    /// re-evaluating <c>num - 1</c> after <c>num = num - 1</c> was stored would subtract twice. The same holds for
    /// <c>cmp</c>/<c>test</c> operands: <c>inc ebx; cmp ebx, n</c> compares the register, which the spill turns into the
    /// loop variable, so <c>num + 1 &lt; n</c> must become <c>num &lt; n</c>.
    /// </summary>
    public void BeforeSpill()
    {
        _preSpill = _flags.Source == FlagSource.Result && _resultRegister != Register.None ? regs.Get(_resultRegister) : null;
        _preSpillRegs = regs.Snapshot();
    }

    public void AfterSpill()
    {
        if (_preSpillRegs is { } before)
            foreach (var (r, old) in before)
                if (old is not LocalExpr && regs.TryGet(r, out var now) && now is LocalExpr spilledLocal && !ReferenceEquals(now, old)
                    && ReadsLocal(old, spilledLocal))   // only self-referencing values (num + 1 stored into num) go stale
                    ReplaceExpr(old, spilledLocal);
        _preSpillRegs = null;
        if (_preSpill is null || !ReferenceEquals(_preSpill, _flags.Left)) return;
        if (regs.Get(_resultRegister) is LocalExpr spilled && !ReferenceEquals(spilled, _preSpill))
            _flags = _flags with { Left = spilled };
        _preSpill = null;
    }

    public void ReplaceExpr(Expr old, Expr replacement)
    {
        _flags = _flags with { Left = ReplaceIn(_flags.Left, old, replacement, structural: false), Right = ReplaceIn(_flags.Right, old, replacement, structural: false) };
        _ahFloatFlags = _ahFloatFlags with { Left = ReplaceIn(_ahFloatFlags.Left, old, replacement, structural: false), Right = ReplaceIn(_ahFloatFlags.Right, old, replacement, structural: false) };
        _fpuFlags = _fpuFlags with { Left = ReplaceIn(_fpuFlags.Left, old, replacement, structural: false), Right = ReplaceIn(_fpuFlags.Right, old, replacement, structural: false) };
    }

    public void ReplaceStructurallyEqual(Expr old, Expr replacement)
    {
        var structural = RegisterTracker.IsCompoundOrMemory(old);
        _flags = _flags with { Left = ReplaceIn(_flags.Left, old, replacement, structural), Right = ReplaceIn(_flags.Right, old, replacement, structural) };
        _ahFloatFlags = _ahFloatFlags with { Left = ReplaceIn(_ahFloatFlags.Left, old, replacement, structural), Right = ReplaceIn(_ahFloatFlags.Right, old, replacement, structural) };
        _fpuFlags = _fpuFlags with { Left = ReplaceIn(_fpuFlags.Left, old, replacement, structural), Right = ReplaceIn(_fpuFlags.Right, old, replacement, structural) };
    }

    public void MaterializeMemoryReads(Func<Expr, bool> readsMemory, Func<Expr, Expr> materialize)
    {
        var memo = new List<(Expr Source, Expr Replacement)>();
        MaterializeFlagState(ref _flags);
        MaterializeFlagState(ref _ahFloatFlags);
        MaterializeFlagState(ref _fpuFlags);

        void MaterializeFlagState(ref FlagState state)
        {
            if (state.Left is { } left && readsMemory(left))
                MaterializeOperand(left);
            if (state.Right is { } right && readsMemory(right))
                MaterializeOperand(right);
        }

        void MaterializeOperand(Expr expr)
        {
            foreach (var (src, rep) in memo)
            {
                if (ReferenceEquals(src, expr) || (RegisterTracker.IsCompoundOrMemory(expr) && RegisterTracker.AreStructurallyEqual(src, expr)))
                    return;
            }
            var replacement = materialize(expr);
            memo.Add((expr, replacement));
            ReplaceStructurallyEqual(expr, replacement);
        }
    }

    /// <summary>True when <paramref name="e"/> reads <paramref name="local"/> (directly or inside arithmetic/conversions).</summary>
    private static bool ReadsLocal(Expr e, LocalExpr local) => e switch
    {
        LocalExpr l => l.Local == local.Local,
        BinaryExpr b => ReadsLocal(b.Left, local) || ReadsLocal(b.Right, local),
        UnaryExpr u => ReadsLocal(u.Operand, local),
        ConvExpr c => ReadsLocal(c.Operand, local),
        IsInstExpr ii => ReadsLocal(ii.Operand, local),
        _ => false,
    };

    private static Expr? ReplaceIn(Expr? expr, Expr old, Expr replacement, bool structural)
    {
        if (expr is null) return null;
        if (ReferenceEquals(expr, old) || (structural && RegisterTracker.AreStructurallyEqual(expr, old))) return replacement;
        // Rebuild only when a child changed, so unchanged operands keep their identity (other checks compare references).
        switch (expr)
        {
            case BinaryExpr b when ReplaceIn(b.Left, old, replacement, structural) is var l && ReplaceIn(b.Right, old, replacement, structural) is var r:
                return ReferenceEquals(l, b.Left) && ReferenceEquals(r, b.Right) ? b : new BinaryExpr(b.Op, l!, r!, b.Kind);
            case UnaryExpr u when ReplaceIn(u.Operand, old, replacement, structural) is var o:
                return ReferenceEquals(o, u.Operand) ? u : new UnaryExpr(u.Op, o!);
            case ConvExpr c when ReplaceIn(c.Operand, old, replacement, structural) is var co:
                return ReferenceEquals(co, c.Operand) ? c : new ConvExpr(co!, c.Type);
            case IsInstExpr ii when ReplaceIn(ii.Operand, old, replacement, structural) is var io:
                return ReferenceEquals(io, ii.Operand) ? ii : new IsInstExpr(io!, ii.Type);
            case CompareExpr c when ReplaceIn(c.Left, old, replacement, structural) is var cl && ReplaceIn(c.Right, old, replacement, structural) is var cr:
                return ReferenceEquals(cl, c.Left) && ReferenceEquals(cr, c.Right) ? c : new CompareExpr(c.Condition, cl!, cr!);
            default:
                return expr;
        }
    }

    private MarkerExpr? ProvenanceMarkerOf(Expr expr) =>
        regs.ProvenanceMarker(expr)
        ?? (expr is LocalExpr local ? regs.GetSpillOrigin(local.Local) as MarkerExpr : null);

    /// <summary>Emits a conditional branch. <paramref name="isInitPath"/> identifies runtime-initialization blocks.</summary>
    public void EmitConditional(EmitContext ctx, in Instruction ins, NativeBlock target, NativeBlock? fallthrough, Func<NativeBlock, bool> isInitPath)
    {
        if (target.IsTrap)
        {
            if (TryExtractProvenBoxCheck(ConditionMapper.Map(_flags, ins.ConditionCode), out var boxedObj, out var typeDefIndex))
                regs.RecordProvenBoxType(fallthrough, boxedObj, typeDefIndex);
            ElidedChecks++;
            return;
        }
        var cond = ConditionMapper.Map(_flags, ins.ConditionCode);
        if (cond is null)
        {
            // No exact model for this condition (e.g. parity/overflow after integer arithmetic):
            // keep the branch as visible residue instead of silently taking the fallthrough.
            new NativeExpr(ins.ToString(), ValueKind.I4) { Producer = "branch-instruction" }.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Brtrue, target.Label);
            return;
        }
        // Inline sealed-type test: exact descriptor equality is isinst.
        // This must precede the runtime-check elision below, which would
        // otherwise drop the branch as descriptor boilerplate.
        if (mem is not null && mem.TryResolveExactKlassCast(cond, ProvenanceMarkerOf,
                out var castObj, out var castTarget, out var castEqual))
        {
            new IsInstExpr(castObj, castTarget).Emit(ctx);
            ctx.IL.Add(castEqual ? CilOpCodes.Brtrue : CilOpCodes.Brfalse, target.Label);
            return;
        }
        if (ConditionMapper.IsRuntimeCheck(cond))
        {
            ElidedChecks++;
            if (fallthrough is not null && isInitPath(fallthrough) && !isInitPath(target)) ctx.IL.Add(CilOpCodes.Br, target.Label);
            return;
        }
        MaterializeConditionOperands(ctx, cond).Emit(ctx);
        ctx.IL.Add(CilOpCodes.Brtrue, target.Label);
    }

    /// <summary>
    /// EqOrUnordered/OrderedNe emission reads each operand again for its IsNaN terms, so
    /// non-trivial operands are first stored to locals and read back from there.
    /// </summary>
    private CompareExpr MaterializeConditionOperands(EmitContext ctx, CompareExpr cond)
    {
        if (cond.Condition is not (Condition.EqOrUnordered or Condition.OrderedNe)) return cond;
        var left = Materialize(cond.Left);
        var right = ReferenceEquals(cond.Right, cond.Left) ? left : Materialize(cond.Right);
        return ReferenceEquals(left, cond.Left) && ReferenceEquals(right, cond.Right)
            ? cond
            : new CompareExpr(cond.Condition, left, right);

        Expr Materialize(Expr e)
        {
            if (e is LocalExpr or ConstExpr or FloatExpr or ArgExpr) return e;
            var f = ctx.Module.CorLibTypeFactory;
            var type = e.Type ?? (e.Kind == ValueKind.R4 ? f.Single : f.Double);
            var tmp = regs.NewLocal(type);
            Expr.EmitAs(ctx, e, type);
            ctx.IL.Add(CilOpCodes.Stloc, tmp);
            return new LocalExpr(tmp);
        }
    }

    private static bool ContainsNativeExpr(Expr expr) => expr switch
    {
        NativeExpr or StackAddrExpr => true,
        UnaryExpr u => ContainsNativeExpr(u.Operand),
        BinaryExpr b => ContainsNativeExpr(b.Left) || ContainsNativeExpr(b.Right),
        CompareExpr c => ContainsNativeExpr(c.Left) || ContainsNativeExpr(c.Right),
        ConvExpr k => ContainsNativeExpr(k.Operand),
        IsInstExpr ii => ContainsNativeExpr(ii.Operand),
        IndirectExpr ind => ContainsNativeExpr(ind.Pointer),
        FieldExpr f => ContainsNativeExpr(f.Instance),
        ArrayElementExpr ae => ContainsNativeExpr(ae.Array) || ContainsNativeExpr(ae.Index),
        CondSelectExpr s => ContainsNativeExpr(s.Cond) || ContainsNativeExpr(s.TrueVal) || ContainsNativeExpr(s.FalseVal),
        _ => false,
    };

    /// <summary>True for float conditions whose emission tests operands for NaN.</summary>
    private static bool IsNaNCondition(CompareExpr cond) =>
        cond.Condition is Condition.Unordered or Condition.Ordered or Condition.EqOrUnordered or Condition.OrderedNe;

    private static bool TryExtractProvenBoxCheck(CompareExpr? cond, out Expr boxedObj, out int typeDefIndex)
    {
        if (cond is { Condition: Condition.Ne, Left: var left, Right: var right })
        {
            if (MatchBoxCheckSide(left, right, out boxedObj, out typeDefIndex)
                || MatchBoxCheckSide(right, left, out boxedObj, out typeDefIndex))
                return true;
        }
        boxedObj = null!;
        typeDefIndex = -1;
        return false;

        static bool MatchBoxCheckSide(Expr objSide, Expr typeSide, out Expr obj, out int td)
        {
            if (objSide is MarkerExpr { Marker: MarkerKind.ElementClass, Base: { Kind: ValueKind.Ref } candidate }
                && typeSide is MarkerExpr { Marker: MarkerKind.ElementClass or MarkerKind.TypeInfo, Index: >= 0 and var idx })
            {
                obj = candidate;
                td = idx;
                return true;
            }
            obj = null!;
            td = -1;
            return false;
        }
    }

    /// <summary>setcc reg → reg = (condition).</summary>
    public void EmitSet(EmitContext ctx, in Instruction ins)
    {
        var cond = ConditionMapper.Map(_flags, ins.ConditionCode);
        if (cond is not null && mem is not null && mem.TryResolveExactKlassCast(cond, ProvenanceMarkerOf,
                out var castObj, out var castTarget, out var castEqual))
        {
            regs.Set(ins.Op0Register, new CompareExpr(
                castEqual ? Condition.Ne : Condition.Eq,
                new IsInstExpr(castObj, castTarget), new ConstExpr(0, ValueKind.I4)));
            return;
        }
        // Unresolved operands must not be duplicated into NaN tests; keep the whole
        // condition as residue in that case.
        if (cond is null || (IsNaNCondition(cond) && (ContainsNativeExpr(cond.Left) || ContainsNativeExpr(cond.Right))))
        {
            regs.Set(ins.Op0Register, new NativeExpr(ins.ToString(), ValueKind.I4) { Producer = "branch-instruction" });
            return;
        }
        regs.Set(ins.Op0Register, MaterializeConditionOperands(ctx, cond));
    }

    /// <summary>sbb reg, reg → reg = CF ? -1 : 0.</summary>
    public bool EmitSbb(EmitContext ctx, in Instruction ins)
    {
        if (ins.Mnemonic != Mnemonic.Sbb || ins.OpCount != 2
            || ins.Op0Kind != OpKind.Register || ins.Op1Kind != OpKind.Register
            || ins.Op0Register != ins.Op1Register)
            return false;

        Expr? carry = _flags.Source == FlagSource.Test
            ? new ConstExpr(0, ValueKind.I4)
            : ConditionMapper.Map(_flags, ConditionCode.b);
        if (carry is null) return false;

        ZeroTestRegister = Register.None;
        Expr res = new UnaryExpr(CilOpCodes.Neg, carry);
        if (ins.Op0Register.IsGPR64())
            res = new ConvExpr(res, ctx.Module.CorLibTypeFactory.Int64);
        regs.Set(ins.Op0Register, res);
        _flags = new(FlagSource.Result, res, null);
        _resultRegister = ins.Op0Register;
        return true;
    }

    /// <summary>adc dst, src → dst = dst + src + (CF ? 1 : 0).</summary>
    public bool EmitAdc(EmitContext ctx, in Instruction ins, OperandWriter writer)
    {
        if (ins.Mnemonic != Mnemonic.Adc || ins.OpCount != 2) return false;
        Expr? carry = _flags.Source == FlagSource.Test
            ? new ConstExpr(0, ValueKind.I4)
            : ConditionMapper.Map(_flags, ConditionCode.b);

        var width = ins.Op0Kind == OpKind.Register ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize();
        var kind = width == 8 ? ValueKind.I8 : ValueKind.I4;
        var lhs = ops.Read(ins, 0);
        var rhs = ops.Read(ins, 1);
        var f = ctx.Module.CorLibTypeFactory;

        Expr sum = lhs is ConstExpr lc && rhs is ConstExpr rc
            ? new ConstExpr(kind == ValueKind.I8 ? unchecked(lc.Value + rc.Value) : unchecked((int)lc.Value + (int)rc.Value), kind)
            : new BinaryExpr(CilOpCodes.Add, lhs, rhs, kind);
        if (carry is not null && carry is not ConstExpr { Value: 0 })
        {
            var cExpr = kind == ValueKind.I8 ? (Expr)new ConvExpr(carry, f.Int64) : carry;
            sum = new BinaryExpr(CilOpCodes.Add, sum, cExpr, kind);
        }

        ZeroTestRegister = Register.None;
        writer.Write(ctx, ins, sum);
        _flags = new(FlagSource.Result, sum, null);
        _resultRegister = ins.Op0Kind == OpKind.Register ? ins.Op0Register : Register.None;
        return true;
    }

    /// <summary>cmovcc dst, src → dst = cond ? src : dst, materialized into a local with a small diamond.</summary>
    public void EmitCmov(EmitContext ctx, in Instruction ins)
    {
        var cond = ConditionMapper.Map(_flags, ins.ConditionCode);
        var src = ops.Read(ins, 1);
        var old = regs.Get(ins.Op0Register);
        // Inline sealed-type cast: cmove dst, obj over a null preset (or
        // cmovne dst, null over the object) is exactly `obj as T`.
        if (cond is not null && mem is not null && mem.TryResolveExactKlassCast(cond, ProvenanceMarkerOf,
                out var castObj, out var castTarget, out var castEqual))
        {
            var srcIsObj = MemoryResolver.SameCastValue(src, castObj);
            var oldIsObj = MemoryResolver.SameCastValue(old, castObj);
            var srcIsNull = src is ConstExpr { Value: 0 };
            var oldIsNull = old is ConstExpr { Value: 0 };
            if ((castEqual && srcIsObj && oldIsNull) || (!castEqual && srcIsNull && oldIsObj))
            {
                regs.Set(ins.Op0Register, new IsInstExpr(castObj, castTarget));
                return;
            }
            Diagnostics.ShapeCounters.Hit("exact-klass-cast-decline:cmov-shape");
        }
        // Unresolved operands must not be duplicated into NaN tests; keep the whole
        // condition as residue in that case.
        if (cond is null || (IsNaNCondition(cond) && (ContainsNativeExpr(cond.Left) || ContainsNativeExpr(cond.Right))))
        {
            regs.Set(ins.Op0Register, new NativeExpr(ins.ToString()) { Producer = "branch-instruction" });
            return;
        }

        var f = ctx.Module.CorLibTypeFactory;
        var type = old.Type ?? src.Type ?? (ins.Op0Register.IsGPR64() ? f.Int64 : f.Int32);
        var temp = regs.NewLocal(type);
        var elseLabel = new CilInstructionLabel();
        var endLabel = new CilInstructionLabel();
        MaterializeConditionOperands(ctx, cond).Emit(ctx);
        ctx.IL.Add(CilOpCodes.Brfalse, elseLabel);
        Expr.EmitAs(ctx, src, type);
        ctx.IL.Add(CilOpCodes.Stloc, temp);
        ctx.IL.Add(CilOpCodes.Br, endLabel);
        elseLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        Expr.EmitAs(ctx, old, type);
        ctx.IL.Add(CilOpCodes.Stloc, temp);
        endLabel.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        regs.Set(ins.Op0Register, new LocalExpr(temp));
    }

}
