using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using E = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Clean-room backwards bitwise-liveness simplifier over lifted <see cref="Expr"/> trees.
/// When a consumer only demands a subset of bits (byte/word/bool stores, masks, partial-register
/// reads such as <c>SETcc</c> low-byte merges over stale upper bits), dead upper-bit merges and
/// dead zero/sign extensions are stripped without affecting any demanded bit or side effect.
/// </summary>
internal static class DemandedBits
{
    internal static ulong MaskForWidth(int byteWidth) => byteWidth switch
    {
        <= 0 => 0UL,
        1 => 0xFFUL,
        2 => 0xFFFFUL,
        3 => 0xFFFFFFUL,
        4 => 0xFFFFFFFFUL,
        _ => ulong.MaxValue,
    };

    internal static ulong MaskForType(TypeSignature? type)
    {
        if (type is null) return ulong.MaxValue;
        return type.ElementType switch
        {
            E.Boolean or E.I1 or E.U1 => 0xFFUL,
            E.I2 or E.U2 or E.Char => 0xFFFFUL,
            E.I4 or E.U4 => 0xFFFFFFFFUL,
            E.I8 or E.U8 => ulong.MaxValue,
            _ => ulong.MaxValue,
        };
    }

    /// <summary>
    /// Conservative bitmask of bits proven to be <c>0</c> in <paramref name="expr"/>.
    /// Bit <c>i</c> is set only when it is guaranteed zero on every execution.
    /// </summary>
    internal static ulong KnownZeroBits(Expr expr, int depth = 0)
    {
        if (depth >= 12) return 0UL;
        return expr switch
        {
            ConstExpr c when c.Kind == ValueKind.I4 => ~unchecked((ulong)(uint)c.Value),
            ConstExpr c when c.Kind == ValueKind.I8 => ~unchecked((ulong)c.Value),
            CompareExpr => ~1UL,
            IsInstExpr => 0UL,
            ConvExpr cv when cv.Type is { } t && t.ElementType is E.Boolean => ~1UL,
            ConvExpr cv when cv.Type is { } t && t.ElementType is E.U1 => ~0xFFUL,
            ConvExpr cv when cv.Type is { } t && t.ElementType is E.U2 or E.Char => ~0xFFFFUL,
            ConvExpr cv when cv.Type is { } t && t.ElementType is E.U4 => ~0xFFFFFFFFUL,
            ConvExpr cv when cv.Type is { } t && t.ElementType is E.I4 or E.I8
                && cv.Operand.Kind == ValueKind.I4
                && cv.Operand.Type?.ElementType is E.Boolean or E.U1 or E.U2 or E.Char or E.U4
                => KnownZeroBits(cv.Operand, depth + 1),
            BinaryExpr { Op.Code: CilCode.And } b
                => KnownZeroBits(b.Left, depth + 1) | KnownZeroBits(b.Right, depth + 1),
            BinaryExpr { Op.Code: CilCode.Or } b
                => KnownZeroBits(b.Left, depth + 1) & KnownZeroBits(b.Right, depth + 1),
            BinaryExpr { Op.Code: CilCode.Xor } b
                => KnownZeroBits(b.Left, depth + 1) & KnownZeroBits(b.Right, depth + 1),
            BinaryExpr { Op.Code: CilCode.Shl, Right: ConstExpr sc } b
                when sc.Value is >= 0 and < 64
                => ShiftLeftKnownZero(b.Kind, KnownZeroBits(b.Left, depth + 1), (int)sc.Value),
            BinaryExpr { Op.Code: CilCode.Shr_Un, Right: ConstExpr sc } b
                when sc.Value is >= 0 and < 64
                => ShiftRightLogicalKnownZero(b.Kind, KnownZeroBits(b.Left, depth + 1), (int)sc.Value),
            LocalExpr { Type: { } lt } => ZeroBitsForUnsignedType(lt),
            ArgExpr { Type: { } at } => ZeroBitsForUnsignedType(at),
            FieldExpr { Type: { } ft } => ZeroBitsForUnsignedType(ft),
            StaticFieldExpr { Type: { } sft } => ZeroBitsForUnsignedType(sft),
            ArrayElementExpr { Type: { } et } => ZeroBitsForUnsignedType(et),
            _ => 0UL,
        };
    }

    private static ulong ZeroBitsForUnsignedType(TypeSignature t) => t.ElementType switch
    {
        E.Boolean => ~1UL,
        E.U1 => ~0xFFUL,
        E.U2 or E.Char => ~0xFFFFUL,
        E.U4 => ~0xFFFFFFFFUL,
        _ => 0UL,
    };

    private static ulong ShiftLeftKnownZero(ValueKind kind, ulong innerZero, int shift)
    {
        var width = kind == ValueKind.I4 ? 32 : 64;
        var s = shift & (width - 1);
        var widthMask = width == 32 ? 0xFFFFFFFFUL : ulong.MaxValue;
        var lowZeros = s == 0 ? 0UL : (1UL << s) - 1UL;
        return ((innerZero << s) | lowZeros) | ~widthMask;
    }

    private static ulong ShiftRightLogicalKnownZero(ValueKind kind, ulong innerZero, int shift)
    {
        var width = kind == ValueKind.I4 ? 32 : 64;
        var s = shift & (width - 1);
        if (width == 32)
        {
            var inner32 = innerZero & 0xFFFFFFFFUL;
            var shifted = s == 0 ? inner32 : (inner32 >> s) | (0xFFFFFFFFUL << (32 - s));
            return (shifted & 0xFFFFFFFFUL) | ~0xFFFFFFFFUL;
        }
        return s == 0 ? innerZero : (innerZero >> s) | (ulong.MaxValue << (64 - s));
    }

    /// <summary>
    /// True only when <paramref name="expr"/> has no observable side effect and cannot trap
    /// (never true for memory loads, calls, allocations, or indirect dereferences).
    /// A <see cref="NativeExpr"/> with zero demanded bits may be dropped when it is pure residue
    /// carried solely in dead upper bits of a register merge (e.g. <c>(rax &amp; ~0xFF) | flag</c>).
    /// </summary>
    internal static bool IsPure(Expr expr) => expr switch
    {
        ConstExpr or FloatExpr or LocalExpr or ArgExpr => true,
        // A compare is only as pure as its operands: a field load
        // wrapped in a comparison must not drop with the dead bits.
        CompareExpr cmp => IsPure(cmp.Left) && IsPure(cmp.Right),
        NativeExpr { Producer: "unknown-register" or "unhandled-instruction" or "branch-instruction" or "packed-lane" } => true,
        NativeExpr => false,
        BinaryExpr b => IsPure(b.Left) && IsPure(b.Right),
        UnaryExpr u => IsPure(u.Operand),
        ConvExpr c => IsPure(c.Operand),
        CondSelectExpr cs => IsPure(cs.Cond) && IsPure(cs.TrueVal) && IsPure(cs.FalseVal),
        _ => false,
    };

    /// <summary>
    /// Simplifies <paramref name="expr"/> assuming only bits set in <paramref name="demandedMask"/>
    /// are observed by the consumer.
    /// </summary>
    internal static Expr Simplify(Expr expr, ulong demandedMask, int maxDepth = 16)
    {
        if (maxDepth <= 0) return expr;
        if (expr.Kind is not (ValueKind.I4 or ValueKind.I8))
            return expr;

        var widthMask = expr.Kind == ValueKind.I4 ? 0xFFFFFFFFUL : ulong.MaxValue;
        var demanded = demandedMask & widthMask;

        if (demanded == 0UL)
            return IsPure(expr) ? new ConstExpr(0, expr.Kind) : expr;

        // Fast check: if every demanded bit is already proven zero and expr is pure, collapse to 0.
        if (expr is ConstExpr { Value: 0 })
            return expr;
        if ((demanded & ~KnownZeroBits(expr)) == 0UL && IsPure(expr))
            return new ConstExpr(0, expr.Kind);

        switch (expr)
        {
            case BinaryExpr b:
                return SimplifyBinary(b, demanded, widthMask, maxDepth - 1);
            case ConvExpr cv:
                return SimplifyConv(cv, demanded, maxDepth - 1);
            case UnaryExpr { Op.Code: CilCode.Not } u:
            {
                var inner = Simplify(u.Operand, demanded, maxDepth - 1);
                return ReferenceEquals(inner, u.Operand) ? u : new UnaryExpr(u.Op, inner);
            }
            default:
                return expr;
        }
    }

    private static Expr SimplifyBinary(BinaryExpr b, ulong demanded, ulong widthMask, int depth)
    {
        switch (b.Op.Code)
        {
            case CilCode.And:
            {
                if (b.Right is ConstExpr rc && TrySimplifyAndConst(b.Left, rc, b.Kind, demanded, widthMask, depth) is { } rRes)
                    return rRes;
                if (b.Left is ConstExpr lc && TrySimplifyAndConst(b.Right, lc, b.Kind, demanded, widthMask, depth) is { } lRes)
                    return lRes;
                var l = Simplify(b.Left, demanded, depth);
                var r = Simplify(b.Right, demanded, depth);
                if (ReferenceEquals(l, b.Left) && ReferenceEquals(r, b.Right)) return b;
                return new BinaryExpr(b.Op, l, r, b.Kind);
            }
            case CilCode.Or:
            case CilCode.Xor:
            {
                var l = Simplify(b.Left, demanded, depth);
                var r = Simplify(b.Right, demanded, depth);
                if (IsZeroConst(l)) return MatchKind(r, b.Kind);
                if (IsZeroConst(r)) return MatchKind(l, b.Kind);
                if (ReferenceEquals(l, b.Left) && ReferenceEquals(r, b.Right)) return b;
                return new BinaryExpr(b.Op, l, r, b.Kind);
            }
            case CilCode.Add:
            case CilCode.Sub:
            case CilCode.Mul:
            {
                var lowMask = FillLowBits(demanded) & widthMask;
                var l = Simplify(b.Left, lowMask, depth);
                var r = Simplify(b.Right, lowMask, depth);
                if (ReferenceEquals(l, b.Left) && ReferenceEquals(r, b.Right)) return b;
                return new BinaryExpr(b.Op, l, r, b.Kind);
            }
            case CilCode.Shl when b.Right is ConstExpr sc && sc.Value is >= 0 and < 64:
            {
                var width = b.Kind == ValueKind.I4 ? 32 : 64;
                var shift = (int)(sc.Value & (width - 1));
                var innerMask = demanded >> shift;
                if (innerMask == 0UL && IsPure(b.Left))
                    return new ConstExpr(0, b.Kind);
                var l = Simplify(b.Left, innerMask, depth);
                if (ReferenceEquals(l, b.Left)) return b;
                if (shift == 0) return MatchKind(l, b.Kind);
                return new BinaryExpr(b.Op, l, b.Right, b.Kind);
            }
            case CilCode.Shr_Un when b.Right is ConstExpr sc && sc.Value is >= 0 and < 64:
            {
                var width = b.Kind == ValueKind.I4 ? 32 : 64;
                var shift = (int)(sc.Value & (width - 1));
                var innerMask = (demanded << shift) & widthMask;
                if (innerMask == 0UL && IsPure(b.Left))
                    return new ConstExpr(0, b.Kind);
                var l = Simplify(b.Left, innerMask, depth);
                if (ReferenceEquals(l, b.Left)) return b;
                if (shift == 0) return MatchKind(l, b.Kind);
                return new BinaryExpr(b.Op, l, b.Right, b.Kind);
            }
            default:
                return b;
        }
    }

    private static Expr? TrySimplifyAndConst(
        Expr other, ConstExpr maskConst, ValueKind kind, ulong demanded, ulong widthMask, int depth)
    {
        var cMask = (kind == ValueKind.I4
            ? unchecked((ulong)(uint)maskConst.Value)
            : unchecked((ulong)maskConst.Value)) & widthMask;

        var eff = demanded & cMask;
        if (eff == 0UL)
            return IsPure(other) ? new ConstExpr(0, kind) : null;

        var simplified = Simplify(other, eff, depth);
        // Strip the mask if every demanded bit cleared by the mask is already zero in `simplified`.
        var clearedDemanded = demanded & ~cMask;
        if ((clearedDemanded & ~KnownZeroBits(simplified)) == 0UL)
            return MatchKind(simplified, kind);

        if (!ReferenceEquals(simplified, other))
            return new BinaryExpr(CilOpCodes.And, simplified, maskConst, kind);
        return null;
    }

    private static Expr SimplifyConv(ConvExpr cv, ulong demanded, int depth)
    {
        if (cv.Type is not { } target) return cv;
        var opKind = cv.Operand.Kind;
        if (opKind is not (ValueKind.I4 or ValueKind.I8)) return cv;

        // Narrowing/sign-extending conversions preserve the low N bits identically.
        // If NO demanded bit lies above those N bits, the extension is completely dead.
        ulong preservedLowBits = target.ElementType switch
        {
            E.I1 or E.U1 => 0xFFUL,
            E.I2 or E.U2 or E.Char => 0xFFFFUL,
            E.I4 or E.U4 => 0xFFFFFFFFUL,
            E.I8 or E.U8 => opKind == ValueKind.I4 ? 0xFFFFFFFFUL : ulong.MaxValue,
            _ => 0UL,
        };

        if (preservedLowBits == 0UL) return cv;

        // Only strip when every demanded bit is strictly preserved from the operand.
        if ((demanded & ~preservedLowBits) == 0UL)
        {
            var inner = Simplify(cv.Operand, demanded, depth);
            // If only low <= 32 bits are demanded, widening I4 -> I8 is dead (and narrowing I1/I2 is dead).
            if (target.ElementType is E.I1 or E.U1 or E.I2 or E.U2 or E.Char)
                return inner;
            if (inner.Kind == cv.Kind)
                return inner;
            if (demanded <= 0xFFFFFFFFUL && target.ElementType is E.I8 or E.U8 && inner.Kind == ValueKind.I4)
                return inner;
            if (cv.Kind == ValueKind.I4 && demanded <= 0xFFFFFFFFUL && inner is ConstExpr ic)
                return new ConstExpr(unchecked((int)ic.Value), ValueKind.I4, ic.FromFloatBits);
            if (!ReferenceEquals(inner, cv.Operand))
                return new ConvExpr(inner, target);
            return cv;
        }

        return cv;
    }

    private static Expr MatchKind(Expr e, ValueKind kind) =>
        e.Kind == kind || e is not ConstExpr c
            ? e
            : new ConstExpr(kind == ValueKind.I4 ? unchecked((int)c.Value) : c.Value, kind, c.FromFloatBits);

    private static bool IsZeroConst(Expr e) => e is ConstExpr { Value: 0 };

    private static ulong FillLowBits(ulong mask)
    {
        if (mask == 0UL) return 0UL;
        mask |= mask >> 1;
        mask |= mask >> 2;
        mask |= mask >> 4;
        mask |= mask >> 8;
        mask |= mask >> 16;
        mask |= mask >> 32;
        return mask;
    }
}
