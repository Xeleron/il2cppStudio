using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Flag state produced by cmp / test / comiss / flag-setting arithmetic.</summary>
public enum FlagSource { None, Compare, Test, FloatCompare, FloatAhMask, Result }

public readonly record struct FlagState(FlagSource Source, Expr? Left, Expr? Right, byte AhMask = 0, int ResultSignBit = 0);

/// <summary>
/// Maps x86 condition codes to <see cref="CompareExpr"/> conditions given the current flag state.
/// Returns null when the condition has no exact model here (parity/overflow after integer
/// arithmetic, unknown flag state); callers must keep such a condition as visible residue
/// rather than dropping the branch or inventing a value.
/// </summary>
public static class ConditionMapper
{
    public static CompareExpr? Map(FlagState flags, ConditionCode cc)
    {
        var zero32 = new ConstExpr(0, ValueKind.I4);
        switch (flags.Source)
        {
            case FlagSource.Compare when flags.Left is { } a && flags.Right is { } b:
                return Cmp(cc, a, b);
            case FlagSource.FloatCompare when flags.Left is { } a && flags.Right is { } b:
                return FloatCmp(cc, a, b);
            case FlagSource.FloatAhMask when flags.Left is { } a && flags.Right is { } b:
                return FloatMask(flags.AhMask, cc, a, b);
            case FlagSource.Test when flags.Left is { } a && flags.Right is { } b:
            {
                // `test a,b` ANDs the operands: ZF = (a & b) == 0, SF = sign of a & b, CF = OF = 0.
                var value = ReferenceEquals(a, b) || SameRegisterValue(a, b)
                    ? a
                    : new BinaryExpr(CilOpCodes.And, a, b, a.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                // With CF = OF = 0 the unsigned codes reduce to the zero test: b is never taken,
                // ae always, be is ZF and a is !ZF (for distinct operands this is (a & b) == 0 / != 0).
                return cc switch
                {
                    ConditionCode.b or ConditionCode.o => Constant(false),
                    ConditionCode.ae or ConditionCode.no => Constant(true),
                    ConditionCode.be => new CompareExpr(Condition.Eq, value, zero32),
                    ConditionCode.a => new CompareExpr(Condition.Ne, value, zero32),
                    _ => ZeroTest(cc, value, zero32),
                };
            }
            case FlagSource.Result when flags.Left is { } r:
                return ResultCondition(cc, r, flags.ResultSignBit, zero32);
            default:
                return null;
        }
    }

    private static CompareExpr Constant(bool value) =>
        new(value ? Condition.Eq : Condition.Ne, new ConstExpr(0, ValueKind.I4), new ConstExpr(0, ValueKind.I4));

    private static CompareExpr? ResultCondition(ConditionCode cc, Expr result, int resultSignBit, Expr zero32)
    {
        // A compare-exchange records its ZF outcome as a comparison expression:
        // ZF is set exactly when the original value equalled the comparand.
        if (result is CompareExpr exchange)
            return exchange.Condition == Condition.Gt
                // bt: CF is the selected bit, recorded as (bit > 0).
                ? cc switch
                {
                    ConditionCode.b => exchange,
                    ConditionCode.ae => new CompareExpr(Condition.Le, exchange.Left, exchange.Right),
                    _ => null,
                }
                : cc switch
                {
                    ConditionCode.e => new CompareExpr(Condition.Eq, exchange.Left, exchange.Right),
                    ConditionCode.ne => new CompareExpr(Condition.Ne, exchange.Left, exchange.Right),
                    _ => null,
                };
        // Word arithmetic sets SF from bit 15, even when the tracked result lives in an int.
        if (resultSignBit != 0)
        {
            if (cc is ConditionCode.s or ConditionCode.ns)
            {
                var sign = new BinaryExpr(CilOpCodes.And, result, new ConstExpr(resultSignBit, ValueKind.I4), ValueKind.I4);
                return new CompareExpr(cc == ConditionCode.s ? Condition.Ne : Condition.Eq, sign, zero32);
            }
            if (cc is ConditionCode.e or ConditionCode.ne)
                return ZeroTest(cc, result, zero32);
            if (cc == ConditionCode.b)
                return CarryFromResult(result, zero32);
            // Signed order conditions need the word overflow flag, which the tracked
            // full-width result does not determine; decline instead of guessing.
            return null;
        }
        if (cc == ConditionCode.b)
            return CarryFromResult(result, zero32);
        if (cc is ConditionCode.l or ConditionCode.ge or ConditionCode.le or ConditionCode.g)
            return SignedResultOrder(cc, result) ?? (cc is ConditionCode.le or ConditionCode.g ? ZeroTest(cc, result, zero32) : null);
        return ZeroTest(cc, result, zero32);
    }

    /// <summary>
    /// Exact signed order condition after flag-setting arithmetic, when the result expression
    /// still shows the operation. The naive result-vs-zero test is wrong when the operation
    /// overflows (SF != OF), so recover the comparison the flags actually encode:
    /// sub a,b compares a with b; add a,b compares a with -b; neg a compares 0 with a;
    /// and/or/xor clear OF, so the result-vs-zero test is exact there. Returns null when the
    /// operation shape is not recoverable (spilled local, shift, multiply, 64-bit add of two
    /// non-constants, ...), leaving the caller to fall back or decline.
    /// </summary>
    private static CompareExpr? SignedResultOrder(ConditionCode cc, Expr result)
    {
        var cond = cc switch
        {
            ConditionCode.l => Condition.Lt,
            ConditionCode.ge => Condition.Ge,
            ConditionCode.le => Condition.Le,
            _ => Condition.Gt,
        };
        switch (result)
        {
            case BinaryExpr { Op.Code: CilCode.Sub } sub:
                return new CompareExpr(cond, sub.Left, sub.Right);
            case BinaryExpr { Op.Code: CilCode.Add } add when add.Right is ConstExpr { Value: long.MinValue }:
                // a + long.MinValue ? 0 in infinite precision is decided for every a.
                return Constant(cond is Condition.Lt or Condition.Le);
            case BinaryExpr { Op.Code: CilCode.Add } add when add.Left is ConstExpr { Value: long.MinValue }:
                return Constant(cond is Condition.Lt or Condition.Le);
            case BinaryExpr { Op.Code: CilCode.Add } add when add.Right is ConstExpr rc:
                return new CompareExpr(cond, add.Left, NegatedConstant(rc));
            case BinaryExpr { Op.Code: CilCode.Add } add when add.Left is ConstExpr lc:
                return new CompareExpr(cond, add.Right, NegatedConstant(lc));
            case BinaryExpr { Op.Code: CilCode.Add, Kind: ValueKind.I4 } add:
                // Widen to 64 bits so -b cannot overflow: (long)a ? -(long)b. The +0L makes the
                // right operand I8-kind, which also widens the left operand at emission.
                return new CompareExpr(cond, add.Left,
                    new UnaryExpr(CilOpCodes.Neg, new BinaryExpr(CilOpCodes.Add, add.Right, new ConstExpr(0, ValueKind.I8), ValueKind.I8)));
            case UnaryExpr { Op.Code: CilCode.Neg } neg:
                return new CompareExpr(cond, new ConstExpr(0, neg.Operand.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4), neg.Operand);
            case BinaryExpr { Op.Code: CilCode.And or CilCode.Or or CilCode.Xor }:
                return new CompareExpr(cond, result, new ConstExpr(0, ValueKind.I4));
            default:
                return null;
        }

        static ConstExpr NegatedConstant(ConstExpr c) =>
            // -int.MinValue does not fit 32 bits; a 64-bit constant makes CompareExpr
            // widen the other operand to match.
            c.Value == int.MinValue
                ? new ConstExpr(-(long)int.MinValue, ValueKind.I8)
                : new ConstExpr(-c.Value, c.Kind);
    }

    private static CompareExpr? CarryFromResult(Expr result, Expr zero32) => result switch
    {
        UnaryExpr { Op.Code: CilCode.Neg } neg => new CompareExpr(Condition.Ne, neg.Operand, zero32),
        BinaryExpr { Op.Code: CilCode.Sub } sub => new CompareExpr(Condition.LtUn, sub.Left, sub.Right),
        BinaryExpr { Op.Code: CilCode.Add } add => new CompareExpr(Condition.LtUn, add, add.Left),
        _ => null,
    };

    private static bool SameRegisterValue(Expr a, Expr b) =>
        a is LocalExpr la && b is LocalExpr lb && la.Local == lb.Local;

    /// <summary>Conditions on a value whose flags are ZF = (value == 0), SF = sign(value), OF = 0.</summary>
    private static CompareExpr? ZeroTest(ConditionCode cc, Expr value, Expr zero) => cc switch
    {
        ConditionCode.e => new CompareExpr(Condition.Eq, value, zero),
        ConditionCode.ne => new CompareExpr(Condition.Ne, value, zero),
        ConditionCode.s or ConditionCode.l => new CompareExpr(Condition.Lt, value, zero),
        ConditionCode.ns or ConditionCode.ge => new CompareExpr(Condition.Ge, value, zero),
        ConditionCode.le => new CompareExpr(Condition.Le, value, zero),
        ConditionCode.g => new CompareExpr(Condition.Gt, value, zero),
        _ => null,
    };

    /// <summary>Signed codes (l/ge/le/g), unsigned codes (b/ae/be/a) and sign codes after integer cmp.</summary>
    private static CompareExpr? Cmp(ConditionCode cc, Expr a, Expr b) => cc switch
    {
        ConditionCode.e => new CompareExpr(Condition.Eq, a, b),
        ConditionCode.ne => new CompareExpr(Condition.Ne, a, b),
        ConditionCode.l => new CompareExpr(Condition.Lt, a, b),
        ConditionCode.ge => new CompareExpr(Condition.Ge, a, b),
        ConditionCode.le => new CompareExpr(Condition.Le, a, b),
        ConditionCode.g => new CompareExpr(Condition.Gt, a, b),
        ConditionCode.b => new CompareExpr(Condition.LtUn, a, b),
        ConditionCode.ae => new CompareExpr(Condition.GeUn, a, b),
        ConditionCode.be => new CompareExpr(Condition.LeUn, a, b),
        ConditionCode.a => new CompareExpr(Condition.GtUn, a, b),
        // SF is the sign of the wrapped difference a - b.
        ConditionCode.s => new CompareExpr(Condition.Lt, Difference(a, b), new ConstExpr(0, ValueKind.I4)),
        ConditionCode.ns => new CompareExpr(Condition.Ge, Difference(a, b), new ConstExpr(0, ValueKind.I4)),
        _ => null,
    };

    private static BinaryExpr Difference(Expr a, Expr b) =>
        new(CilOpCodes.Sub, a, b, a.Kind == ValueKind.I8 || b.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);

    /// <summary>
    /// Condition codes after comiss/ucomiss/comisd/ucomisd and the x87 compare-and-set-flags
    /// forms. Those set ZF/PF/CF from the unordered-aware result (greater: 000, less: CF,
    /// equal: ZF, unordered: ZF+PF+CF) and clear SF/OF, so the unsigned codes and parity are
    /// the meaningful ones and each maps to the exact truth set over
    /// {less, equal, greater, unordered}; the signed/sign/overflow codes reduce accordingly.
    /// </summary>
    private static CompareExpr? FloatCmp(ConditionCode cc, Expr a, Expr b) => cc switch
    {
        ConditionCode.e or ConditionCode.le => new CompareExpr(Condition.EqOrUnordered, a, b),
        ConditionCode.ne or ConditionCode.g => new CompareExpr(Condition.OrderedNe, a, b),
        ConditionCode.b => new CompareExpr(Condition.LtUn, a, b),
        ConditionCode.ae => new CompareExpr(Condition.Ge, a, b),
        ConditionCode.be => new CompareExpr(Condition.LeOrUnordered, a, b),
        ConditionCode.a => new CompareExpr(Condition.Gt, a, b),
        ConditionCode.p => new CompareExpr(Condition.Unordered, a, b),
        ConditionCode.np => new CompareExpr(Condition.Ordered, a, b),
        ConditionCode.l or ConditionCode.s or ConditionCode.o => Constant(false),
        ConditionCode.ge or ConditionCode.ns or ConditionCode.no => Constant(true),
        _ => null,
    };

    private static CompareExpr? FloatMask(byte mask, ConditionCode cc, Expr a, Expr b)
    {
        // The mask test itself clears OF/CF and (for the masks below, none of which reads the
        // sign bit) SF, so le/g after it are the e/ne conditions of the same mask.
        if (cc == ConditionCode.le) cc = ConditionCode.e;
        else if (cc == ConditionCode.g) cc = ConditionCode.ne;
        // AH after lahf / fnstsw ax carries ZF/C3 = 0x40 (equal), PF/C2 = 0x04 (unordered) and
        // CF/C0 = 0x01 (less); the test's ZF/PF then select the truth sets mapped here.
        return (mask, cc) switch
        {
            (0x44, ConditionCode.np) => new CompareExpr(Condition.Eq, a, b),
            (0x44, ConditionCode.p) => new CompareExpr(Condition.Ne, a, b),
            (0x44, ConditionCode.e) => new CompareExpr(Condition.OrderedNe, a, b),
            (0x44, ConditionCode.ne) => new CompareExpr(Condition.EqOrUnordered, a, b),
            (0x41, ConditionCode.e) => new CompareExpr(Condition.Gt, a, b),
            (0x41, ConditionCode.p) => new CompareExpr(Condition.GtUn, a, b),
            (0x41, ConditionCode.ne) => new CompareExpr(Condition.LeOrUnordered, a, b),
            (0x41, ConditionCode.np) => new CompareExpr(Condition.Le, a, b),
            (0x05, ConditionCode.e) => new CompareExpr(Condition.Ge, a, b),
            (0x05, ConditionCode.p) => new CompareExpr(Condition.GeOrUnordered, a, b),
            (0x05, ConditionCode.ne) => new CompareExpr(Condition.LtUn, a, b),
            (0x05, ConditionCode.np) => new CompareExpr(Condition.Lt, a, b),
            (0x45, ConditionCode.e) => new CompareExpr(Condition.Gt, a, b),
            (0x45, ConditionCode.p) => new CompareExpr(Condition.Gt, a, b),
            (0x45, ConditionCode.ne) => new CompareExpr(Condition.LeOrUnordered, a, b),
            (0x45, ConditionCode.np) => new CompareExpr(Condition.LeOrUnordered, a, b),
            (0x40, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.EqOrUnordered, a, b),
            (0x40, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.OrderedNe, a, b),
            (0x01, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.LtUn, a, b),
            (0x01, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.Ge, a, b),
            (0x04, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.Ordered, a, b),
            (0x04, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.Unordered, a, b),
            _ => null,
        };
    }

    /// <summary>True when a condition reads runtime state (class-init flags, cctor status) rather than program data.</summary>
    public static bool IsRuntimeCheck(CompareExpr c) => Involves(c.Left) || Involves(c.Right);

    private static bool Involves(Expr e) => e switch
    {
        MarkerExpr => true,
        NativeExpr n => n.Text.Contains("TypeInfo", StringComparison.Ordinal) || n.Text.Contains("static_fields", StringComparison.Ordinal)
                        || n.Text.Contains("->klass", StringComparison.Ordinal),
        // Bit tests of class flags wrap the read in and/conv.
        BinaryExpr b => Involves(b.Left) || Involves(b.Right),
        ConvExpr cv => Involves(cv.Operand),
        _ => false,
    };
}
