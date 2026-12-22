using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Flag state produced by cmp / test / comiss / flag-setting arithmetic.</summary>
public enum FlagSource { None, Compare, Test, FloatCompare, FloatAhMask, Result }

public readonly record struct FlagState(FlagSource Source, Expr? Left, Expr? Right, byte AhMask = 0, int ResultSignBit = 0);

/// <summary>
/// Maps x86 condition codes to <see cref="CompareExpr"/> conditions given the current flag state.
/// Returns null for parity conditions (NaN checks after ucomiss), which are treated as not taken.
/// </summary>
public static class ConditionMapper
{
    public static CompareExpr? Map(FlagState flags, ConditionCode cc)
    {
        var zero32 = new ConstExpr(0, ValueKind.I4);
        switch (flags.Source)
        {
            case FlagSource.Compare when flags.Left is { } a && flags.Right is { } b:
                return Cmp(cc, a, b, floating: false);
            case FlagSource.FloatCompare when flags.Left is { } a && flags.Right is { } b:
                return Cmp(cc, a, b, floating: true);
            case FlagSource.FloatAhMask when flags.Left is { } a && flags.Right is { } b:
                return FloatMask(flags.AhMask, cc, a, b);
            case FlagSource.Test when flags.Left is { } a && flags.Right is { } b:
            {
                // `test a,b` with distinct operands ANDs them: ZF = (a & b) == 0, CF = OF = 0.
                // The unsigned-above condition (`ja`) is therefore set iff CF == 0 and ZF == 0,
                // i.e. (a & b) != 0; `jbe` is its complement. Map those two directly instead of
                // dropping the condition (which lost the whole flag capture to opaque residue).
                if (!ReferenceEquals(a, b) && !SameRegisterValue(a, b)
                    && cc is ConditionCode.a or ConditionCode.be)
                {
                    var masked = new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.And, a, b, a.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                    return new CompareExpr(cc == ConditionCode.a ? Condition.Ne : Condition.Eq, masked, zero32);
                }
                var value = ReferenceEquals(a, b) || SameRegisterValue(a, b) ? a : new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.And, a, b, a.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
                return ZeroTest(cc, value, zero32);
            }
            case FlagSource.Result when flags.Left is { } r:
                // Word arithmetic sets SF from bit 15, even when the tracked result lives in an int.
                if (flags.ResultSignBit != 0 && cc is ConditionCode.s or ConditionCode.ns)
                {
                    var sign = new BinaryExpr(CilOpCodes.And, r, new ConstExpr(flags.ResultSignBit, ValueKind.I4), ValueKind.I4);
                    return new CompareExpr(cc == ConditionCode.s ? Condition.Ne : Condition.Eq, sign, zero32);
                }
                if (cc == ConditionCode.b)
                    return CarryFromResult(r, zero32);
                return ZeroTest(cc, r, zero32);
            default:
                return null;
        }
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

    private static CompareExpr? ZeroTest(ConditionCode cc, Expr value, Expr zero) => cc switch
    {
        ConditionCode.e => new CompareExpr(Condition.Eq, value, zero),
        ConditionCode.ne => new CompareExpr(Condition.Ne, value, zero),
        ConditionCode.s => new CompareExpr(Condition.Lt, value, zero),
        ConditionCode.ns => new CompareExpr(Condition.Ge, value, zero),
        ConditionCode.le => new CompareExpr(Condition.Le, value, zero),
        ConditionCode.g => new CompareExpr(Condition.Gt, value, zero),
        _ => null,
    };

    /// <summary>Signed codes (l/ge/le/g) and unsigned codes (b/ae/be/a). comiss reports through the unsigned codes.</summary>
    private static CompareExpr? Cmp(ConditionCode cc, Expr a, Expr b, bool floating) => cc switch
    {
        ConditionCode.e => new CompareExpr(Condition.Eq, a, b),
        ConditionCode.ne => new CompareExpr(Condition.Ne, a, b),
        ConditionCode.l => new CompareExpr(Condition.Lt, a, b),
        ConditionCode.ge => new CompareExpr(Condition.Ge, a, b),
        ConditionCode.le => new CompareExpr(Condition.Le, a, b),
        ConditionCode.g => new CompareExpr(Condition.Gt, a, b),
        ConditionCode.b => new CompareExpr(floating ? Condition.Lt : Condition.LtUn, a, b),
        ConditionCode.ae => new CompareExpr(floating ? Condition.Ge : Condition.GeUn, a, b),
        ConditionCode.be => new CompareExpr(floating ? Condition.Le : Condition.LeUn, a, b),
        ConditionCode.a => new CompareExpr(floating ? Condition.Gt : Condition.GtUn, a, b),
        _ => null,
    };

    private static CompareExpr? FloatMask(byte mask, ConditionCode cc, Expr a, Expr b) => (mask, cc) switch
    {
        // AH after lahf / fnstsw ax: ZF/C3 = 0x40 (eq), PF/C2 = 0x04 (unordered), CF/C0 = 0x01 (lt).
        (0x44, ConditionCode.np) => new CompareExpr(Condition.Eq, a, b),
        (0x44, ConditionCode.p) => new CompareExpr(Condition.Ne, a, b),
        (0x41, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.Gt, a, b),
        (0x41, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.Le, a, b),
        (0x05, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.Ge, a, b),
        (0x05, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.Lt, a, b),
        (0x45, ConditionCode.e) => new CompareExpr(Condition.Gt, a, b),
        (0x45, ConditionCode.ne) => new CompareExpr(Condition.Le, a, b),
        (0x40, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.Eq, a, b),
        (0x40, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.Ne, a, b),
        (0x01, ConditionCode.ne or ConditionCode.np) => new CompareExpr(Condition.Lt, a, b),
        (0x01, ConditionCode.e or ConditionCode.p) => new CompareExpr(Condition.Ge, a, b),
        _ => null,
    };

    /// <summary>True when a condition reads IL2CPP runtime state (class-init flags, cctor status) rather than program data.</summary>
    public static bool IsRuntimeCheck(CompareExpr c) => Involves(c.Left) || Involves(c.Right);

    private static bool Involves(Expr e) => e switch
    {
        MarkerExpr => true,
        NativeExpr n => n.Text.Contains("TypeInfo", StringComparison.Ordinal) || n.Text.Contains("static_fields", StringComparison.Ordinal)
                        || n.Text.Contains("->klass", StringComparison.Ordinal),
        // Bit tests of class flags (2018: `test byte [klass+127h], 2` = has_cctor) wrap the read in and/conv.
        BinaryExpr b => Involves(b.Left) || Involves(b.Right),
        ConvExpr cv => Involves(cv.Operand),
        _ => false,
    };
}
