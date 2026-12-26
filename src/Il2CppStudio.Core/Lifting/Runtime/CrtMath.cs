using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// C runtime math functions that IL2CPP-generated code calls directly (Mathf inlines to sqrtf/sin/…; MSVC emits a
/// call to the CRT for slow paths). Mapped to System.Math with arguments taken from XMM0/XMM1. Names come from
/// exports or the PDB (Enhanced mode).
/// </summary>
public static class CrtMath
{
    private static readonly Dictionary<string, (string Math, int Args, bool Single)> Functions = new(StringComparer.Ordinal)
    {
        ["sqrt"] = ("Sqrt", 1, false), ["sqrtf"] = ("Sqrt", 1, true),
        ["sin"] = ("Sin", 1, false), ["sinf"] = ("Sin", 1, true), ["cos"] = ("Cos", 1, false), ["cosf"] = ("Cos", 1, true),
        ["tan"] = ("Tan", 1, false), ["tanf"] = ("Tan", 1, true), ["asin"] = ("Asin", 1, false), ["asinf"] = ("Asin", 1, true),
        ["acos"] = ("Acos", 1, false), ["acosf"] = ("Acos", 1, true), ["atan"] = ("Atan", 1, false), ["atanf"] = ("Atan", 1, true),
        ["atan2"] = ("Atan2", 2, false), ["atan2f"] = ("Atan2", 2, true), ["pow"] = ("Pow", 2, false), ["powf"] = ("Pow", 2, true),
        ["exp"] = ("Exp", 1, false), ["expf"] = ("Exp", 1, true), ["log"] = ("Log", 1, false), ["logf"] = ("Log", 1, true),
        ["log10"] = ("Log10", 1, false), ["log10f"] = ("Log10", 1, true), ["floor"] = ("Floor", 1, false), ["floorf"] = ("Floor", 1, true),
        ["ceil"] = ("Ceiling", 1, false), ["ceilf"] = ("Ceiling", 1, true), ["fabs"] = ("Abs", 1, false), ["fabsf"] = ("Abs", 1, true),
        ["round"] = ("Round", 1, false), ["roundf"] = ("Round", 1, true),
        // Not a CRT name: the ties-to-even rounding body discovery proves by
        // its odd-bit test. BuildFromDoubleArgs leaves RoundAwayFromZero off
        // for it, so it emits plain Math.Round (banker's), unlike roundf.
        ["roundf_even"] = ("Round", 1, true),
        ["trunc"] = ("Truncate", 1, false), ["truncf"] = ("Truncate", 1, true),
        ["sinh"] = ("Sinh", 1, false), ["sinhf"] = ("Sinh", 1, true),
        ["cosh"] = ("Cosh", 1, false), ["coshf"] = ("Cosh", 1, true),
        ["tanh"] = ("Tanh", 1, false), ["tanhf"] = ("Tanh", 1, true),
        // fmod/fmodf and round/roundf are listed for recognition; BuildFromDoubleArgs gives
        // them their C semantics (truncating remainder, ties away from zero), which are not
        // Math.IEEERemainder and not banker's Math.Round.
        ["fmod"] = ("Rem", 2, false),
    };

    public static bool IsKnown(string name) => Functions.ContainsKey(name)
        || name is "modf" or "modff" or "fmodf" or "__dtol3" or "_ftol2" or "_ftol2_64" or "_aullshr" or "_allshr" or "_allshl";

    public static int ArgCount(string name) => Functions.TryGetValue(name, out var fn) ? fn.Args
        : name is "modf" or "modff" or "fmodf" or "_aullshr" or "_allshr" or "_allshl" ? 2
        : name is "__dtol3" or "_ftol2" or "_ftol2_64" ? 1 : 0;

    /// <summary>Emits Win32 CRT 64-bit shift helpers (<c>_aullshr</c>/<c>_allshr</c>/<c>_allshl</c>) operating on EDX:EAX by CL.</summary>
    public static bool TryEmitWin32Shift64(string name, EmitContext ctx, RegisterTracker regs, CorLibTypeFactory f)
    {
        if (name is not ("_aullshr" or "_allshr" or "_allshl")) return false;
        var lo = regs.Get(Register.EAX);
        var hi = regs.Get(Register.EDX);
        var cnt = regs.Get(Register.ECX);

        var lo64 = new BinaryExpr(CilOpCodes.And, new ConvExpr(lo, f.Int64), new ConstExpr(0xFFFFFFFFL, ValueKind.I8), ValueKind.I8);
        Expr combined = hi is ConstExpr { Value: 0 }
            ? lo64
            : new BinaryExpr(CilOpCodes.Or,
                new BinaryExpr(CilOpCodes.Shl, new ConvExpr(hi, f.Int64), new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                lo64, ValueKind.I8);
        var shiftOp = name == "_allshl" ? CilOpCodes.Shl : name == "_allshr" ? CilOpCodes.Shr : CilOpCodes.Shr_Un;
        Expr shiftAmt = cnt is ConstExpr { Value: >= 0 and < 64 }
            ? cnt
            : new BinaryExpr(CilOpCodes.And, cnt, new ConstExpr(63, ValueKind.I4), ValueKind.I4);
        var shifted = new BinaryExpr(shiftOp, combined, shiftAmt, ValueKind.I8);

        var resultLocal = regs.NewLocal(name == "_aullshr" ? f.UInt64 : f.Int64);
        Expr.EmitAs(ctx, shifted, resultLocal.VariableType);
        ctx.IL.Add(CilOpCodes.Stloc, resultLocal);
        regs.ClobberVolatiles(CallEmitter.Volatile);

        var resExpr = new LocalExpr(resultLocal);
        regs.Set(Register.RAX, new ConvExpr(resExpr, f.Int32));
        regs.Set(Register.RDX, new ConvExpr(
            new BinaryExpr(CilOpCodes.Shr_Un, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
            f.Int32));
        return true;
    }

    /// <summary>
    /// Emits <c>modf(x, double* intpart)</c> → stores <c>Math.Truncate(x)</c> into intpart and
    /// leaves the fractional part in XMM0/ST0. Declines (returns false, emitting nothing that
    /// changes program state) when the out-pointer cannot be resolved to a store target, so
    /// the caller keeps the call as visible residue instead of silently dropping the
    /// integral part.
    /// </summary>
    public static bool TryEmitModF(string name, EmitContext ctx, RegisterTracker regs, MemoryResolver mem, StructSlotTable slots, CorLibTypeFactory f)
    {
        if (name is not ("modf" or "modff")) return false;
        var single = name == "modff";
        var targetType = single ? f.Single : f.Double;
        var isWin32 = ArgumentLocations.Abi == NativeAbi.Win32;
        var x = isWin32 ? (regs.GetSlot(regs.SlotKey(0)) ?? regs.Get(Register.ST0)) : regs.Get(Register.XMM0);
        var outPtr = isWin32
            ? ArgumentLocations.ReadHelperArg(regs, single ? 1 : 2)
            : ArgumentLocations.ReadHelperArg(regs, ArgumentLocations.Abi == NativeAbi.SysV ? 0 : 1);
        if (outPtr is not (StackAddrPlaceholder or AddressExpr or { Type: ByReferenceTypeSignature }))
            return false;

        // Materialize x before storing the integral part: the out-pointer may alias the
        // memory x was read from, and the fractional part must use the original value.
        var xVal = regs.NewLocal(targetType);
        Expr.EmitAs(ctx, x, targetType);
        ctx.IL.Add(CilOpCodes.Stloc, xVal);
        var xLocal = new LocalExpr(xVal);

        Expr truncExpr = new MathCallExpr("Truncate", f.Double,
            single ? new ConvExpr(xLocal, f.Double) : xLocal);
        if (single) truncExpr = new ConvExpr(truncExpr, f.Single);
        var truncLocal = regs.NewLocal(targetType);
        Expr.EmitAs(ctx, truncExpr, targetType);
        ctx.IL.Add(CilOpCodes.Stloc, truncLocal);

        var truncVal = new LocalExpr(truncLocal);
        if (outPtr is StackAddrPlaceholder sp)
        {
            slots.Forget(sp.Key);
            for (var inner = sp.Key + 1; inner < sp.Key + (single ? 4 : 8); inner++) { regs.ClearSlot(inner); slots.Forget(inner); }
            regs.SetSlot(sp.Key, truncVal);
        }
        else if (!mem.Store(ctx, outPtr, null, 1, 0, single ? 4 : 8, truncVal))
        {
            return false;
        }

        var fracLocal = regs.NewLocal(targetType);
        var diff = new BinaryExpr(CilOpCodes.Sub, xLocal, truncVal, single ? ValueKind.R4 : ValueKind.R8);
        diff.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Stloc, fracLocal);

        regs.ClobberVolatiles(CallEmitter.Volatile);
        regs.Set(isWin32 ? Register.ST0 : Register.XMM0, new LocalExpr(fracLocal));
        return true;
    }

    /// <summary>Builds the System.Math call or CRT conversion for a CRT helper, or null when unknown.</summary>
    public static Expr? Build(string name, RegisterTracker regs, CorLibTypeFactory f, Win32MathAbi win32Abi = Win32MathAbi.StackToSt0)
    {
        if (name == "__dtol3")
            return new ConvExpr(regs.Get(Register.XMM0), f.Int64);
        if (name == "_ftol2")
            return new ConvExpr(regs.Get(Register.ST0), f.Int32);
        if (name == "_ftol2_64")
            return new ConvExpr(regs.Get(Register.ST0), f.Int64);
        var isWin32 = ArgumentLocations.Abi == NativeAbi.Win32;
        if (name == "fmodf")
        {
            var (a0, a1) = isWin32
                ? win32Abi switch
                {
                    Win32MathAbi.XmmToXmm => (regs.Get(Register.XMM0), regs.Get(Register.XMM1)),
                    Win32MathAbi.X87ToSt0 => (regs.Get(Register.ST1), regs.Get(Register.ST0)),
                    _ => (regs.GetSlot(regs.SlotKey(0)) ?? regs.Get(Register.ST0), regs.GetSlot(regs.SlotKey(4)) ?? regs.Get(Register.XMM1)),
                }
                : (regs.Get(Register.XMM0), regs.Get(Register.XMM1));
            return new BinaryExpr(CilOpCodes.Rem, a0, a1, ValueKind.R4);
        }
        if (!Functions.TryGetValue(name, out var fn)) return null;
        // System.Math works on double; float CRT variants are wrapped in conversions.
        var args = new Expr[fn.Args];
        var width = fn.Single ? 4L : 8L;
        for (var i = 0; i < fn.Args; i++)
        {
            var x = isWin32
                ? win32Abi switch
                {
                    Win32MathAbi.XmmToXmm => regs.Get(i == 0 ? Register.XMM0 : Register.XMM1),
                    Win32MathAbi.X87ToSt0 => regs.Get(fn.Args == 2 && i == 0 ? Register.ST1 : Register.ST0),
                    _ => regs.GetSlot(regs.SlotKey(width * i)) ?? regs.Get(i == 0 ? Register.ST0 : Register.XMM1),
                }
                : regs.Get(i == 0 ? Register.XMM0 : Register.XMM1);
            args[i] = fn.Single ? new ConvExpr(x, f.Double) : x;
        }
        var call = BuildFromDoubleArgs(name, args, f);
        return call is null ? null : fn.Single ? new ConvExpr(call, f.Single) : call;
    }

    /// <summary>
    /// Builds the double-precision expression for a CRT math function from already
    /// double-converted arguments, or null when the name is not a plain math function
    /// (modf and the conversion/shift helpers need their own handling and must be declined
    /// here rather than mapped to a same-named Math method). Shared by every architecture's
    /// CRT table so the semantics cannot drift between them: C fmod is the truncating
    /// remainder (C# %), not Math.IEEERemainder, and C round is ties away from zero, not
    /// banker's rounding.
    /// </summary>
    public static Expr? BuildFromDoubleArgs(string name, IReadOnlyList<Expr> args, CorLibTypeFactory f)
    {
        if (name is "fmod" or "fmodf")
            return args.Count == 2 ? new BinaryExpr(CilOpCodes.Rem, args[0], args[1], ValueKind.R8) : null;
        if (!Functions.TryGetValue(name, out var fn) || args.Count != fn.Args) return null;
        return new MathCallExpr(fn.Math, f.Double, args.ToArray())
        {
            RoundAwayFromZero = name is "round" or "roundf",
        };
    }
}
