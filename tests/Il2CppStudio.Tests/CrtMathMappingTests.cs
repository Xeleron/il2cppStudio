using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic checks that CRT math names map to their C semantics on every architecture
/// table (all of them share CrtMath.BuildFromDoubleArgs): fmod is the truncating
/// remainder, round is ties away from zero, and modf declines when its out-pointer
/// cannot be resolved instead of dropping the integral part.
/// </summary>
public sealed class CrtMathMappingTests
{
    private static double EvaluateDouble(Expr expr) => Assert.IsType<double>(SyntheticIl.Evaluate(expr));

    private static Expr Build(string name, params double[] args)
    {
        var (module, _, _) = SyntheticIl.NewContext();
        var expr = CrtMath.BuildFromDoubleArgs(name,
            args.Select(a => (Expr)new FloatExpr(a, false)).ToArray(), module.CorLibTypeFactory);
        Assert.NotNull(expr);
        return expr;
    }

    [Theory]
    [InlineData("fmod", 5.0, 3.0, 2.0)] // Math.IEEERemainder(5, 3) would be -1
    [InlineData("fmod", -5.0, 3.0, -2.0)]
    [InlineData("fmod", 5.0, -3.0, 2.0)]
    [InlineData("fmod", 5.5, 2.0, 1.5)]
    [InlineData("fmodf", 5.0, 3.0, 2.0)]
    [InlineData("fmodf", -5.0, 3.0, -2.0)]
    public void Fmod_IsTruncatingRemainder(string name, double a, double b, double expected) =>
        Assert.Equal(expected, EvaluateDouble(Build(name, a, b)));

    [Theory]
    [InlineData("round", 2.5, 3.0)] // banker's Math.Round(2.5) would be 2
    [InlineData("round", -2.5, -3.0)]
    [InlineData("round", 3.5, 4.0)]
    [InlineData("round", -3.5, -4.0)]
    [InlineData("round", 2.4, 2.0)]
    [InlineData("round", -2.6, -3.0)]
    [InlineData("roundf", 2.5, 3.0)]
    [InlineData("roundf", -2.5, -3.0)]
    public void Round_IsTiesAwayFromZero(string name, double a, double expected) =>
        Assert.Equal(expected, EvaluateDouble(Build(name, a)));

    [Fact]
    public void PlainMathRound_StaysBankersForNearestEvenInstructions()
    {
        // SSE roundsd mode 0, ARM FRINTN/FCVTNS and Wasm nearest are ties-to-even; the
        // plain MathCallExpr Round they emit must not become ties-away.
        var (module, _, _) = SyntheticIl.NewContext();
        var f = module.CorLibTypeFactory;
        var nearestEven = new MathCallExpr("Round", f.Double, new FloatExpr(2.5, false));
        Assert.False(nearestEven.RoundAwayFromZero);
        Assert.Equal(2.0, EvaluateDouble(nearestEven));
        var away = new MathCallExpr("Round", f.Double, new FloatExpr(2.5, false)) { RoundAwayFromZero = true };
        Assert.Equal(3.0, EvaluateDouble(away));
    }

    [Theory]
    [InlineData("modf")]
    [InlineData("modff")]
    [InlineData("__dtol3")]
    [InlineData("_ftol2")]
    [InlineData("not_a_math_function")]
    public void BuildFromDoubleArgs_DeclinesNonPlainMathNames(string name)
    {
        var (module, _, _) = SyntheticIl.NewContext();
        var args = new Expr[] { new FloatExpr(1.5, false), new FloatExpr(2.5, false) };
        Assert.Null(CrtMath.BuildFromDoubleArgs(name, args, module.CorLibTypeFactory));
    }

    private sealed class X86MathHarness : IDisposable
    {
        private readonly NativeAbi _previousAbi = ArgumentLocations.Abi;
        public ModuleDefinition Module { get; }
        public CilMethodBody Body { get; }
        public EmitContext Ctx { get; }
        public RegisterTracker Regs { get; }
        public StructSlotTable Slots { get; }
        public MemoryResolver Mem { get; }

        public X86MathHarness()
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            (Module, Body, Ctx) = SyntheticIl.NewContext();
            Regs = new RegisterTracker(Body, Module.CorLibTypeFactory);
            Slots = new StructSlotTable(Regs);
            Mem = new MemoryResolver(null!, null!, null!, null!, null!, Module, [], pointerSize: 8);
        }

        public void Dispose() => ArgumentLocations.Abi = _previousAbi;
    }

    [Theory]
    [InlineData("fmod", 5.0, 3.0, 2.0)]
    [InlineData("round", 2.5, 0.0, 3.0)]
    [InlineData("round", -2.5, 0.0, -3.0)]
    public void X86CrtBuild_MapsFmodAndRound(string name, double a, double b, double expected)
    {
        using var h = new X86MathHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(a, false));
        h.Regs.Set(Register.XMM1, new FloatExpr(b, false));
        var expr = CrtMath.Build(name, h.Regs, h.Module.CorLibTypeFactory);
        Assert.NotNull(expr);
        Assert.Equal(expected, EvaluateDouble(expr));
    }

    [Theory]
    [InlineData("fmodf", 5.0f, 3.0f, 2.0f)]
    [InlineData("roundf", 2.5f, 0.0f, 3.0f)]
    [InlineData("roundf", -2.5f, 0.0f, -3.0f)]
    public void X86CrtBuild_MapsSinglePrecisionVariants(string name, float a, float b, float expected)
    {
        using var h = new X86MathHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(a, true));
        h.Regs.Set(Register.XMM1, new FloatExpr(b, true));
        var expr = CrtMath.Build(name, h.Regs, h.Module.CorLibTypeFactory);
        Assert.NotNull(expr);
        Assert.Equal(expected, Assert.IsType<float>(SyntheticIl.Evaluate(expr)));
    }

    [Fact]
    public void Sqrtf_StaysSinglePrecision()
    {
        using var h = new X86MathHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(2.0f, true));
        var expr = CrtMath.Build("sqrtf", h.Regs, h.Module.CorLibTypeFactory);
        Assert.NotNull(expr);
        // Single precision: the result is a float, not a double.
        Assert.Equal(MathF.Sqrt(2.0f), Assert.IsType<float>(SyntheticIl.Evaluate(expr)));
    }

    [Theory]
    [InlineData("_allshr", CilCode.Shr)]
    [InlineData("_aullshr", CilCode.Shr_Un)]
    public void Win32Shift64_ArithmeticVsLogical(string name, CilCode expectedShift)
    {
        using var h = new X86MathHarness();
        // EDX:EAX = -16 (0xFFFF_FFFF_FFFF_FFF0), shift right by 4.
        h.Regs.Set(Register.EAX, new ConstExpr(unchecked((int)0xFFFF_FFF0), ValueKind.I4));
        h.Regs.Set(Register.EDX, new ConstExpr(-1, ValueKind.I4));
        h.Regs.Set(Register.ECX, new ConstExpr(4, ValueKind.I4));
        Assert.True(CrtMath.TryEmitWin32Shift64(name, h.Ctx, h.Regs, h.Module.CorLibTypeFactory));
        // The 64-bit shift itself: arithmetic (sign-extending) for _allshr,
        // logical for _aullshr. (The later RDX split always uses Shr_Un.)
        Assert.Contains(h.Body.Instructions, i => i.OpCode.Code == expectedShift);
    }

    [Fact]
    public void ModF_UnresolvableOutPointer_DeclinesWithoutEmitting()
    {
        using var h = new X86MathHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(2.75, false));
        h.Regs.Set(Register.RDX, new NativeExpr("widget_ptr"));
        var ok = CrtMath.TryEmitModF("modf", h.Ctx, h.Regs, h.Mem, h.Slots, h.Module.CorLibTypeFactory);
        Assert.False(ok);
        Assert.Empty(h.Body.Instructions);
    }

    [Fact]
    public void ModF_StackOutPointer_StoresIntegralAndReturnsFraction()
    {
        using var h = new X86MathHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(2.75, false));
        h.Regs.Set(Register.RDX, new StackAddrPlaceholder(16));
        var ok = CrtMath.TryEmitModF("modf", h.Ctx, h.Regs, h.Mem, h.Slots, h.Module.CorLibTypeFactory);
        Assert.True(ok);

        var integral = Assert.IsType<LocalExpr>(h.Regs.GetSlot(16));
        var fraction = Assert.IsType<LocalExpr>(h.Regs.Get(Register.XMM0));
        var locals = new Dictionary<CilLocalVariable, object>();
        var instructions = h.Body.Instructions
            .Concat([new CilInstruction(CilOpCodes.Ldloc, fraction.Local)])
            .ToList();
        Assert.Equal(0.75, Assert.IsType<double>(SyntheticIl.Interpret(instructions, locals)));
        Assert.Equal(2.0, Assert.IsType<double>(locals[integral.Local]));
    }
}
