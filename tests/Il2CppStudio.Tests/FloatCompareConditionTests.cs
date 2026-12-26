using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic harness that emits an expression to CIL and interprets the emitted instructions
/// with real CIL comparison/arithmetic semantics, so tests assert on what the generated code
/// computes rather than on the shape of the expression tree.
/// </summary>
internal static class SyntheticIl
{
    public static (ModuleDefinition Module, CilMethodBody Body, EmitContext Ctx) NewContext()
    {
        var module = new ModuleDefinition("WidgetTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var dummyType = new TypeDefinition("Widget", "NativeLib", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public);
        var dummyMethod = new MethodDefinition("ComputeValue",
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void));
        var intrinsics = new NativeIntrinsics
        {
            Type = dummyType,
            Asm = dummyMethod,
            Stmt = dummyMethod,
            CallNative = dummyMethod,
            Reinterpret = dummyMethod,
            AsRef = dummyMethod,
        };
        var body = new CilMethodBody();
        return (module, body, new EmitContext(body.Instructions, module, intrinsics));
    }

    public static object Evaluate(Expr expr)
    {
        var (_, body, ctx) = NewContext();
        expr.Emit(ctx);
        return Interpret(body.Instructions);
    }

    public static object Interpret(IEnumerable<CilInstruction> instructions, Dictionary<CilLocalVariable, object>? locals = null)
    {
        locals ??= [];
        var stack = new Stack<object>();
        foreach (var ins in instructions)
        {
            switch (ins.OpCode.Code)
            {
                case CilCode.Nop: break;
                case CilCode.Ldc_R4: stack.Push((float)ins.Operand!); break;
                case CilCode.Ldc_R8: stack.Push((double)ins.Operand!); break;
                case CilCode.Ldc_I4: stack.Push((int)ins.Operand!); break;
                case CilCode.Ldc_I4_0: stack.Push(0); break;
                case CilCode.Ldc_I4_1: stack.Push(1); break;
                case CilCode.Ldc_I4_M1: stack.Push(-1); break;
                case CilCode.Ldc_I8: stack.Push((long)ins.Operand!); break;
                case CilCode.Ldloc: stack.Push(locals[(CilLocalVariable)ins.Operand!]); break;
                case CilCode.Stloc: locals[(CilLocalVariable)ins.Operand!] = stack.Pop(); break;
                case CilCode.Ceq: stack.Push(Compare(stack, CilCode.Ceq) ? 1 : 0); break;
                case CilCode.Clt: stack.Push(Compare(stack, CilCode.Clt) ? 1 : 0); break;
                case CilCode.Clt_Un: stack.Push(Compare(stack, CilCode.Clt_Un) ? 1 : 0); break;
                case CilCode.Cgt: stack.Push(Compare(stack, CilCode.Cgt) ? 1 : 0); break;
                case CilCode.Cgt_Un: stack.Push(Compare(stack, CilCode.Cgt_Un) ? 1 : 0); break;
                case CilCode.And: { var b = stack.Pop(); var a = stack.Pop(); stack.Push(And(a, b)); break; }
                case CilCode.Or: { var b = stack.Pop(); var a = stack.Pop(); stack.Push(Or(a, b)); break; }
                case CilCode.Xor: { var b = stack.Pop(); var a = stack.Pop(); stack.Push(Xor(a, b)); break; }
                case CilCode.Add: { var b = stack.Pop(); var a = stack.Pop(); stack.Push(Add(a, b)); break; }
                case CilCode.Sub: { var b = stack.Pop(); var a = stack.Pop(); stack.Push(Sub(a, b)); break; }
                case CilCode.Neg: stack.Push(Neg(stack.Pop())); break;
                case CilCode.Rem: { var b = stack.Pop(); var a = stack.Pop(); stack.Push(Rem(a, b)); break; }
                case CilCode.Conv_I4: stack.Push(ToInt(stack.Pop())); break;
                case CilCode.Conv_I8: stack.Push(ToLong(stack.Pop())); break;
                case CilCode.Conv_R4: stack.Push((float)ToDouble(stack.Pop())); break;
                case CilCode.Conv_R8: stack.Push(ToDouble(stack.Pop())); break;
                case CilCode.Call: stack.Push(Call(ins, stack)); break;
                default: throw new InvalidOperationException($"Synthetic interpreter does not handle {ins.OpCode.Code}");
            }
        }
        return stack.Pop();
    }

    private static object Call(CilInstruction ins, Stack<object> stack)
    {
        var member = (MemberReference)ins.Operand!;
        var argCount = ((MethodSignature)member.Signature!).ParameterTypes.Count;
        var args = new object[argCount];
        for (var i = argCount - 1; i >= 0; i--) args[i] = stack.Pop();
        return member.Name!.ToString() switch
        {
            "IsNaN" => double.IsNaN(ToDouble(args[0])) ? 1 : 0,
            "Round" when argCount == 1 => Math.Round(ToDouble(args[0])),
            "Round" => Math.Round(ToDouble(args[0]), (MidpointRounding)ToInt(args[1])),
            "Truncate" => Math.Truncate(ToDouble(args[0])),
            "Floor" => Math.Floor(ToDouble(args[0])),
            "Ceiling" => Math.Ceiling(ToDouble(args[0])),
            "Abs" => Math.Abs(ToDouble(args[0])),
            "Sqrt" => Math.Sqrt(ToDouble(args[0])),
            _ => throw new InvalidOperationException($"Synthetic interpreter does not handle call {member.Name}"),
        };
    }

    private static bool Compare(Stack<object> stack, CilCode code)
    {
        var b = stack.Pop();
        var a = stack.Pop();
        if (a is float or double || b is float or double)
        {
            var x = ToDouble(a);
            var y = ToDouble(b);
            var unordered = double.IsNaN(x) || double.IsNaN(y);
            return code switch
            {
                CilCode.Ceq => x == y,
                CilCode.Clt => x < y,
                CilCode.Clt_Un => unordered || x < y,
                CilCode.Cgt => x > y,
                _ => unordered || x > y,
            };
        }
        if (code is CilCode.Clt_Un or CilCode.Cgt_Un)
        {
            var x = unchecked((ulong)ToLong(a));
            var y = unchecked((ulong)ToLong(b));
            return code == CilCode.Clt_Un ? x < y : x > y;
        }
        var xi = ToLong(a);
        var yi = ToLong(b);
        return code switch
        {
            CilCode.Ceq => xi == yi,
            CilCode.Clt => xi < yi,
            _ => xi > yi,
        };
    }

    private static object And(object a, object b) =>
        a is long || b is long ? (object)(ToLong(a) & ToLong(b)) : ToInt(a) & ToInt(b);

    private static object Or(object a, object b) =>
        a is long || b is long ? (object)(ToLong(a) | ToLong(b)) : ToInt(a) | ToInt(b);

    private static object Xor(object a, object b) =>
        a is long || b is long ? (object)(ToLong(a) ^ ToLong(b)) : ToInt(a) ^ ToInt(b);

    private static object Add(object a, object b)
    {
        if (a is float or double || b is float or double) return ToDouble(a) + ToDouble(b);
        if (a is long || b is long) return unchecked(ToLong(a) + ToLong(b));
        return unchecked(ToInt(a) + ToInt(b));
    }

    private static object Sub(object a, object b)
    {
        if (a is float or double || b is float or double) return ToDouble(a) - ToDouble(b);
        if (a is long || b is long) return unchecked(ToLong(a) - ToLong(b));
        return unchecked(ToInt(a) - ToInt(b));
    }

    private static object Neg(object a) => a switch
    {
        float f => (object)-f,
        double d => -d,
        long l => unchecked(-l),
        _ => unchecked(-ToInt(a)),
    };

    private static object Rem(object a, object b)
    {
        if (a is float fa && b is float fb) return fa % fb;
        if (a is float or double || b is float or double) return ToDouble(a) % ToDouble(b);
        if (a is long || b is long) return ToLong(a) % ToLong(b);
        return ToInt(a) % ToInt(b);
    }

    private static int ToInt(object v) => v switch
    {
        int i => i,
        long l => unchecked((int)l),
        float f => (int)f,
        double d => (int)d,
        _ => Convert.ToInt32(v),
    };

    private static long ToLong(object v) => v switch
    {
        int i => i,
        long l => l,
        float f => (long)f,
        double d => (long)d,
        _ => Convert.ToInt64(v),
    };

    private static double ToDouble(object v) => v switch
    {
        float f => f,
        double d => d,
        int i => i,
        long l => l,
        _ => Convert.ToDouble(v),
    };
}

public sealed class FloatCompareConditionTests
{
    private static readonly (double A, double B)[] Pairs =
    [
        (1.0, 2.0), (2.0, 1.0), (1.0, 1.0), (0.0, -0.0), (-0.0, 0.0), (-1.5, 1.5),
        (double.NaN, 1.0), (1.0, double.NaN), (double.NaN, double.NaN),
        (double.PositiveInfinity, double.PositiveInfinity),
        (double.NegativeInfinity, 1.0), (1.0, double.PositiveInfinity),
    ];

    /// <summary>ZF/PF/CF/SF/OF after a float compare of a with b (SF and OF are cleared).</summary>
    private static (bool Zf, bool Pf, bool Cf, bool Sf, bool Of) FloatFlags(double a, double b)
    {
        if (double.IsNaN(a) || double.IsNaN(b)) return (true, true, true, false, false);
        if (a == b) return (true, false, false, false, false);
        return a < b ? (false, false, true, false, false) : (false, false, false, false, false);
    }

    private static bool Taken(ConditionCode cc, (bool Zf, bool Pf, bool Cf, bool Sf, bool Of) f) => cc switch
    {
        ConditionCode.e => f.Zf,
        ConditionCode.ne => !f.Zf,
        ConditionCode.b => f.Cf,
        ConditionCode.ae => !f.Cf,
        ConditionCode.be => f.Cf || f.Zf,
        ConditionCode.a => !f.Cf && !f.Zf,
        ConditionCode.p => f.Pf,
        ConditionCode.np => !f.Pf,
        ConditionCode.l => f.Sf != f.Of,
        ConditionCode.ge => f.Sf == f.Of,
        ConditionCode.le => f.Zf || f.Sf != f.Of,
        ConditionCode.g => !f.Zf && f.Sf == f.Of,
        ConditionCode.s => f.Sf,
        ConditionCode.ns => !f.Sf,
        ConditionCode.o => f.Of,
        ConditionCode.no => !f.Of,
        _ => throw new ArgumentOutOfRangeException(nameof(cc)),
    };

    public static IEnumerable<object[]> FloatCompareCases()
    {
        var codes = new[]
        {
            ConditionCode.e, ConditionCode.ne, ConditionCode.b, ConditionCode.ae,
            ConditionCode.be, ConditionCode.a, ConditionCode.p, ConditionCode.np,
            ConditionCode.l, ConditionCode.ge, ConditionCode.le, ConditionCode.g,
            ConditionCode.s, ConditionCode.ns, ConditionCode.o, ConditionCode.no,
        };
        foreach (var single in new[] { true, false })
            foreach (var cc in codes)
                foreach (var (a, b) in Pairs)
                    yield return [cc, a, b, single];
    }

    [Theory]
    [MemberData(nameof(FloatCompareCases))]
    public void FloatCompareConditionCodes_MatchX86Flags(ConditionCode cc, double a, double b, bool single)
    {
        var flags = new FlagState(FlagSource.FloatCompare, new FloatExpr(a, single), new FloatExpr(b, single));
        var cond = ConditionMapper.Map(flags, cc);
        Assert.NotNull(cond);
        var result = SyntheticIl.Evaluate(cond);
        Assert.Equal(Taken(cc, FloatFlags(a, b)) ? 1 : 0, Assert.IsType<int>(result));
    }

    public static IEnumerable<object[]> FloatMaskCases()
    {
        var masks = new byte[] { 0x44, 0x41, 0x05, 0x45, 0x40, 0x01, 0x04 };
        var codes = new[]
        {
            ConditionCode.e, ConditionCode.ne, ConditionCode.p, ConditionCode.np,
            ConditionCode.le, ConditionCode.g,
        };
        foreach (var mask in masks)
            foreach (var cc in codes)
                foreach (var (a, b) in Pairs)
                    yield return [mask, cc, a, b];
    }

    [Theory]
    [MemberData(nameof(FloatMaskCases))]
    public void FloatAhMaskConditions_MatchX86Flags(byte mask, ConditionCode cc, double a, double b)
    {
        // AH carries ZF in bit 6, PF in bit 2 and CF in bit 0; the mask test then sets
        // ZF from the masked result, PF from its parity, and clears CF/OF/SF.
        var (zf, pf, cf, _, _) = FloatFlags(a, b);
        var ah = (zf ? 0x40 : 0) | (pf ? 0x04 : 0) | (cf ? 0x01 : 0);
        var masked = ah & mask;
        var parity = System.Numerics.BitOperations.PopCount((uint)masked) % 2 == 0;
        var expected = Taken(cc, (masked == 0, parity, false, false, false));

        var flags = new FlagState(FlagSource.FloatAhMask, new FloatExpr(a, true), new FloatExpr(b, true), mask);
        var cond = ConditionMapper.Map(flags, cc);
        Assert.NotNull(cond);
        Assert.Equal(expected ? 1 : 0, Assert.IsType<int>(SyntheticIl.Evaluate(cond)));
    }

    [Theory]
    [InlineData(ConditionCode.l, int.MinValue, 1, true)]
    [InlineData(ConditionCode.ge, int.MinValue, 1, false)]
    [InlineData(ConditionCode.s, int.MinValue, 1, false)] // wrapped difference is positive
    [InlineData(ConditionCode.ns, int.MinValue, 1, true)]
    [InlineData(ConditionCode.s, 1, 2, true)]
    [InlineData(ConditionCode.ns, 2, 1, true)]
    [InlineData(ConditionCode.le, 2, 2, true)]
    [InlineData(ConditionCode.g, 2, 2, false)]
    public void IntegerCompareConditions_MatchX86Flags(ConditionCode cc, int a, int b, bool expected)
    {
        var flags = new FlagState(FlagSource.Compare, new ConstExpr(a, ValueKind.I4), new ConstExpr(b, ValueKind.I4));
        var cond = ConditionMapper.Map(flags, cc);
        Assert.NotNull(cond);
        Assert.Equal(expected ? 1 : 0, Assert.IsType<int>(SyntheticIl.Evaluate(cond)));
    }

    private static Expr IntConst(int v) => new ConstExpr(v, ValueKind.I4);
    private static Expr Add(Expr a, Expr b) => new BinaryExpr(CilOpCodes.Add, a, b, ValueKind.I4);
    private static Expr Sub(Expr a, Expr b) => new BinaryExpr(CilOpCodes.Sub, a, b, ValueKind.I4);

    public static IEnumerable<object[]> ResultOrderCases()
    {
        // Overflow cases where the result-vs-zero test disagrees with the signed condition.
        yield return [Add(IntConst(int.MaxValue), IntConst(1)), ConditionCode.g, true];
        yield return [Add(IntConst(int.MaxValue), IntConst(1)), ConditionCode.le, false];
        yield return [Add(IntConst(int.MaxValue), IntConst(1)), ConditionCode.ge, true];
        yield return [Add(IntConst(int.MaxValue), IntConst(1)), ConditionCode.l, false];
        yield return [Add(IntConst(int.MinValue), IntConst(-1)), ConditionCode.l, true];
        yield return [Add(IntConst(int.MinValue), IntConst(-1)), ConditionCode.ge, false];
        yield return [Sub(IntConst(int.MinValue), IntConst(1)), ConditionCode.l, true];
        yield return [Sub(IntConst(int.MinValue), IntConst(1)), ConditionCode.le, true];
        yield return [Sub(IntConst(int.MinValue), IntConst(1)), ConditionCode.g, false];
        yield return [Sub(IntConst(3), IntConst(5)), ConditionCode.le, true];
        yield return [Sub(IntConst(3), IntConst(5)), ConditionCode.g, false];
        // Non-constant 64-bit-widened add operands.
        yield return [Add(new UnaryExpr(CilOpCodes.Neg, IntConst(-int.MaxValue)), new UnaryExpr(CilOpCodes.Neg, IntConst(-1))), ConditionCode.g, true];
        yield return [Add(new UnaryExpr(CilOpCodes.Neg, IntConst(-int.MaxValue)), new UnaryExpr(CilOpCodes.Neg, IntConst(-1))), ConditionCode.le, false];
        // neg and logic operations.
        yield return [new UnaryExpr(CilOpCodes.Neg, IntConst(int.MinValue)), ConditionCode.g, true];
        yield return [new UnaryExpr(CilOpCodes.Neg, IntConst(int.MinValue)), ConditionCode.le, false];
        yield return [new UnaryExpr(CilOpCodes.Neg, IntConst(0)), ConditionCode.le, true];
        yield return [new BinaryExpr(CilOpCodes.Or, IntConst(int.MinValue), IntConst(0), ValueKind.I4), ConditionCode.l, true];
        yield return [new BinaryExpr(CilOpCodes.And, IntConst(-1), IntConst(int.MaxValue), ValueKind.I4), ConditionCode.g, true];
        yield return [new BinaryExpr(CilOpCodes.Xor, IntConst(5), IntConst(5), ValueKind.I4), ConditionCode.le, true];
        yield return [new BinaryExpr(CilOpCodes.Xor, IntConst(5), IntConst(5), ValueKind.I4), ConditionCode.g, false];
    }

    [Theory]
    [MemberData(nameof(ResultOrderCases))]
    public void ResultSignedOrderConditions_AccountForOverflow(Expr result, ConditionCode cc, bool expected)
    {
        var flags = new FlagState(FlagSource.Result, result, null);
        var cond = ConditionMapper.Map(flags, cc);
        Assert.NotNull(cond);
        Assert.Equal(expected ? 1 : 0, Assert.IsType<int>(SyntheticIl.Evaluate(cond)));
    }

    [Fact]
    public void OrderedLeGe_AreFalseForNaN()
    {
        // Shared-IR contract relied on by the other architectures' float <= / >= mappings.
        var nan = new FloatExpr(double.NaN, true);
        var one = new FloatExpr(1.0, true);
        Assert.Equal(0, Assert.IsType<int>(SyntheticIl.Evaluate(new CompareExpr(Condition.Le, nan, one))));
        Assert.Equal(0, Assert.IsType<int>(SyntheticIl.Evaluate(new CompareExpr(Condition.Ge, nan, one))));
        Assert.Equal(1, Assert.IsType<int>(SyntheticIl.Evaluate(new CompareExpr(Condition.LeOrUnordered, nan, one))));
        Assert.Equal(1, Assert.IsType<int>(SyntheticIl.Evaluate(new CompareExpr(Condition.GeOrUnordered, nan, one))));
    }

    private sealed class BranchHarness
    {
        public ModuleDefinition Module { get; }
        public CilMethodBody Body { get; } = new();
        public EmitContext Ctx { get; }
        public RegisterTracker Regs { get; }
        public BranchTranslator Branch { get; }

        public BranchHarness()
        {
            var (module, body, ctx) = SyntheticIl.NewContext();
            Module = module;
            Body = body;
            Ctx = ctx;
            Regs = new RegisterTracker(Body, Module.CorLibTypeFactory);
            var slots = new StructSlotTable(Regs);
            var ops = new OperandReader(Regs, slots, null!, null!, Module.CorLibTypeFactory);
            var writer = new OperandWriter(Regs, slots, null!);
            var idioms = new ScalarIdioms(Regs, ops, writer, Module.CorLibTypeFactory, null!, null!);
            var arith = new InstructionTranslators(Regs, ops, writer, Module.CorLibTypeFactory, idioms);
            Branch = new BranchTranslator(Regs, ops, arith);
        }

        public static Instruction Decode(params byte[] bytes) =>
            Decoder.Create(64, new ByteArrayCodeReader(bytes)).Decode();
    }

    [Fact]
    public void ParityBranch_AfterFloatCompare_BranchesOnUnordered()
    {
        var h = new BranchHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(double.NaN, true));
        h.Regs.Set(Register.XMM1, new FloatExpr(1.0, true));
        Assert.True(h.Branch.Observe(BranchHarness.Decode(0x0F, 0x2E, 0xC1))); // ucomiss xmm0, xmm1
        var target = new NativeBlock();
        h.Branch.EmitConditional(h.Ctx, BranchHarness.Decode(0x7A, 0x00), target, null, _ => false); // jp
        Assert.Contains(h.Body.Instructions, i => i.OpCode.Code == CilCode.Brtrue);
        Assert.DoesNotContain(h.Body.Instructions, i => i.OpCode.Code == CilCode.Ldstr);
        Assert.Contains(h.Body.Instructions, i => i.Operand is MemberReference mr && mr.Name!.ToString() == "IsNaN");
    }

    [Fact]
    public void ParityBranch_AfterIntegerCompare_KeepsVisibleResidue()
    {
        var h = new BranchHarness();
        h.Regs.Set(Register.EAX, new ConstExpr(3, ValueKind.I4));
        h.Regs.Set(Register.ECX, new ConstExpr(5, ValueKind.I4));
        Assert.True(h.Branch.Observe(BranchHarness.Decode(0x3B, 0xC1))); // cmp eax, ecx
        var target = new NativeBlock();
        h.Branch.EmitConditional(h.Ctx, BranchHarness.Decode(0x7A, 0x00), target, null, _ => false); // jp
        // The branch must not be silently dropped: residue condition plus a real branch.
        Assert.Contains(h.Body.Instructions, i => i.OpCode.Code == CilCode.Brtrue);
        Assert.Contains(h.Body.Instructions, i => i.OpCode.Code == CilCode.Ldstr);
    }

    // An unsigned ordered comparison of a reference against zero/one is
    // exactly a null test; it must emit a reference comparison, never a
    // reinterpretation of the pointer bits. Other constants and the
    // constant-first zero forms decline to the primitive path.
    [Theory]
    [InlineData(Condition.GtUn, 0, false)]
    [InlineData(Condition.LeUn, 0, true)]
    [InlineData(Condition.GeUn, 1, false)]
    [InlineData(Condition.LtUn, 1, true)]
    public void ReferenceUnsignedCompareAgainstThresholdIsNullTest(
        Condition cond, long threshold, bool isNullTest)
    {
        var (module, body, ctx) = SyntheticIl.NewContext();
        var local = new CilLocalVariable(module.CorLibTypeFactory.Object);
        body.LocalVariables.Add(local);
        new CompareExpr(cond, new LocalExpr(local),
            new ConstExpr(threshold, ValueKind.I8)).Emit(ctx);
        var codes = body.Instructions.Select(i => i.OpCode.Code).ToList();
        Assert.Equal(
            isNullTest
                ? [CilCode.Ldloc, CilCode.Ldnull, CilCode.Ceq]
                : [CilCode.Ldloc, CilCode.Ldnull, CilCode.Ceq,
                    CilCode.Ldc_I4_0, CilCode.Ceq],
            codes);
    }

    [Fact]
    public void ReferenceUnsignedCompareAgainstOtherConstantDeclines()
    {
        var module = new ModuleDefinition("WidgetTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module,
            StubAssemblyBuilder.CreateIntrinsics(module));
        var local = new CilLocalVariable(module.CorLibTypeFactory.Object);
        body.LocalVariables.Add(local);
        new CompareExpr(Condition.GtUn, new LocalExpr(local),
            new ConstExpr(0x1000, ValueKind.I8)).Emit(ctx);
        Assert.DoesNotContain(body.Instructions,
            i => i.OpCode.Code == CilCode.Ldnull);
    }

    [Fact]
    public void SetParity_AfterFloatCompare_CapturesUnordered()
    {
        var h = new BranchHarness();
        h.Regs.Set(Register.XMM0, new FloatExpr(double.NaN, true));
        h.Regs.Set(Register.XMM1, new FloatExpr(1.0, true));
        Assert.True(h.Branch.Observe(BranchHarness.Decode(0x0F, 0x2E, 0xC1))); // ucomiss xmm0, xmm1
        h.Branch.EmitSet(h.Ctx, BranchHarness.Decode(0x0F, 0x9A, 0xC0)); // setp al
        var captured = Assert.IsType<CompareExpr>(h.Regs.Get(Register.AL));
        Assert.Equal(Condition.Unordered, captured.Condition);
        Assert.Equal(1, Assert.IsType<int>(SyntheticIl.Evaluate(captured)));
    }
}
