using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm64;
using Il2CppStudio.Core.Lifting.Wasm;
using WasmDisassembler;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic lifting fixtures only: hand-encoded A64 words and hand-built Wasm instruction
/// streams. No real binaries. The point is the distinctions a lifter must not collapse:
/// signed vs unsigned division/shift/extension, store operands being reads rather than
/// defs, pair loads defining both registers, and branch targets resolving relative to
/// the branch instruction itself.
/// </summary>
public sealed class SyntheticArm64WasmLiftingTests
{
    // ---------------------------------------------------------------- ARM64 decode + operand classification

    // Register keys are the lifter's liveness keys: x/w n -> n, vector n -> 32 + n,
    // sp and the zero register are excluded.
    [Theory]
    [InlineData(0x8B020020u, Arm64Mnemonic.ADD, "0", "1,2")]        // add x0, x1, x2
    [InlineData(0x91000400u, Arm64Mnemonic.ADD, "0", "0")]          // add x0, x0, #1
    [InlineData(0x51001C83u, Arm64Mnemonic.SUB, "3", "4")]          // sub w3, w4, #7
    [InlineData(0x1AC20C20u, Arm64Mnemonic.SDIV, "0", "1,2")]       // sdiv w0, w1, w2
    [InlineData(0x1AC20820u, Arm64Mnemonic.UDIV, "0", "1,2")]       // udiv w0, w1, w2
    [InlineData(0x9343FC20u, Arm64Mnemonic.ASR, "0", "1")]          // asr x0, x1, #3
    [InlineData(0xD343FC20u, Arm64Mnemonic.LSR, "0", "1")]          // lsr x0, x1, #3
    [InlineData(0x93407C20u, Arm64Mnemonic.SXTW, "0", "1")]         // sxtw x0, w1
    [InlineData(0x53001C20u, Arm64Mnemonic.UXTB, "0", "1")]         // uxtb w0, w1
    [InlineData(0x1A820020u, Arm64Mnemonic.CSEL, "0", "1,2")]       // csel w0, w1, w2, eq
    [InlineData(0xF9400820u, Arm64Mnemonic.LDR, "0", "1")]          // ldr x0, [x1, #16]
    [InlineData(0xF85F8020u, Arm64Mnemonic.LDUR, "0", "1")]         // ldur x0, [x1, #-8]
    [InlineData(0xF9000820u, Arm64Mnemonic.STR, "", "0,1")]         // str x0, [x1, #16]: stored reg is a read
    [InlineData(0x39000C41u, Arm64Mnemonic.STRB, "", "1,2")]        // strb w1, [x2, #3]
    [InlineData(0xA8C17BFDu, Arm64Mnemonic.LDP, "29,30", "")]       // ldp x29, x30, [sp], #16: both defined
    [InlineData(0xA9BF7BFDu, Arm64Mnemonic.STP, "", "29,30")]       // stp x29, x30, [sp, #-16]!: both read
    [InlineData(0x34000040u, Arm64Mnemonic.CBZ, "", "0")]           // cbz w0, +8
    [InlineData(0x7100141Fu, Arm64Mnemonic.CMP, "", "0")]           // cmp w0, #5: zero register is not a def
    [InlineData(0x1E222820u, Arm64Mnemonic.FADD, "32", "33,34")]    // fadd s0, s1, s2
    [InlineData(0xBD400400u, Arm64Mnemonic.LDR, "32", "0")]         // ldr s0, [x0, #4]
    public void Arm64OperandClassificationIsExact(uint word, Arm64Mnemonic mnemonic, string defs, string reads)
    {
        var ins = Arm64Instruction.Decode(word);
        Assert.Equal(mnemonic, ins.Mnemonic);

        var defList = new List<int>();
        var readList = new List<int>();
        Arm64Lifter.ClassifyOperands(ins, defList, readList);

        Assert.Equal(defs, string.Join(",", defList));
        Assert.Equal(reads, string.Join(",", readList));
    }

    [Theory]
    [InlineData(0x17FFFFFFu, 0, 0xFFCu)]   // b -4
    [InlineData(0x94000004u, 0, 0x1010u)]  // bl +16
    [InlineData(0x54000040u, 1, 0x1008u)]  // b.eq +8 (condition is operand 0, label operand 1)
    [InlineData(0x34000040u, 1, 0x1008u)]  // cbz w0, +8
    [InlineData(0x36180040u, 2, 0x1008u)]  // tbz w0, #3, +8
    public void Arm64BranchTargetsResolveRelativeToTheBranch(uint word, int operandIndex, uint expected)
    {
        var ins = Arm64Instruction.Decode(word);
        Assert.Equal(expected, Arm64Lifter.BranchTarget(0x1000, ins, operandIndex));
    }

    [Fact]
    public void Arm64BranchTargetRejectsNonLabelOperands()
    {
        var cbz = Arm64Instruction.Decode(0x34000040u); // cbz w0, +8
        Assert.Equal(0UL, Arm64Lifter.BranchTarget(0x1000, cbz, 0));  // register operand
        Assert.Equal(0UL, Arm64Lifter.BranchTarget(0x1000, cbz, 9));  // out of range
    }

    [Fact]
    public void Arm64UnsignedAndFloatConditionsKeepTheirExactTruthSets()
    {
        var left = new ConstExpr(3, ValueKind.I4);
        var right = new ConstExpr(5, ValueKind.I4);

        var hi = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, left, right, Arm64ConditionalKind.HI));
        Assert.Equal(Condition.GtUn, hi.Condition);
        Assert.Same(left, hi.Left);
        Assert.Same(right, hi.Right);

        var lo = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, left, right, Arm64ConditionalKind.LO));
        Assert.Equal(Condition.LtUn, lo.Condition);

        // After fcmp, hs/pl are true for greater, equal AND unordered; lo/mi only for less.
        var fLeft = new FloatExpr(1.5, true);
        var fRight = new FloatExpr(2.5, true);
        var hs = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.FloatCompare, fLeft, fRight, Arm64ConditionalKind.HS));
        Assert.Equal(Condition.GeOrUnordered, hs.Condition);
        var mi = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.FloatCompare, fLeft, fRight, Arm64ConditionalKind.MI));
        Assert.Equal(Condition.Lt, mi.Condition);
        var vc = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.FloatCompare, fLeft, fRight, Arm64ConditionalKind.VC));
        Assert.Equal(Condition.Ordered, vc.Condition);
    }

    [Fact]
    public void Arm64TestConditionAndsTheMaskBeforeComparingToZero()
    {
        var value = new ConstExpr(0xF0, ValueKind.I4);
        var mask = new ConstExpr(0x0F, ValueKind.I4);

        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Test, value, mask, Arm64ConditionalKind.NE));

        Assert.Equal(Condition.Ne, expr.Condition);
        var and = Assert.IsType<BinaryExpr>(expr.Left);
        Assert.Equal(CilCode.And, and.Op.Code);
        Assert.Same(value, and.Left);
        Assert.Same(mask, and.Right);
        Assert.Equal(0, Assert.IsType<ConstExpr>(expr.Right).Value);
    }

    [Fact]
    public void Arm64AlwaysConditionIsTrueEvenWithUnknownFlags()
    {
        var expr = Assert.IsType<ConstExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Unknown, null, null, Arm64ConditionalKind.AL));
        Assert.Equal(1, expr.Value);
    }

    // ---------------------------------------------------------------- Wasm lifting

    private static CilMethodBody LiftWasm(
        byte[] wasmParams, byte wasmResult, byte[] declaredLocals, params WasmInstruction[] insns)
    {
        var mod = new ModuleDefinition("SyntheticWasm", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;
        TypeSignature ClrType(byte wasm) => wasm switch
        {
            0x7F => f.Int32,
            0x7E => f.Int64,
            0x7D => f.Single,
            0x7C => f.Double,
            _ => throw new ArgumentOutOfRangeException(nameof(wasm)),
        };
        var td = new TypeDefinition("Test", "Host",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed,
            f.Object.Type);
        var method = new MethodDefinition("Fn", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(ClrType(wasmResult), wasmParams.Select(ClrType).ToArray()));
        for (var i = 0; i < wasmParams.Length; i++)
            method.ParameterDefinitions.Add(new ParameterDefinition((ushort)(i + 1), $"p{i}", 0));
        td.Methods.Add(method);
        mod.TopLevelTypes.Add(td);
        return WasmMethodEmit.LiftStandaloneForTests(
            mod, method, new WasmFuncType(wasmParams, [wasmResult]), [.. declaredLocals], [.. insns]);
    }

    private static WasmInstruction Ins(WasmMnemonic mnemonic, params object[] operands) =>
        new() { Mnemonic = mnemonic, Operands = operands };

    private static CilCode[] Opcodes(CilMethodBody body) =>
        body.Instructions.Select(ins => ins.OpCode.Code).ToArray();

    [Theory]
    [InlineData(WasmMnemonic.I32Div_S, CilCode.Div, CilCode.Div_Un)]
    [InlineData(WasmMnemonic.I32Div_U, CilCode.Div_Un, CilCode.Div)]
    [InlineData(WasmMnemonic.I32Rem_S, CilCode.Rem, CilCode.Rem_Un)]
    [InlineData(WasmMnemonic.I32Rem_U, CilCode.Rem_Un, CilCode.Rem)]
    [InlineData(WasmMnemonic.I32Shr_S, CilCode.Shr, CilCode.Shr_Un)]
    [InlineData(WasmMnemonic.I32Shr_U, CilCode.Shr_Un, CilCode.Shr)]
    public void WasmSignedAndUnsignedOpsDoNotCollapse(WasmMnemonic mnemonic, CilCode expected, CilCode forbidden)
    {
        var body = LiftWasm([0x7F, 0x7F], 0x7F, [],
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(WasmMnemonic.LocalGet, 1UL),
            Ins(mnemonic),
            Ins(WasmMnemonic.End));

        Assert.Contains(expected, Opcodes(body));
        Assert.DoesNotContain(forbidden, Opcodes(body));
        Assert.Equal(CilCode.Ret, Opcodes(body)[^1]);
    }

    [Fact]
    public void WasmRawBytesDecodeAndLiftToExactCil()
    {
        // local.get 0; local.get 1; i32.div_u; end
        var insns = Disassembler.Disassemble([0x20, 0x00, 0x20, 0x01, 0x6E, 0x0B], 0);
        Assert.Equal(
            [WasmMnemonic.LocalGet, WasmMnemonic.LocalGet, WasmMnemonic.I32Div_U, WasmMnemonic.End],
            insns.Select(ins => ins.Mnemonic).ToArray());

        var body = LiftWasm([0x7F, 0x7F], 0x7F, [], [.. insns]);

        Assert.Equal([CilCode.Ldarg_0, CilCode.Ldarg_1, CilCode.Div_Un, CilCode.Ret], Opcodes(body));
    }

    [Fact]
    public void WasmIfElseWithResultKeepsBothArms()
    {
        var body = LiftWasm([0x7F], 0x7F, [],
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(WasmMnemonic.If, 0x7FL - 0x80L), // (result i32)
            Ins(WasmMnemonic.I32Const, 11L),
            Ins(WasmMnemonic.Else),
            Ins(WasmMnemonic.I32Const, 22L),
            Ins(WasmMnemonic.End),
            Ins(WasmMnemonic.End));

        var constants = body.Instructions
            .Where(ins => ins.OpCode.Code is CilCode.Ldc_I4_S or CilCode.Ldc_I4)
            .Select(ins => Convert.ToInt32(ins.Operand))
            .ToArray();
        Assert.Equal([11, 22], constants);
        Assert.Contains(Opcodes(body), code => code is CilCode.Brfalse or CilCode.Brfalse_S or CilCode.Brtrue or CilCode.Brtrue_S);
        Assert.Single(Opcodes(body), code => code == CilCode.Ret);
    }

    [Fact]
    public void WasmLoopWithBrIfCountsDownThroughALocal()
    {
        var body = LiftWasm([0x7F], 0x7F, [0x7F],
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(WasmMnemonic.LocalSet, 1UL),
            Ins(WasmMnemonic.Loop, 0x40L - 0x80L), // void loop
            Ins(WasmMnemonic.LocalGet, 1UL),
            Ins(WasmMnemonic.I32Const, 1L),
            Ins(WasmMnemonic.I32Sub),
            Ins(WasmMnemonic.LocalTee, 1UL),
            Ins(WasmMnemonic.BrIf, 0UL),            // repeat while the count is non-zero
            Ins(WasmMnemonic.End),
            Ins(WasmMnemonic.LocalGet, 1UL),
            Ins(WasmMnemonic.End));

        Assert.Contains(CilCode.Sub, Opcodes(body));
        Assert.Contains(Opcodes(body), code => code is CilCode.Brtrue or CilCode.Brtrue_S);
        Assert.Contains(body.Instructions, ins => ins.IsStloc());
        Assert.Equal(CilCode.Ret, Opcodes(body)[^1]);
    }

    [Fact]
    public void WasmSelectBranchesOnTheConditionOperand()
    {
        // select takes (value1, value2, condition): condition is the third operand.
        var body = LiftWasm([0x7F, 0x7F, 0x7F], 0x7F, [],
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(WasmMnemonic.LocalGet, 1UL),
            Ins(WasmMnemonic.LocalGet, 2UL),
            Ins(WasmMnemonic.Select),
            Ins(WasmMnemonic.End));

        Assert.Contains(Opcodes(body), code => code is CilCode.Brfalse or CilCode.Brfalse_S);
        Assert.Equal(2, body.Instructions.Count(ins => ins.IsStloc()));
        Assert.Single(body.LocalVariables);
        Assert.DoesNotContain(CilCode.Call, Opcodes(body));
        Assert.Equal(CilCode.Ret, Opcodes(body)[^1]);
    }

    [Fact]
    public void WasmBlockBrIfCarriesTheBlockResult()
    {
        var body = LiftWasm([0x7F], 0x7F, [],
            Ins(WasmMnemonic.Block, 0x7FL - 0x80L), // (result i32)
            Ins(WasmMnemonic.I32Const, 7L),
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(WasmMnemonic.BrIf, 0UL),             // exits the block carrying 7
            Ins(WasmMnemonic.Drop),
            Ins(WasmMnemonic.I32Const, 9L),
            Ins(WasmMnemonic.End),
            Ins(WasmMnemonic.End));

        var constants = body.Instructions
            .Where(ins => ins.OpCode.Code is CilCode.Ldc_I4_S or CilCode.Ldc_I4
                or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8)
            .Select(ins => ins.OpCode.Code == CilCode.Ldc_I4_7 ? 7 : Convert.ToInt32(ins.Operand))
            .ToArray();
        Assert.Contains(7, constants);
        Assert.Contains(9, constants);
        Assert.Contains(Opcodes(body), code => code is CilCode.Brfalse or CilCode.Brfalse_S);
        Assert.Equal(CilCode.Ret, Opcodes(body)[^1]);
    }

    [Theory]
    [InlineData(WasmMnemonic.I64Extend_I32_S, CilCode.Conv_I8, CilCode.Conv_U8)]
    [InlineData(WasmMnemonic.I64Extend_I32_U, CilCode.Conv_U8, CilCode.Conv_I8)]
    public void WasmI64ExtensionKeepsSignedness(WasmMnemonic mnemonic, CilCode expected, CilCode forbidden)
    {
        var body = LiftWasm([0x7F], 0x7E, [],
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(mnemonic),
            Ins(WasmMnemonic.End));

        Assert.Contains(expected, Opcodes(body));
        Assert.DoesNotContain(forbidden, Opcodes(body));
        Assert.Equal(CilCode.Ret, Opcodes(body)[^1]);
    }

    [Theory]
    [InlineData(WasmMnemonic.F64Min, "Min")]
    [InlineData(WasmMnemonic.F64Max, "Max")]
    public void WasmFloatMinMaxLiftToTheMatchingMathCall(WasmMnemonic mnemonic, string expectedName)
    {
        var body = LiftWasm([0x7C, 0x7C], 0x7C, [],
            Ins(WasmMnemonic.LocalGet, 0UL),
            Ins(WasmMnemonic.LocalGet, 1UL),
            Ins(mnemonic),
            Ins(WasmMnemonic.End));

        var call = Assert.Single(body.Instructions, ins => ins.OpCode.Code == CilCode.Call);
        Assert.Equal(expectedName, Assert.IsAssignableFrom<IMemberDescriptor>(call.Operand).Name);
        Assert.Equal(CilCode.Ret, Opcodes(body)[^1]);
    }

    [Fact]
    public void WasmReinterpretFoldsConstantBitsExactly()
    {

        var toInt = LiftWasm([], 0x7F, [],
            Ins(WasmMnemonic.F32Const, 1.5f),
            Ins(WasmMnemonic.I32Reinterpret_F32),
            Ins(WasmMnemonic.End));
        var intConst = Assert.Single(toInt.Instructions,
            ins => ins.OpCode.Code is CilCode.Ldc_I4 or CilCode.Ldc_I4_S);
        Assert.Equal(0x3FC00000, Convert.ToInt32(intConst.Operand));
        Assert.DoesNotContain(CilCode.Call, Opcodes(toInt));

        var toDouble = LiftWasm([], 0x7C, [],
            Ins(WasmMnemonic.I64Const, BitConverter.DoubleToInt64Bits(-2.5)),
            Ins(WasmMnemonic.F64Reinterpret_I64),
            Ins(WasmMnemonic.End));
        var doubleConst = Assert.Single(toDouble.Instructions, ins => ins.OpCode.Code == CilCode.Ldc_R8);
        Assert.Equal(-2.5, Convert.ToDouble(doubleConst.Operand));
        Assert.DoesNotContain(CilCode.Call, Opcodes(toDouble));
    }

    [Fact]
    public void WasmUnreachableTrapsInsteadOfReturningADefault()
    {
        var body = LiftWasm([], 0x7F, [],
            Ins(WasmMnemonic.Unreachable),
            Ins(WasmMnemonic.End));

        Assert.Equal([CilCode.Ldnull, CilCode.Throw, CilCode.Ldc_I4_0, CilCode.Ret], Opcodes(body));
    }
}
