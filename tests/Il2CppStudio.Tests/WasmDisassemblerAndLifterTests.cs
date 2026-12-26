using System.Buffers.Binary;
using System.Text;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting.Wasm;
using Il2CppStudio.Core.Workspace;
using WasmDisassembler;

namespace Il2CppStudio.Tests;

public sealed class WasmDisassemblerAndLifterTests
{
    private static string RequireWebGlTarget(string versionFolder)
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine(root, "testdata", "template", versionFolder, "webgl", "disabled", "webasm");
        if (path is null || !Directory.Exists(path))
            Assert.Skip($"WebGL test fixture 'testdata/template/{versionFolder}/webgl/disabled/webasm' not found.");
        return path!;
    }

    private static MethodDefinition MakeStaticMethod(ModuleDefinition mod, TypeSignature ret, params TypeSignature[] paramTypes)
    {
        var td = new TypeDefinition("Test", "WasmHost", TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed,
            mod.CorLibTypeFactory.Object.Type);
        var m = new MethodDefinition("Fn", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(ret, paramTypes));
        for (var i = 0; i < paramTypes.Length; i++)
            m.ParameterDefinitions.Add(new ParameterDefinition((ushort)(i + 1), $"p{i}", 0));
        td.Methods.Add(m);
        mod.TopLevelTypes.Add(td);
        return m;
    }

    [Fact]
    public void Disassemble_DecodesSignExtensionAndReferenceTypes()
    {
        byte[] bytes =
        [
            0xC0,             // i32.extend8_s
            0xC1,             // i32.extend16_s
            0xC2,             // i64.extend8_s
            0xC3,             // i64.extend16_s
            0xC4,             // i64.extend32_s
            0xD0, 0x70,       // ref.null funcref (-0x10 signed SLEB)
            0xD1,             // ref.is_null
            0xD2, 0x05,       // ref.func 5
        ];

        var insns = Disassembler.Disassemble(bytes, 0x100);
        Assert.Equal(8, insns.Count);
        Assert.Equal(WasmMnemonic.I32Extend8_S, insns[0].Mnemonic);
        Assert.Equal(WasmMnemonic.I32Extend16_S, insns[1].Mnemonic);
        Assert.Equal(WasmMnemonic.I64Extend8_S, insns[2].Mnemonic);
        Assert.Equal(WasmMnemonic.I64Extend16_S, insns[3].Mnemonic);
        Assert.Equal(WasmMnemonic.I64Extend32_S, insns[4].Mnemonic);
        Assert.Equal(WasmMnemonic.RefNull, insns[5].Mnemonic);
        Assert.Equal(-16L, Convert.ToInt64(insns[5].Operands[0]));
        Assert.Equal(WasmMnemonic.RefIsNull, insns[6].Mnemonic);
        Assert.Equal(WasmMnemonic.RefFunc, insns[7].Mnemonic);
        Assert.Equal(5UL, Convert.ToUInt64(insns[7].Operands[0]));
    }

    [Fact]
    public void Disassemble_DecodesLegacyEhAndSelectT()
    {
        byte[] bytes =
        [
            0x06, 0x40,             // try void
            0x08, 0x00,             // throw 0
            0x07, 0x00,             // catch 0
            0x09, 0x00,             // rethrow 0
            0x19,                   // catch_all
            0x0B,                   // end
            0x06, 0x40,             // try void
            0x18, 0x00,             // delegate 0
            0x1C, 0x01, 0x7F,       // select [i32]
        ];

        var insns = Disassembler.Disassemble(bytes, 0);
        Assert.Equal(9, insns.Count);
        Assert.Equal(WasmMnemonic.Try, insns[0].Mnemonic);
        Assert.Equal(WasmMnemonic.Throw, insns[1].Mnemonic);
        Assert.Equal(WasmMnemonic.Catch, insns[2].Mnemonic);
        Assert.Equal(WasmMnemonic.Rethrow, insns[3].Mnemonic);
        Assert.Equal(WasmMnemonic.CatchAll, insns[4].Mnemonic);
        Assert.Equal(WasmMnemonic.End, insns[5].Mnemonic);
        Assert.Equal(WasmMnemonic.Try, insns[6].Mnemonic);
        Assert.Equal(WasmMnemonic.Delegate, insns[7].Mnemonic);
        Assert.Equal(WasmMnemonic.SelectT, insns[8].Mnemonic);
        Assert.Equal(new byte[] { 0x7F }, Assert.IsType<byte[]>(insns[8].Operands[0]));
    }

    [Fact]
    public void Disassemble_Decodes0xFCSaturatingAndBulkMemoryTableOps()
    {
        byte[] bytes =
        [
            0xFC, 0x00,             // i32.trunc_sat_f32_s
            0xFC, 0x07,             // i64.trunc_sat_f64_u
            0xFC, 0x08, 0x03, 0x00, // memory.init 3, 0
            0xFC, 0x09, 0x03,       // data.drop 3
            0xFC, 0x0A, 0x00, 0x00, // memory.copy 0, 0
            0xFC, 0x0B, 0x00,       // memory.fill 0
            0xFC, 0x0C, 0x01, 0x00, // table.init 1, 0
            0xFC, 0x0D, 0x01,       // elem.drop 1
            0xFC, 0x0E, 0x00, 0x00, // table.copy 0, 0
            0xFC, 0x0F, 0x00,       // table.grow 0
            0xFC, 0x10, 0x00,       // table.size 0
            0xFC, 0x11, 0x00,       // table.fill 0
        ];

        var insns = Disassembler.Disassemble(bytes, 0);
        Assert.Equal(12, insns.Count);
        Assert.Equal(WasmMnemonic.I32TruncSat_F32_S, insns[0].Mnemonic);
        Assert.Equal(WasmMnemonic.I64TruncSat_F64_U, insns[1].Mnemonic);
        Assert.Equal(WasmMnemonic.MemoryInit, insns[2].Mnemonic);
        Assert.Equal(3UL, Convert.ToUInt64(insns[2].Operands[0]));
        Assert.Equal(WasmMnemonic.DataDrop, insns[3].Mnemonic);
        Assert.Equal(WasmMnemonic.MemoryCopy, insns[4].Mnemonic);
        Assert.Equal(WasmMnemonic.MemoryFill, insns[5].Mnemonic);
        Assert.Equal(WasmMnemonic.TableInit, insns[6].Mnemonic);
        Assert.Equal(WasmMnemonic.ElemDrop, insns[7].Mnemonic);
        Assert.Equal(WasmMnemonic.TableCopy, insns[8].Mnemonic);
        Assert.Equal(WasmMnemonic.TableGrow, insns[9].Mnemonic);
        Assert.Equal(WasmMnemonic.TableSize, insns[10].Mnemonic);
        Assert.Equal(WasmMnemonic.TableFill, insns[11].Mnemonic);
    }

    [Fact]
    public void Disassemble_Decodes0xFDSimdAndRelaxedSimdOpcodes()
    {
        var bytes = new List<byte>();
        // v128.const (0xFD 0x0C + 16 bytes)
        bytes.AddRange([0xFD, 0x0C]);
        for (byte i = 0; i < 16; i++) bytes.Add(i);
        // v128.load align=2, off=16; v128.store align=2, off=32
        bytes.AddRange([0xFD, 0x00, 0x02, 0x10]);
        bytes.AddRange([0xFD, 0x0B, 0x02, 0x20]);
        // v128.load64_zero off=8; v128.load32_zero off=4; v128.load8_lane off=1 lane=3; v128.store32_lane off=0 lane=2
        bytes.AddRange([0xFD, 0x5D, 0x03, 0x08]);
        bytes.AddRange([0xFD, 0x5C, 0x02, 0x04]);
        bytes.AddRange([0xFD, 0x54, 0x00, 0x01, 0x03]);
        bytes.AddRange([0xFD, 0x5A, 0x02, 0x00, 0x02]);
        // f32x4.splat; f32x4.extract_lane 1; f32x4.replace_lane 2; f32x4.add; f32x4.mul; f32x4.neg; f32x4.sqrt
        bytes.AddRange([0xFD, 0x13]);
        bytes.AddRange([0xFD, 0x1F, 0x01]);
        bytes.AddRange([0xFD, 0x20, 0x02]);
        bytes.AddRange([0xFD, 0xE4, 0x01]); // note: 0xFD 0xE4 0x01 is ULEB(0xE4)=228 -> f32x4.add (2 bytes total)! Wait: 0xE4 has MSB=1! Let's encode ULEB128 properly!

        bytes.Clear();
        static void EmitFd(List<byte> buf, uint sub)
        {
            buf.Add(0xFD);
            do
            {
                var b = (byte)(sub & 0x7F);
                sub >>= 7;
                if (sub != 0) b |= 0x80;
                buf.Add(b);
            } while (sub != 0);
        }

        EmitFd(bytes, 0x0C); // v128.const
        for (byte i = 0; i < 16; i++) bytes.Add(i);
        EmitFd(bytes, 0x00); bytes.AddRange([0x02, 0x10]);          // v128.load
        EmitFd(bytes, 0x0B); bytes.AddRange([0x02, 0x20]);          // v128.store
        EmitFd(bytes, 0x5D); bytes.AddRange([0x03, 0x08]);          // v128.load64_zero
        EmitFd(bytes, 0x5C); bytes.AddRange([0x02, 0x04]);          // v128.load32_zero
        EmitFd(bytes, 0x56); bytes.AddRange([0x02, 0x04, 0x01]);    // v128.load32_lane lane=1
        EmitFd(bytes, 0x13);                                        // f32x4.splat
        EmitFd(bytes, 0x1F); bytes.Add(0x02);                       // f32x4.extract_lane 2
        EmitFd(bytes, 0x20); bytes.Add(0x03);                       // f32x4.replace_lane 3
        EmitFd(bytes, 0xE4);                                        // f32x4.add
        EmitFd(bytes, 0xE6);                                        // f32x4.mul
        EmitFd(bytes, 0xE1);                                        // f32x4.neg
        EmitFd(bytes, 0xE3);                                        // f32x4.sqrt
        EmitFd(bytes, 0x0D);                                        // i8x16.shuffle
        for (byte i = 0; i < 16; i++) bytes.Add(i);
        EmitFd(bytes, 0x89);                                        // i16x8.extend_low_i8x16_u
        EmitFd(bytes, 0xA9);                                        // i32x4.extend_low_i16x8_u
        EmitFd(bytes, 0xFA);                                        // f32x4.convert_i32x4_s
        EmitFd(bytes, 0x105);                                       // relaxed f32x4.madd

        var insns = Disassembler.Disassemble([.. bytes], 0);
        Assert.Equal(18, insns.Count);
        Assert.Equal(WasmMnemonic.V128Const, insns[0].Mnemonic);
        Assert.Equal(16, Assert.IsType<byte[]>(insns[0].Operands[0]).Length);
        Assert.Equal(WasmMnemonic.V128Load, insns[1].Mnemonic);
        Assert.Equal(WasmMnemonic.V128Store, insns[2].Mnemonic);
        Assert.Equal(WasmMnemonic.V128Load64Zero, insns[3].Mnemonic);
        Assert.Equal(WasmMnemonic.V128Load32Zero, insns[4].Mnemonic);
        Assert.Equal(WasmMnemonic.V128Load32Lane, insns[5].Mnemonic);
        Assert.Equal(1UL, Convert.ToUInt64(insns[5].Operands[2]));
        Assert.Equal(WasmMnemonic.F32x4Splat, insns[6].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4ExtractLane, insns[7].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4ReplaceLane, insns[8].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4Add, insns[9].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4Mul, insns[10].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4Neg, insns[11].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4Sqrt, insns[12].Mnemonic);
        Assert.Equal(WasmMnemonic.I8x16Shuffle, insns[13].Mnemonic);
        Assert.Equal(WasmMnemonic.I16x8ExtendLowI8x16U, insns[14].Mnemonic);
        Assert.Equal(WasmMnemonic.I32x4ExtendLowI16x8U, insns[15].Mnemonic);
        Assert.Equal(WasmMnemonic.F32x4ConvertI32x4S, insns[16].Mnemonic);
        Assert.Equal(WasmMnemonic.SimdRelaxed, insns[17].Mnemonic);
        Assert.Equal(0x105UL, Convert.ToUInt64(insns[17].Operands[0]));
    }

    [Fact]
    public void WasmBinaryImage_ParsesTagAndDataCountSectionsCleanly()
    {
        var tmpPath = Path.Combine(Path.GetTempPath(), $"il2cpp-wasm-tag-{Guid.NewGuid():N}.wasm");
        try
        {
            static void AddSection(List<byte> dst, byte id, params byte[] payload)
            {
                dst.Add(id);
                var len = (uint)payload.Length;
                do
                {
                    var b = (byte)(len & 0x7F);
                    len >>= 7;
                    if (len != 0) b |= 0x80;
                    dst.Add(b);
                } while (len != 0);
                dst.AddRange(payload);
            }

            var wasm = new List<byte> { 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 };
            // Type section (1): 2 types -> #0 (i32)->(), #1 ()->(i32)
            AddSection(wasm, 1, 0x02, 0x60, 0x01, 0x7F, 0x00, 0x60, 0x00, 0x01, 0x7F);
            // Import section (2): 1 tag import ("env", "cpp_exc", kind=4, attr=0, typeIdx=0)
            AddSection(wasm, 2, 0x01, 0x03, (byte)'e', (byte)'n', (byte)'v', 0x07, (byte)'c', (byte)'p', (byte)'p', (byte)'_', (byte)'e', (byte)'x', (byte)'c', 0x04, 0x00, 0x00);
            // Function section (3): 1 fn -> type #1
            AddSection(wasm, 3, 0x01, 0x01);
            // Tag section (13): 1 defined tag -> attr=0, typeIdx=0 (comes after Memory/Global/Export/Start/Elem/DataCount or inline)
            AddSection(wasm, 13, 0x01, 0x00, 0x00);
            // Export section (7): "f" -> func 0
            AddSection(wasm, 7, 0x01, 0x01, (byte)'f', 0x00, 0x00);
            // DataCount section (12): count = 1
            AddSection(wasm, 12, 0x01);
            // Code section (10): 1 body -> i32.const 42; end
            AddSection(wasm, 10, 0x01, 0x04, 0x00, 0x41, 0x2A, 0x0B);
            // Data section (11): 1 passive segment (flag=1, size=2, bytes 0xAA 0xBB)
            AddSection(wasm, 11, 0x01, 0x01, 0x02, 0xAA, 0xBB);

            File.WriteAllBytes(tmpPath, [.. wasm]);

            var img = WasmBinaryImage.Load(tmpPath, NullDiagnosticSink.Instance);
            Assert.Equal(1, img.DefinedFunctions);
            Assert.Equal(1, img.DataCount);
            Assert.Equal(2, img.TagCount);
            Assert.True(img.TryGetTagType(0, out var impTag));
            Assert.Equal(1, impTag.ParameterCount);
            Assert.Equal((byte)0x7F, impTag.Parameter(0));
            Assert.True(img.TryGetTagType(1, out var defTag));
            Assert.Equal(1, defTag.ParameterCount);
        }
        finally
        {
            if (File.Exists(tmpPath)) File.Delete(tmpPath);
        }
    }

    [Fact]
    public void WasmMethodEmit_LiftsScalarExtended_0xFC_EH_And_SimdOps()
    {
        var mod = new ModuleDefinition("WasmLiftTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;

        // 1. i32.rotl runtime + i32.extend8_s + clz/ctz/popcnt + i32.trunc_sat_f32_s
        var mInt = MakeStaticMethod(mod, f.Int32, f.Int32, f.Single);
        var bodyInt = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            mInt,
            new WasmFuncType([0x7F, 0x7D], [0x7F]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Extend8_S, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [5L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Rotl, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Clz, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32TruncSat_F32_S, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32PopCnt, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(bodyInt.Instructions, ins => ins.OpCode.Code == CilCode.Conv_I1);
        Assert.Contains(bodyInt.Instructions, ins => ins.OpCode.Code == CilCode.Or);
        Assert.Equal(CilCode.Ret, bodyInt.Instructions[^1].OpCode.Code);

        // 2. i64.rotl / rotr constant fold + runtime i64.extend32_s & i64.ctz
        var mLong = MakeStaticMethod(mod, f.Int64, f.Int32);
        var bodyLong = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            mLong,
            new WasmFuncType([0x7F], [0x7E]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Const, Operands = [0x0000_0001_0000_0002L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Const, Operands = [32L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Rotl, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Extend_I32_S, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Extend32_S, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Ctz, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I64Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(bodyLong.Instructions, ins => ins.OpCode.Code == CilCode.Ldc_I8 && (long)ins.Operand! == 0x0000_0002_0000_0001L);
        Assert.Equal(CilCode.Ret, bodyLong.Instructions[^1].OpCode.Code);

        // 3. f32.copysign constant-fold & runtime f64.copysign
        var mFlt = MakeStaticMethod(mod, f.Double, f.Double, f.Double);
        var bodyFlt = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            mFlt,
            new WasmFuncType([0x7C, 0x7C], [0x7C]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F64Copysign, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32Const, Operands = [3.5f] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32Const, Operands = [-2.0f] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32Copysign, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F64Promote_F32, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F64Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(bodyFlt.Instructions, ins => ins.OpCode.Code == CilCode.Ldc_R4 && Math.Abs((float)ins.Operand! - (-3.5f)) < 1e-6f);
        Assert.Contains(bodyFlt.Instructions, ins => ins.OpCode.Code == CilCode.Call && ins.Operand is IMemberDescriptor mr && mr.Name == "Abs");

        // 4. Legacy Wasm EH: try / catch_all / end + try / delegate
        var mEh = MakeStaticMethod(mod, f.Int32);
        var bodyEh = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            mEh,
            new WasmFuncType([], [0x7F]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.Try, Operands = [0x7FL - 0x80L] }, // i32 block type (-1)
                new WasmInstruction { Mnemonic = WasmMnemonic.Try, Operands = [0x40L - 0x80L] }, // void (-64)
                new WasmInstruction { Mnemonic = WasmMnemonic.Delegate, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [77L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.CatchAll, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [1L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(bodyEh.Instructions, ins => ins.OpCode.Code == CilCode.Ldc_I4_S && Convert.ToInt32(ins.Operand) == 77
            || ins.OpCode.Code == CilCode.Ldc_I4 && Convert.ToInt32(ins.Operand) == 77);
        Assert.Equal(CilCode.Ret, bodyEh.Instructions[^1].OpCode.Code);

        // 5. v128 SIMD: v128.const + f32x4.splat + f32x4.mul + i8x16->f32x4 widening + v128.and abs mask
        var mSimd = MakeStaticMethod(mod, f.Single, f.Single, f.Int32);
        var vecBytes = new byte[16];
        BitConverter.GetBytes(2.0f).CopyTo(vecBytes, 0);
        BitConverter.GetBytes(3.0f).CopyTo(vecBytes, 4);
        BitConverter.GetBytes(4.0f).CopyTo(vecBytes, 8);
        BitConverter.GetBytes(5.0f).CopyTo(vecBytes, 12);
        var absMask = new byte[16];
        for (var k = 0; k < 4; k++) BitConverter.GetBytes(0x7FFF_FFFFu).CopyTo(absMask, k * 4);
        var zeroConst = new byte[16];

        var bodySimd = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            mSimd,
            new WasmFuncType([0x7D, 0x7F], [0x7D]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32x4Splat, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.V128Const, Operands = [absMask] },
                new WasmInstruction { Mnemonic = WasmMnemonic.V128And, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.V128Const, Operands = [vecBytes] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32x4Mul, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32x4ExtractLane, Operands = [2UL] }, // Abs(p0) * 4.0f

                new WasmInstruction { Mnemonic = WasmMnemonic.V128Const, Operands = [zeroConst] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I8x16ReplaceLane, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I16x8ExtendLowI8x16U, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32x4ExtendLowI16x8U, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32x4ConvertI32x4S, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.F32x4ExtractLane, Operands = [1UL] }, // (float)(p1 & 0xFF)
                new WasmInstruction { Mnemonic = WasmMnemonic.F32Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(bodySimd.Instructions, ins => ins.OpCode.Code == CilCode.Call && ins.Operand is IMemberDescriptor mr && mr.Name == "Abs");
        Assert.Contains(bodySimd.Instructions, ins => ins.OpCode.Code == CilCode.Ldc_R4 && Math.Abs((float)ins.Operand! - 4.0f) < 1e-6);
        Assert.Contains(bodySimd.Instructions, ins => ins.OpCode.Code == CilCode.Conv_R4);
        Assert.Equal(CilCode.Ret, bodySimd.Instructions[^1].OpCode.Code);
    }

    [Theory]
    [InlineData("6000511f1")]
    [InlineData("6000612f1")]
    public void Unity6000_5_And_6000_6_WebGl_DecompilesSimdMethodsCleanly(string versionFolder)
    {
        var dir = RequireWebGlTarget(versionFolder);
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var wasm = Assert.IsType<WasmBinaryImage>(ws.Binary);
        Assert.True(wasm.DataCount > 0);
        Assert.True(wasm.TagCount > 0);

        var spin = ws.Model.Types.FirstOrDefault(t => t.FullName == "TMPro.Examples.ObjectSpin");
        Assert.NotNull(spin);
        var spinCs = ws.Decompiler.DecompileType(spin!);
        Assert.Contains("TranslationDistance = new Vector3(5f, 0f, 0f);", spinCs, StringComparison.Ordinal);
        Assert.Contains("m_transform.Rotate(", spinCs, StringComparison.Ordinal);
        Assert.Contains("Quaternion.Euler(", spinCs, StringComparison.Ordinal);
        Assert.DoesNotContain("/* LIFT FAILED", spinCs, StringComparison.Ordinal);

        var inputMgr = ws.Model.Types.FirstOrDefault(t => t.FullName == "InputManager");
        Assert.NotNull(inputMgr);
        var inputCs = ws.Decompiler.DecompileType(inputMgr!);
        Assert.Contains("UpdateSimulatedKeys();", inputCs, StringComparison.Ordinal);

        var principal = ws.Model.Types.FirstOrDefault(t => t.FullName == "PrincipalScript");
        Assert.NotNull(principal);
        var principalCs = ws.Decompiler.DecompileType(principal!);
        Assert.Contains("agent.Warp(", principalCs, StringComparison.Ordinal);
    }

    [Fact]
    public void Unity6000_7_WebGl_EliminatesRaiseHelpersInEndlessTextScript()
    {
        var dir = RequireWebGlTarget("6000700f1");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var endless = ws.Model.Types.FirstOrDefault(t => t.FullName == "EndlessTextScript");
        Assert.NotNull(endless);
        var cs = ws.Decompiler.DecompileType(endless!);
        Assert.DoesNotContain("wasm_fn_2628", cs, StringComparison.Ordinal);
    }

    [Fact]
    public void WasmMethodEmit_TrailingMethodInfoParamReuse_DoesNotShadowWithZero()
    {
        var mod = new ModuleDefinition("WasmParamReuseTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;
        var m = MakeStaticMethod(mod, f.Int32, f.Int32);
        // Wasm signature has trailing unused MethodInfo* parameter at local index 1.
        // Storing p0 + 7 into local 1 and reading it back must NOT return constant 0.
        var body = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            m,
            new WasmFuncType([0x7F, 0x7F], [0x7F]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [7L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalSet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(body.Instructions, ins => ins.OpCode.Code == CilCode.Add);
        Assert.Contains(body.Instructions, ins => ins.IsStloc());
        Assert.DoesNotContain(body.Instructions, ins => ins.OpCode.Code == CilCode.Ldc_I4_0);
        Assert.Equal(CilCode.Ret, body.Instructions[^1].OpCode.Code);
    }

    [Fact]
    public void WasmMethodEmit_OuterBranch_DoesNotUnderflowInnerBlockValues()
    {
        var mod = new ModuleDefinition("WasmOuterBrTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;
        var m = MakeStaticMethod(mod, f.Int32, f.Int32);
        // Outer block (base=0) pushes 10 onto stack, then opens inner block (base=1) whose arm br's to outer.
        // Trimming must stay at the innermost frame base (1) so the outer value isn't corrupted.
        var body = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            m,
            new WasmFuncType([0x7F], [0x7F]),
            [],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.Block, Operands = [0x40L - 0x80L] }, // void outer
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [10L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.Block, Operands = [0x40L - 0x80L] }, // void inner
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.If, Operands = [0x40L - 0x80L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.Br, Operands = [2UL] }, // branch to outer block
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.Return, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [99L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(body.Instructions, ins => ins.OpCode.Code is CilCode.Ldc_I4_S or CilCode.Ldc_I4 && Convert.ToInt32(ins.Operand) == 10);
        Assert.Contains(body.Instructions, ins => ins.OpCode.Code is CilCode.Ldc_I4_S or CilCode.Ldc_I4 && Convert.ToInt32(ins.Operand) == 99);
        Assert.Equal(CilCode.Ret, body.Instructions[^1].OpCode.Code);
    }

    [Fact]
    public void WasmMethodEmit_BrTableBlock_PreservesResultLocalAcrossArms()
    {
        var mod = new ModuleDefinition("WasmBrTableLocalsTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;
        var m = MakeStaticMethod(mod, f.Int32, f.Int32);
        // local 1 is written in arm 0 (42) and arm 1 (77), then read after the switch block.
        // Function-wide _locals must NOT be rolled back across br_table arms.
        var body = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            m,
            new WasmFuncType([0x7F], [0x7F]),
            [0x7F],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.Block, Operands = [0x40L - 0x80L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.Block, Operands = [0x40L - 0x80L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.Block, Operands = [0x40L - 0x80L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.BrTable, Operands = [new ulong[] { 0UL, 1UL }, 2UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [42L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalSet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.Br, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [77L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalSet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [1UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(body.Instructions, ins => ins.OpCode.Code == CilCode.Switch);
        Assert.Equal(CilCode.Ret, body.Instructions[^1].OpCode.Code);
        // Only a single CLR local should be allocated for Wasm local 1 across both switch arms.
        Assert.Single(body.LocalVariables);
        Assert.Equal(2, body.Instructions.Count(ins => ins.IsStloc()));
    }

    [Fact]
    public void WasmMethodEmit_NegativeAddPrologue_And_FrameAddrSlotStore_LiftCleanly()
    {
        var mod = new ModuleDefinition("WasmNegPrologueTest", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = mod.CorLibTypeFactory;
        var m = MakeStaticMethod(mod, f.Int32);
        // Emscripten negative-constant i32.add prologue + FinallyGuard storing frame address into frame slot.
        var body = WasmMethodEmit.LiftStandaloneForTests(
            mod,
            m,
            new WasmFuncType([], [0x7F]),
            [0x7F],
            [
                new WasmInstruction { Mnemonic = WasmMnemonic.GlobalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [-64L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalTee, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.GlobalSet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [16L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Add, Operands = [] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Store, Operands = [2UL, 8UL] }, // slot[8] = FrameAddr(16)
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Load, Operands = [2UL, 8UL] },  // reloads FrameAddr(16)
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Const, Operands = [123L] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Store, Operands = [2UL, 0UL] }, // stores 123 into slot[16]
                new WasmInstruction { Mnemonic = WasmMnemonic.LocalGet, Operands = [0UL] },
                new WasmInstruction { Mnemonic = WasmMnemonic.I32Load, Operands = [2UL, 16UL] }, // loads 123 from slot[16]
                new WasmInstruction { Mnemonic = WasmMnemonic.End, Operands = [] },
            ]);
        Assert.Contains(body.Instructions, ins => ins.OpCode.Code is CilCode.Ldc_I4_S or CilCode.Ldc_I4 && Convert.ToInt32(ins.Operand) == 123);
        Assert.Equal(CilCode.Ret, body.Instructions[^1].OpCode.Code);
    }

    [Fact]
    public void WasmBinaryImage_SkipsPassiveElementSegmentAndResolvesImmutableGlobalOffset()
    {
        var tmpPath = Path.Combine(Path.GetTempPath(), $"il2cpp-wasm-elem-{Guid.NewGuid():N}.wasm");
        try
        {
            static void AddSection(List<byte> dst, byte id, params byte[] payload)
            {
                dst.Add(id);
                var len = (uint)payload.Length;
                do
                {
                    var b = (byte)(len & 0x7F);
                    len >>= 7;
                    if (len != 0) b |= 0x80;
                    dst.Add(b);
                } while (len != 0);
                dst.AddRange(payload);
            }

            var wasm = new List<byte> { 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 };
            // Type section (1): () -> ()
            AddSection(wasm, 1, 0x01, 0x60, 0x00, 0x00);
            // Function section (3): 1 defined function (func 0)
            AddSection(wasm, 3, 0x01, 0x00);
            // Table section (4): 1 funcref table, min=10
            AddSection(wasm, 4, 0x01, 0x70, 0x00, 0x0A);
            // Global section (6): global 0 = immutable i32 const 5
            AddSection(wasm, 6, 0x01, 0x7F, 0x00, 0x41, 0x05, 0x0B);
            // Element section (9): 2 segments
            //   seg 0: passive (flags=1, elemkind=0, count=1, func 0)
            //   seg 1: active table 0 with global.get 0 offset (flags=0, 0x23 0x00 0x0B, count=1, func 0)
            AddSection(wasm, 9, 0x02,
                0x01, 0x00, 0x01, 0x00,
                0x00, 0x23, 0x00, 0x0B, 0x01, 0x00);
            // Code section (10): 1 empty function
            AddSection(wasm, 10, 0x01, 0x02, 0x00, 0x0B);

            File.WriteAllBytes(tmpPath, [.. wasm]);

            var img = WasmBinaryImage.Load(tmpPath, NullDiagnosticSink.Instance);
            Assert.False(img.TryGetFunctionIndex(0, out _));
            Assert.True(img.TryGetFunctionIndex(5, out var fi));
            Assert.Equal(0u, fi);
        }
        finally
        {
            if (File.Exists(tmpPath)) File.Delete(tmpPath);
        }
    }

    [Fact]
    public void Unity6000_7_WebGl_HelperClassifiers_MatchPositiveAndRejectNegativeFunctions()
    {
        var dir = RequireWebGlTarget("6000700f1");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var wasm = Assert.IsType<WasmBinaryImage>(ws.Binary);
        var lifter = new WasmLifter(ws.Symbolizer!, ws.Stubs!, wasm, NullDiagnosticSink.Instance);

        // Positive checks on known 6000.7.0f1 runtime/CRT helper function indices.
        Assert.True(lifter.IsClassInitHelper(79992));
        Assert.True(lifter.IsIsInstHelper(2256));
        Assert.True(lifter.IsModfHelper(7442));
        Assert.True(lifter.IsRaiseHelper(2623));
        Assert.True(lifter.TryGetExceptionFactory(2274, out var ns, out var name));
        Assert.Equal("System", ns);
        Assert.Equal("ArrayTypeMismatchException", name);

        // Negative checks: unrelated functions must NOT be misclassified.
        Assert.False(lifter.IsClassInitHelper(7442));
        Assert.False(lifter.IsIsInstHelper(79992));
        Assert.False(lifter.IsModfHelper(2256));
        Assert.False(lifter.IsRaiseHelper(7442));
        Assert.False(lifter.TryGetExceptionFactory(79992, out _, out _));
        Assert.False(lifter.TryUnwrapForwardingWrapper(7442, out _));
    }

    [Fact]
    public void Unity6000_7_WebGl_SfrControlsAiLocationAndCoroutines_DecompileCleanly()
    {
        var dir = RequireWebGlTarget("6000700f1");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        // Assembly_CSharp__SFR: v108+ static Il2CppType* globals become typeof(...).TypeHandle with zero Asm escapes.
        var sfr = ws.Model.Types.FirstOrDefault(t => t.FullName == "Assembly_CSharp__SFR");
        Assert.NotNull(sfr);
        var sfrCs = ws.Decompiler.DecompileType(sfr!);
        Assert.Contains("typeof(AILocationSelectorScript).TypeHandle", sfrCs, StringComparison.Ordinal);
        Assert.DoesNotContain("NativeIntrinsics.Asm(\"typeof(", sfrCs, StringComparison.Ordinal);

        // ControlsMenu.FormatKeyText: lifted cleanly without LiftFailure.
        var controls = ws.Model.Types.FirstOrDefault(t => t.FullName == "ControlsMenu");
        Assert.NotNull(controls);
        var controlsCs = ws.Decompiler.DecompileType(controls!);
        var fmtStart = controlsCs.IndexOf("FormatKeyText", StringComparison.Ordinal);
        Assert.True(fmtStart >= 0, "FormatKeyText not found in ControlsMenu.");
        var fmtEnd = controlsCs.IndexOf("\n    public ", fmtStart, StringComparison.Ordinal);
        if (fmtEnd < 0) fmtEnd = controlsCs.IndexOf("\n    private ", fmtStart, StringComparison.Ordinal);
        var fmtSlice = fmtEnd > fmtStart ? controlsCs[fmtStart..fmtEnd] : controlsCs[fmtStart..];
        Assert.Contains("\"ESC\"", fmtSlice, StringComparison.Ordinal);
        Assert.Contains("ToString()", fmtSlice, StringComparison.Ordinal);
        Assert.DoesNotContain("throw null;", fmtSlice, StringComparison.Ordinal);
        Assert.DoesNotContain("Lifting failed", fmtSlice, StringComparison.Ordinal);

        // AILocationSelectorScript.GetNewTarget: modf lifts cleanly without LiftFailure.
        var ai = ws.Model.Types.FirstOrDefault(t => t.FullName == "AILocationSelectorScript");
        Assert.NotNull(ai);
        var aiCs = ws.Decompiler.DecompileType(ai!);
        Assert.Contains("Math.Truncate", aiCs, StringComparison.Ordinal);
        Assert.DoesNotContain("throw null;", aiCs, StringComparison.Ordinal);

        // GameControllerScript: BootAnimation and Teleporter reconstruct cleanly into yield return / yield break iterators.
        var gc = ws.Model.Types.FirstOrDefault(t => t.FullName == "GameControllerScript");
        Assert.NotNull(gc);
        var gcCs = ws.Decompiler.DecompileType(gc!);
        Assert.Contains("IEnumerator BootAnimation()", gcCs, StringComparison.Ordinal);
        Assert.Contains("IEnumerator Teleporter()", gcCs, StringComparison.Ordinal);
        Assert.Contains("yield return null;", gcCs, StringComparison.Ordinal);
        Assert.DoesNotContain("_BootAnimation_d__19", gcCs, StringComparison.Ordinal);
        Assert.DoesNotContain("_Teleporter_d__20", gcCs, StringComparison.Ordinal);

        // MathGameScript: covariant array-store ArrayTypeMismatchException tails are elided cleanly.
        var math = ws.Model.Types.FirstOrDefault(t => t.FullName == "MathGameScript");
        Assert.NotNull(math);
        var mathCs = ws.Decompiler.DecompileType(math!);
        Assert.DoesNotContain("wasm_fn_2274", mathCs, StringComparison.Ordinal);
    }

    [Fact]
    public void ExplicitImplementationFixer_SugarsExplicitInterfaceAccessorCalls()
    {
        var tree = new ICSharpCode.Decompiler.CSharp.Syntax.SyntaxTree();
        var method = new ICSharpCode.Decompiler.CSharp.Syntax.MethodDeclaration
        {
            Name = "M",
            ReturnType = new ICSharpCode.Decompiler.CSharp.Syntax.PrimitiveType("void"),
            Body = new ICSharpCode.Decompiler.CSharp.Syntax.BlockStatement
            {
                Statements =
                {
                    new ICSharpCode.Decompiler.CSharp.Syntax.ExpressionStatement(
                        new ICSharpCode.Decompiler.CSharp.Syntax.InvocationExpression(
                            new ICSharpCode.Decompiler.CSharp.Syntax.MemberReferenceExpression(
                                new ICSharpCode.Decompiler.CSharp.Syntax.IdentifierExpression("x"),
                                "UnityEngine.UI.ICanvasElement.get_transform")))
                }
            }
        };
        var type = new ICSharpCode.Decompiler.CSharp.Syntax.TypeDeclaration { Name = "T" };
        type.Members.Add(method);
        tree.Members.Add(type);

        Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces.ExplicitImplementationFixer.Apply(tree);

        var text = tree.ToString();
        Assert.Contains("((global::UnityEngine.UI.ICanvasElement)x).transform", text, StringComparison.Ordinal);
        Assert.DoesNotContain("get_transform", text, StringComparison.Ordinal);
    }

    [Fact]
    public void Unity6000_7_WebGl_InterfaceLookupHelper_PositiveAndNegative()
    {
        var dir = RequireWebGlTarget("6000700f1");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);
        var wasm = Assert.IsType<WasmBinaryImage>(ws.Binary);
        var lifter = new WasmLifter(ws.Symbolizer!, ws.Stubs!, wasm, NullDiagnosticSink.Instance);

        Assert.True(lifter.IsInterfaceLookupHelper(2400));
        Assert.False(lifter.IsInterfaceLookupHelper(79992));
        Assert.False(lifter.IsInterfaceLookupHelper(7442));
        Assert.False(lifter.IsInterfaceLookupHelper(2256));
    }

    [Fact]
    public void Unity6000_7_WebGl_Pass2_LiftFailures_EventManager_And_Coroutines()
    {
        var dir = RequireWebGlTarget("6000700f1");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        // InputManager.ConvertInputActionToString: lifts cleanly without LiftFailure.
        var inputMgr = ws.Model.Types.FirstOrDefault(t => t.FullName == "InputManager");
        Assert.NotNull(inputMgr);
        var inputCs = ws.Decompiler.DecompileType(inputMgr!);
        var convIdx = inputCs.IndexOf("ConvertInputActionToString", StringComparison.Ordinal);
        Assert.True(convIdx >= 0);
        var convEnd = inputCs.IndexOf("\n\tpublic ", convIdx, StringComparison.Ordinal);
        var convSlice = convEnd > convIdx ? inputCs[convIdx..convEnd] : inputCs[convIdx..];
        Assert.DoesNotContain("Lifting failed", convSlice, StringComparison.Ordinal);
        Assert.DoesNotContain("throw null;", convSlice, StringComparison.Ordinal);

        // CameraController.LateUpdate: lifts cleanly without LiftFailure.
        var camCtrl = ws.Model.Types.FirstOrDefault(t => t.FullName == "TMPro.Examples.CameraController");
        Assert.NotNull(camCtrl);
        var camCs = ws.Decompiler.DecompileType(camCtrl!);
        Assert.DoesNotContain("Lifting failed", camCs, StringComparison.Ordinal);

        // TMP_TextSelector_B OnEnable/OnDisable: class-init result-if elides TMPro_EventManager_TypeInfo Asm.
        var selB = ws.Model.Types.FirstOrDefault(t => t.FullName == "TMPro.Examples.TMP_TextSelector_B");
        Assert.NotNull(selB);
        var selBCs = ws.Decompiler.DecompileType(selB!);
        Assert.Contains("TMPro_EventManager.TEXT_CHANGED_EVENT", selBCs, StringComparison.Ordinal);
        Assert.DoesNotContain("NativeIntrinsics.Asm(\"TMPro_EventManager_TypeInfo\")", selBCs, StringComparison.Ordinal);

        // DefaultSettingsScript.CloseOptions and PlayerScript.KeepTheHudOff: reconstructed into yield return iterators.
        var defSettings = ws.Model.Types.FirstOrDefault(t => t.FullName == "DefaultSettingsScript");
        Assert.NotNull(defSettings);
        var defCs = ws.Decompiler.DecompileType(defSettings!);
        Assert.Contains("IEnumerator CloseOptions()", defCs, StringComparison.Ordinal);
        Assert.Contains("yield return new WaitForEndOfFrame();", defCs, StringComparison.Ordinal);

        var player = ws.Model.Types.FirstOrDefault(t => t.FullName == "PlayerScript");
        Assert.NotNull(player);
        var playerCs = ws.Decompiler.DecompileType(player!);
        Assert.Contains("IEnumerator KeepTheHudOff()", playerCs, StringComparison.Ordinal);
        Assert.Contains("yield return new WaitForEndOfFrame();", playerCs, StringComparison.Ordinal);
    }

    [Fact]
    public void Unity7000_0_WebGl_DoorScript_RebindsFoldedGetTransformToComponent()
    {
        var dir = RequireWebGlTarget("700000a23");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var door = ws.Model.Types.FirstOrDefault(t => t.FullName == "DoorScript");
        Assert.NotNull(door);
        var doorCs = ws.Decompiler.DecompileType(door!);
        Assert.Contains("transform.position", doorCs, StringComparison.Ordinal);
        Assert.DoesNotContain("default(UnityEngine.Transform)", doorCs, StringComparison.Ordinal);
        Assert.DoesNotContain("ICanvasElement", doorCs, StringComparison.Ordinal);
    }

    [Fact]
    public void Unity6000_7_WebGl_Pass3_CrtMath_LeafClones_And_CleanScripts()
    {
        var dir = RequireWebGlTarget("6000700f1");
        using var ws = Il2CppWorkspace.Load(dir, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var wasm = Assert.IsType<WasmBinaryImage>(ws.Binary);
        var lifter = new WasmLifter(ws.Symbolizer!, ws.Stubs!, wasm, NullDiagnosticSink.Instance);

        // Positive + negative metadata-init helper (func 2624).
        Assert.True(lifter.IsMetadataInitHelper(2624));
        Assert.False(lifter.IsMetadataInitHelper(73727));
        Assert.False(lifter.IsMetadataInitHelper(79992));

        // Raise helper limit (func 2630 > 40 insns).
        Assert.True(lifter.IsRaiseHelper(2630));
        Assert.False(lifter.IsRaiseHelper(73727));

        // Structural musl f32 CRT math recognition (positive + negative).
        Assert.True(lifter.TryRecognizeCrtMath(7168, out var sinM));
        Assert.Equal("Sin", sinM.MathName);
        Assert.True(sinM.IsSingle);
        Assert.False(sinM.IsModulus);

        Assert.True(lifter.TryRecognizeCrtMath(8666, out var cosM));
        Assert.Equal("Cos", cosM.MathName);
        Assert.True(cosM.IsSingle);

        Assert.True(lifter.TryRecognizeCrtMath(8668, out var atan2M));
        Assert.Equal("Atan2", atan2M.MathName);
        Assert.True(atan2M.IsSingle);

        Assert.True(lifter.TryRecognizeCrtMath(8669, out var acosM));
        Assert.Equal("Acos", acosM.MathName);
        Assert.True(acosM.IsSingle);

        Assert.True(lifter.TryRecognizeCrtMath(36532, out var fmodM));
        Assert.True(fmodM.IsModulus);
        Assert.True(fmodM.IsSingle);

        Assert.False(lifter.TryRecognizeCrtMath(73727, out _));
        Assert.False(lifter.TryRecognizeCrtMath(2624, out _));

        // DAE-cloned leaf method fingerprinting (Vector3.Distance = func 73727).
        Assert.True(lifter.TryMatchLeafClone(73727, out var distSym));
        Assert.Contains("Vector3::Distance", distSym.DisplayName, StringComparison.Ordinal);
        Assert.False(lifter.TryMatchLeafClone(7168, out _));

        // Clean end-to-end scripts from Pass 3 fixes.
        string Decompile(string fullName)
        {
            var td = ws.Model.Types.FirstOrDefault(t => t.FullName == fullName);
            Assert.NotNull(td);
            return ws.Decompiler.DecompileType(td!);
        }

        // SelectExpr address & field-offset folding.
        var startBtn = Decompile("StartButton");
        Assert.DoesNotContain("NativeIntrinsics.Asm", startBtn, StringComparison.Ordinal);
        var playerMove = Decompile("PlayerMovement");
        Assert.DoesNotContain("NativeIntrinsics.Asm", playerMove, StringComparison.Ordinal);

        // Class-init guard block / br_if elision.
        Assert.DoesNotContain("initialized", Decompile("BaldiScript"), StringComparison.Ordinal);
        Assert.DoesNotContain("initialized", Decompile("ExitTriggerScript"), StringComparison.Ordinal);
        Assert.DoesNotContain("initialized", Decompile("TMPro.TMP_PhoneNumberValidator"), StringComparison.Ordinal);

        // Persistent array-element pointer local (BullyScript.item[num8] = 0).
        Assert.DoesNotContain("NativeIntrinsics.Stmt", Decompile("BullyScript"), StringComparison.Ordinal);

        // Leaf clone Vector3.Distance + CRT math recovery.
        Assert.DoesNotContain("wasm_fn_73727", Decompile("PickupScript"), StringComparison.Ordinal);
        Assert.DoesNotContain("wasm_fn_8668", Decompile("FirstPrizeScript"), StringComparison.Ordinal);
        Assert.DoesNotContain("wasm_fn_7168", Decompile("TMPro.Examples.ObjectSpin"), StringComparison.Ordinal);
        Assert.DoesNotContain("wasm_fn_8666", Decompile("TMPro.Examples.ObjectSpin"), StringComparison.Ordinal);
        Assert.DoesNotContain("wasm_fn_36532", Decompile("TMPro.Examples.SimpleScript"), StringComparison.Ordinal);

        // StructChunkExpr FramePairExpr backing.
        Assert.DoesNotContain("struct_chunk", Decompile("TMPro.Examples.TMP_ExampleScript_01"), StringComparison.Ordinal);
        Assert.DoesNotContain("struct_chunk", Decompile("TMPro.Examples.CameraController"), StringComparison.Ordinal);

        // CondSelectExpr indirect call dispatch + trailing MethodInfo* skip.
        var dpCs = Decompile("MaterialKit.DpCanvasScaler");
        Assert.DoesNotContain("wasm_indirect", dpCs, StringComparison.Ordinal);
        Assert.DoesNotContain("vtable[19].method", dpCs, StringComparison.Ordinal);
        Assert.DoesNotContain("vtable[20].method", dpCs, StringComparison.Ordinal);

        // Flattened array-byte-offset load/store + StructArray this-address recovery.
        Assert.DoesNotContain("NativeIntrinsics.Stmt", Decompile("TMPro.Examples.VertexJitter"), StringComparison.Ordinal);
        Assert.DoesNotContain("NativeIntrinsics.Asm", Decompile("TMPro.Examples.VertexJitter"), StringComparison.Ordinal);
        Assert.DoesNotContain("&BinaryExpr", Decompile("TMPro.Examples.VertexZoom"), StringComparison.Ordinal);

        // System.Array.Length + obj->klass == TypeInfo.
        Assert.DoesNotContain("Font_TypeInfo", Decompile("TMPro.Examples.Benchmark01"), StringComparison.Ordinal);
        Assert.DoesNotContain("KeyCode[]_TypeInfo", Decompile("ControlsMenu"), StringComparison.Ordinal);
        Assert.DoesNotContain("NativeIntrinsics.Asm(\"*(LocalExpr+0xC)\")", Decompile("ControlsMenu"), StringComparison.Ordinal);

        // Loop local reuse / br_table isolation in Benchmark02.
        Assert.DoesNotContain("wasm_indirect", Decompile("TMPro.Examples.Benchmark02"), StringComparison.Ordinal);
    }
}
