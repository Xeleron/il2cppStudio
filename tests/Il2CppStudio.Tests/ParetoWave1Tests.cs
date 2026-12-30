using System.Reflection;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic regression tests for Wave 1 Pareto recovery fixes:
/// zero-idiom/stack-adjust/RIP-UInt8/IAT guards in <see cref="InlinedCalleeMatcher"/>,
/// self-shuffle broadcast + packed <c>mulps</c> in <see cref="ScalarIdioms"/>,
/// paired hoisted init-flag guard elision in <see cref="BlockGraph"/>,
/// <see cref="MarkerKind.Klass"/> spill-origin join merging in <see cref="RegisterTracker"/>,
/// 32-bit+ <see cref="StructChunkExpr"/> shifts in <see cref="InstructionTranslators"/>,
/// and Win64/Win32 <c>IsInst</c> thunk unwrapping in <see cref="RuntimeHelperMap"/>.
/// </summary>
// BlockGraph guard elision reads the process-global ABI (first argument
// register, pointer size); parallel tests mutating it would flip the
// proof. Run this class non-parallel and pin the ABI in the test.
[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class ParetoWave1Collection
{
    public const string Name = nameof(ParetoWave1Tests);
}

[Collection(ParetoWave1Collection.Name)]
public sealed class ParetoWave1Tests
{
    private const ulong BaseVa = 0x180001000UL;

    private static List<Instruction> Assemble64(Action<Assembler> build, ulong va = BaseVa)
    {
        var asm = new Assembler(64);
        build(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), va);
        var bytes = ms.ToArray();
        var decoder = Decoder.Create(64, bytes, va);
        var list = new List<Instruction>();
        while (decoder.IP < va + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static List<Instruction> Assemble32(Action<Assembler> build, uint va = 0x10001000u)
    {
        var asm = new Assembler(32);
        build(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), va);
        var bytes = ms.ToArray();
        var decoder = Decoder.Create(32, bytes, va);
        var list = new List<Instruction>();
        while (decoder.IP < va + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static (ModuleDefinition Module, CorLibTypeFactory Corlib, RegisterTracker Regs,
        OperandReader Reader, OperandWriter Writer, ScalarIdioms Idioms, EmitContext Ctx) NewLifterFixture()
    {
        var mod = new ModuleDefinition("ParetoWave1", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = mod.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib) { RspDelta = 64 };
        var slots = new StructSlotTable(regs);
        var reader = new OperandReader(regs, slots, null!, null!, corlib);
        var writer = new OperandWriter(regs, slots, null!);
        var idioms = new ScalarIdioms(regs, reader, writer, corlib, null!, null!);
        var ctx = new EmitContext(body.Instructions, mod, StubAssemblyBuilder.CreateIntrinsics(mod));
        return (mod, corlib, regs, reader, writer, idioms, ctx);
    }

    [Fact]
    public void InlinedCalleeMatcher_SkipsZeroIdiomsStackAdjustsAndRipUInt8Flags()
    {
        const ulong helperVa = 0x180005000UL;
        var initFlagVa = 0UL;
        var constVa = 0UL;
        var ins = Assemble64(a =>
        {
            var flagLbl = a.CreateLabel();
            var constLbl = a.CreateLabel();
            a.sub(rsp, 0x38);
            a.cmp(__byte_ptr[flagLbl], 0);
            a.xorps(xmm0, xmm0);
            a.addsd(xmm0, __qword_ptr[constLbl]);
            a.call(helperVa);
            a.add(rsp, 0x38);
            a.ret();
            a.Label(ref flagLbl);
            a.db(0);
            a.Label(ref constLbl);
            a.dq(0);
        });
        initFlagVa = ins[1].IPRelativeMemoryAddress;
        constVa = ins[3].IPRelativeMemoryAddress;
        var bodyIns = ins.Take(7).ToList();
        var fn = new DisassembledFunction(BaseVa, bodyIns[^1].NextIP, bodyIns, false);
        var extract = typeof(InlinedCalleeMatcher).GetMethod("Extract", BindingFlags.NonPublic | BindingFlags.Static)!;
        var (tokens, _) = ((List<string>, HashSet<Mnemonic>))extract.Invoke(null, [fn, null])!;

        Assert.DoesNotContain(tokens, t => t.StartsWith("OXor", StringComparison.Ordinal));
        Assert.DoesNotContain(tokens, t => t is "OSub" or "OAdd");
        Assert.DoesNotContain(tokens, t => t.Contains($"{initFlagVa:X}", StringComparison.Ordinal));
        Assert.Contains($"M{constVa:X}", tokens);
        Assert.Contains("OAddsd", tokens);
        Assert.Contains($"A{helperVa:X}", tokens);
    }

    [Fact]
    public void InlinedCalleeMatcher_RejectsIndirectBranchIatStub()
    {
        var ins = Assemble32(a =>
        {
            a.jmp(__dword_ptr[0x113CF370u]);
            a.jmp(__dword_ptr[0x113CF36Cu]);
        });
        var fn = new DisassembledFunction(0x10001000UL, ins[^1].NextIP, ins, false);
        var startsIndirect = typeof(InlinedCalleeMatcher).GetMethod("StartsWithIndirectBranch", BindingFlags.NonPublic | BindingFlags.Static)!;
        Assert.True((bool)startsIndirect.Invoke(null, [fn])!);
    }

    [Fact]
    public void ScalarIdioms_SelfShuffleZeroBroadcastsPackedFloat4_AndMulpsProducesPair()
    {
        var (_, corlib, regs, _, _, idioms, ctx) = NewLifterFixture();
        var fx = new FloatExpr(2.0, single: true);
        var fy = new FloatExpr(3.0, single: true);
        var scale = new FloatExpr(5.0, single: true);
        regs.Set(Register.XMM1, scale);
        regs.Set(Register.XMM2, new PackedFloatsExpr(fx, fy, corlib.Single));

        var ins = Assemble64(a =>
        {
            a.shufps(xmm1, xmm1, 0);
            a.mulps(xmm2, xmm1);
        });
        Assert.True(idioms.TryTranslate(ctx, ins[0]));
        var broadcast = Assert.IsType<PackedFloat4Expr>(regs.Get(Register.XMM1));
        Assert.Same(scale, broadcast.Lane0);
        Assert.Same(scale, broadcast.Lane3);

        Assert.True(idioms.TryTranslate(ctx, ins[1]));
        var product = Assert.IsType<PackedFloatsExpr>(regs.Get(Register.XMM2));
        Assert.Equal(CilCode.Mul, Assert.IsType<BinaryExpr>(product.Lane0).Op.Code);
        Assert.Equal(CilCode.Mul, Assert.IsType<BinaryExpr>(product.Lane1).Op.Code);
    }

    [Fact]
    public void ScalarIdioms_BroadcastMulps_DiffExecMatchesVector3Scale()
    {
        var mod = new ModuleDefinition("VecMulDiff", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = mod.CorLibTypeFactory;
        var vecType = new TypeDefinition("Test", "Vec2",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed,
            corlib.Object.Type.ToTypeDefOrRef());
        mod.TopLevelTypes.Add(vecType);

        var sig = MethodSignature.CreateStatic(corlib.Single, [corlib.Single, corlib.Single, corlib.Single]);
        var lifted = new MethodDefinition("ScaleX",
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static, sig)
        {
            CilMethodBody = new CilMethodBody()
        };
        var expected = new MethodDefinition("ScaleX",
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static, sig)
        {
            CilMethodBody = new CilMethodBody()
        };
        vecType.Methods.Add(lifted);
        var expMod = new ModuleDefinition("VecMulExp", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var expType = new TypeDefinition("Test", "Vec2",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed,
            expMod.CorLibTypeFactory.Object.Type.ToTypeDefOrRef());
        expMod.TopLevelTypes.Add(expType);
        expType.Methods.Add(expected);

        var regs = new RegisterTracker(lifted.CilMethodBody, corlib) { RspDelta = 64 };
        var slots = new StructSlotTable(regs);
        var reader = new OperandReader(regs, slots, null!, null!, corlib);
        var writer = new OperandWriter(regs, slots, null!);
        var idioms = new ScalarIdioms(regs, reader, writer, corlib, null!, null!);
        var ctx = new EmitContext(lifted.CilMethodBody.Instructions, mod, StubAssemblyBuilder.CreateIntrinsics(mod));

        regs.Set(Register.XMM1, new ArgExpr(lifted.Parameters[2], corlib.Single));
        regs.Set(Register.XMM2, new PackedFloatsExpr(new ArgExpr(lifted.Parameters[0], corlib.Single), new ArgExpr(lifted.Parameters[1], corlib.Single), corlib.Single));
        var ins = Assemble64(a =>
        {
            a.shufps(xmm1, xmm1, 0);
            a.mulps(xmm2, xmm1);
        });
        Assert.True(idioms.TryTranslate(ctx, ins[0]));
        Assert.True(idioms.TryTranslate(ctx, ins[1]));
        var prod = Assert.IsType<PackedFloatsExpr>(regs.Get(Register.XMM2));
        prod.Lane0.Emit(ctx);
        lifted.CilMethodBody.Instructions.Add(CilOpCodes.Ret);

        var eil = expected.CilMethodBody.Instructions;
        eil.Add(CilOpCodes.Ldarg_0);
        eil.Add(CilOpCodes.Ldarg_2);
        eil.Add(CilOpCodes.Mul);
        eil.Add(CilOpCodes.Ret);

        var modAsm = new AssemblyDefinition("VecMulDiff", new Version(1, 0, 0, 0));
        modAsm.Modules.Add(mod);
        var expAsm = new AssemblyDefinition("VecMulExp", new Version(1, 0, 0, 0));
        expAsm.Modules.Add(expMod);

        var inputs = new List<object?[]> { new object?[] { 2.5f, -4.0f, 3.0f }, new object?[] { 0f, 1f, -7.25f }, new object?[] { float.NaN, 1f, 2f } };
        var res = DiffExecHarness.CompareMethods(
            DiffExecHarness.EmitModuleBytes(mod), DiffExecHarness.EmitModuleBytes(expMod),
            "Test.Vec2", "ScaleX", inputs);
        Assert.True(res.AllMatched, res.FirstMismatch);
    }

    [Fact]
    public void BlockGraph_PairedInitFlagGuards_ElidesPurePairAndRejectsManagedCall()
    {
        using var _abiScope = ArgumentLocations.Push(NativeAbi.Win64);
        const ulong initHelperVa = 0x1801A3CC0UL;
        const ulong managedVa = 0x180500000UL;

        var pureIns = Assemble64(a =>
        {
            var l1 = a.CreateLabel();
            var l2 = a.CreateLabel();
            var flagLbl = a.CreateLabel();
            var usageLbl = a.CreateLabel();
            a.movzx(ecx, __byte_ptr[flagLbl]);
            a.test(cl, cl);
            a.jne(l1);
            a.lea(rcx, __qword_ptr[usageLbl]);
            a.call(initHelperVa);
            a.mov(cl, 1);
            a.mov(__byte_ptr[flagLbl], cl);
            a.Label(ref l1);
            a.mov(rdx, __qword_ptr[usageLbl]);
            a.test(cl, cl);
            a.jne(l2);
            a.lea(rcx, __qword_ptr[usageLbl]);
            a.call(initHelperVa);
            a.mov(rdx, __qword_ptr[usageLbl]);
            a.mov(__byte_ptr[flagLbl], 1);
            a.Label(ref l2);
            a.mov(rax, rdx);
            a.ret();
            a.Label(ref flagLbl);
            a.db(0);
            a.Label(ref usageLbl);
            a.dq(0);
        });
        var pureUsageVa = pureIns[3].IPRelativeMemoryAddress;
        var pureReg = CreateSyntheticRegistration(pureUsageVa);
        var pureGraph = new BlockGraph(pureIns, pureReg, helperKind: va => va == initHelperVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown);
        Assert.Equal(2, pureGraph.ElidedGuards);

        var impureIns = Assemble64(a =>
        {
            var l1 = a.CreateLabel();
            var l2 = a.CreateLabel();
            var flagLbl = a.CreateLabel();
            var usageLbl = a.CreateLabel();
            a.movzx(ecx, __byte_ptr[flagLbl]);
            a.test(cl, cl);
            a.jne(l1);
            a.lea(rcx, __qword_ptr[usageLbl]);
            a.call(initHelperVa);
            a.mov(cl, 1);
            a.mov(__byte_ptr[flagLbl], cl);
            a.Label(ref l1);
            a.mov(rdx, __qword_ptr[usageLbl]);
            a.test(cl, cl);
            a.jne(l2);
            a.lea(rcx, __qword_ptr[usageLbl]);
            a.call(initHelperVa);
            a.call(managedVa);
            a.mov(__byte_ptr[flagLbl], 1);
            a.Label(ref l2);
            a.mov(rax, rdx);
            a.ret();
            a.Label(ref flagLbl);
            a.db(0);
            a.Label(ref usageLbl);
            a.dq(0);
        });
        var impureUsageVa = impureIns[3].IPRelativeMemoryAddress;
        var impureReg = CreateSyntheticRegistration(impureUsageVa);
        var impureGraph = new BlockGraph(impureIns, impureReg, helperKind: va => va == initHelperVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown);
        Assert.Equal(0, impureGraph.ElidedGuards);
    }

    [Fact]
    public void RegisterTracker_MergesKlassMarkersAcrossSpillOrigin()
    {
        var mod = new ModuleDefinition("KlassMerge", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = mod.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);

        var fieldRef = new MemberReference(corlib.Object.Type, "Text", new FieldSignature(corlib.Object));
        var fieldBase = new FieldExpr(new ThisStructExpr(corlib.Object), fieldRef, corlib.Object);
        var local = regs.NewLocal(corlib.Object);
        var localBase = new LocalExpr(local);

        var recordSpill = typeof(RegisterTracker).GetMethod("RecordSpillOrigin", BindingFlags.NonPublic | BindingFlags.Instance)!;
        recordSpill.Invoke(regs, [local, fieldBase]);

        var m1 = new MarkerExpr(MarkerKind.Klass, 42, "TMP_Text->klass", fieldBase);
        var m2 = new MarkerExpr(MarkerKind.Klass, 42, "TMP_Text->klass", localBase);

        var merge = typeof(RegisterTracker).GetMethod("TryMergeKlassMarkersBySpillOrigin", BindingFlags.NonPublic | BindingFlags.Instance)!;
        object?[] args = [new List<Expr?> { m1, m2 }, null];
        Assert.True((bool)merge.Invoke(regs, args)!);
        var merged = Assert.IsType<MarkerExpr>(args[1]);
        Assert.Same(localBase, merged.Base);
    }

    [Fact]
    public void RuntimeHelperMap_UnwrapsWin64ZeroArgTailThunkAndWin32ZeroFlagWrapper()
    {
        const ulong targetVa = 0x180182780UL;
        var w64 = Assemble64(a =>
        {
            a.xor(r8d, r8d);
            a.jmp(targetVa);
        });
        Assert.Equal(targetVa, RuntimeHelperMap.TryUnwrapZeroArgTailThunk(w64));

        const uint w32Target = 0x10137C80u;
        var w32 = Assemble32(a =>
        {
            a.push(ebp);
            a.mov(ebp, esp);
            a.push(0);
            a.push(__dword_ptr[ebp + 0x0C]);
            a.push(__dword_ptr[ebp + 0x08]);
            a.call(w32Target);
            a.add(esp, 0x0C);
            a.pop(ebp);
            a.ret();
        });
        Assert.Equal(w32Target, RuntimeHelperMap.TryUnwrapWin32ZeroFlagCallWrapper(w32));
    }

    [Fact]
    public void ArgumentLocations_Push_RestoresPreviousAbiOnNormalExitAndException()
    {
        var original = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using (ArgumentLocations.Push(NativeAbi.SysV))
            {
                Assert.Equal(NativeAbi.SysV, ArgumentLocations.Abi);
                using (ArgumentLocations.Push(NativeAbi.Win32))
                {
                    Assert.Equal(NativeAbi.Win32, ArgumentLocations.Abi);
                    using (ArgumentLocations.Push(NativeAbi.Wasm32))
                    {
                        Assert.Equal(NativeAbi.Wasm32, ArgumentLocations.Abi);
                    }
                    Assert.Equal(NativeAbi.Win32, ArgumentLocations.Abi);
                }
                Assert.Equal(NativeAbi.SysV, ArgumentLocations.Abi);
            }
            Assert.Equal(NativeAbi.Win64, ArgumentLocations.Abi);

            void ThrowInsideScope()
            {
                using var _ = ArgumentLocations.Push(NativeAbi.Win32);
                Assert.Equal(NativeAbi.Win32, ArgumentLocations.Abi);
                throw new InvalidOperationException("unwind");
            }
            Assert.Throws<InvalidOperationException>((Action)ThrowInsideScope);
            Assert.Equal(NativeAbi.Win64, ArgumentLocations.Abi);
        }
        finally
        {
            ArgumentLocations.Abi = original;
        }
    }

    [Fact]
    public void BlockGraph_PairedInitFlagGuards_IgnoresPriorThreadAbiWhenScoped()
    {
        var original = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.SysV;
            BlockGraph_PairedInitFlagGuards_ElidesPurePairAndRejectsManagedCall();
            Assert.Equal(NativeAbi.SysV, ArgumentLocations.Abi);
        }
        finally
        {
            ArgumentLocations.Abi = original;
        }
    }

    private static Il2CppRegistration CreateSyntheticRegistration(ulong usageVa)
    {
        var img = new SyntheticPeImage(0x180000000UL, 0x180001000UL, new byte[0x1000]);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prop = typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.MetadataUsages))!;
        prop.SetValue(reg, new Dictionary<ulong, MetadataUsage>
        {
            [usageVa] = new MetadataUsage(usageVa, MetadataUsageKind.TypeInfo, 1),
        });
        return reg;
    }

    private sealed class SyntheticPeImage(ulong imageBase, ulong textVa, byte[] textBytes) : IBinaryImage
    {
        public string Path => "synthetic.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections { get; } =
            [new BinarySection(".text", textVa - imageBase, (ulong)textBytes.Length, 0, textBytes.Length, IsExecutable: true, IsWritable: false, IsReadable: true)];
        public ReadOnlyMemory<byte> Data => textBytes;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset)
        {
            var start = textVa - imageBase;
            if (rva >= start && rva < start + (ulong)textBytes.Length) { fileOffset = (long)(rva - start); return true; }
            fileOffset = -1; return false;
        }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva)
        {
            if (fileOffset >= 0 && fileOffset < textBytes.Length) { rva = (textVa - imageBase) + (ulong)fileOffset; return true; }
            rva = 0; return false;
        }
        public void Dispose() { }
    }
}
