using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

public sealed class X86InstructionAndHelperTests
{
    private static List<Instruction> Decode32(params byte[] code)
    {
        var list = new List<Instruction>();
        var decoder = Decoder.Create(32, new ByteArrayCodeReader(code), 0x1000_0000);
        while (decoder.IP < 0x1000_0000UL + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return list;
    }

    private sealed class MiniX86Harness
    {
        public ModuleDefinition Module { get; }
        public CorLibTypeFactory CorLib => Module.CorLibTypeFactory;
        public CilMethodBody Body { get; } = new();
        public EmitContext Ctx { get; }
        public RegisterTracker Regs { get; }
        public StructSlotTable Slots { get; }
        public OperandReader Ops { get; }
        public OperandWriter Writer { get; }
        public ScalarIdioms Idioms { get; }
        public InstructionTranslators Translators { get; }
        public BranchTranslator Branch { get; }

        public MiniX86Harness()
        {
            Module = new ModuleDefinition("X86Test", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var dummyType = new TypeDefinition("Dummy", "Native", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public);
            var dummyMethod = new MethodDefinition("Noop",
                AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
                MethodSignature.CreateStatic(CorLib.Void));
            var intrinsics = new NativeIntrinsics
            {
                Type = dummyType,
                Asm = dummyMethod,
                Stmt = dummyMethod,
                CallNative = dummyMethod,
                Reinterpret = dummyMethod,
                AsRef = dummyMethod,
            };
            Ctx = new EmitContext(Body.Instructions, Module, intrinsics);
            Regs = new RegisterTracker(Body, CorLib);
            Slots = new StructSlotTable(Regs);
            Ops = new OperandReader(Regs, Slots, null!, null!, CorLib);
            Writer = new OperandWriter(Regs, Slots, null!);
            Idioms = new ScalarIdioms(Regs, Ops, Writer, CorLib, null!, null!);
            Translators = new InstructionTranslators(Regs, Ops, Writer, CorLib, Idioms);
            Branch = new BranchTranslator(Regs, Ops, Translators);
        }
    }

    [Fact]
    public void PushPop_TracksStackSlotValueOnWin64()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var h = new MiniX86Harness();
            var value = new ConstExpr(0x2A, ValueKind.I8);
            h.Regs.Set(Register.RCX, value);
            // push rcx; pop rdx
            Assert.True(h.Translators.Translate(h.Ctx, Decode64One(0x51)));
            Assert.Same(value, h.Regs.GetSlot(h.Regs.SlotKey(0)));
            Assert.True(h.Translators.Translate(h.Ctx, Decode64One(0x5A)));
            Assert.Same(value, h.Regs.Get(Register.RDX));
            Assert.Equal(0, h.Regs.RspDelta);
            // push rsp stores the pre-push rsp: untracked, never guessed.
            Assert.True(h.Translators.Translate(h.Ctx, Decode64One(0x54)));
            Assert.Null(h.Regs.GetSlot(h.Regs.SlotKey(0)));
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }

    [Fact]
    public void CrtMathDiscovery_MatchesWin32Ftol2_And_Win32Shift64()
    {
        // cmp dword ptr [1130F104h], 2; jl +8; sub esp, 4; fisttp dword ptr [esp], st; pop eax; ret
        var ftolInsns = Decode32(0x83, 0x3D, 0x04, 0xF1, 0x30, 0x11, 0x02, 0x7C, 0x08, 0x83, 0xEC, 0x04, 0xDB, 0x0C, 0x24, 0x58, 0xC3);
        Assert.True(CrtMathDiscovery.TryMatchWin32Ftol2(ftolInsns, out var ftolName));
        Assert.Equal("_ftol2", ftolName);

        // cmp cl, 40h; jae +15h; cmp cl, 20h; jae +6; shrd eax, edx, cl; shr edx, cl; ret; mov eax, edx; xor edx, edx; and cl, 1Fh; shr eax, cl; ret; xor eax, eax; xor edx, edx; ret
        var aullshrInsns = Decode32(
            0x80, 0xF9, 0x40, 0x73, 0x15, 0x80, 0xF9, 0x20, 0x73, 0x06,
            0x0F, 0xAD, 0xD0, 0xD3, 0xEA, 0xC3,
            0x8B, 0xC2, 0x33, 0xD2, 0x80, 0xE1, 0x1F, 0xD3, 0xE8, 0xC3,
            0x33, 0xC0, 0x33, 0xD2, 0xC3);
        Assert.True(CrtMathDiscovery.TryMatchWin32Shift64(aullshrInsns, out var shiftName));
        Assert.Equal("_aullshr", shiftName);

        // _allshl shape: cmp cl, 40h; cmp cl, 20h; shld edx, eax, cl; shl eax, cl; ret
        var allshlInsns = new[]
        {
            Instruction.Create(Code.Cmp_rm8_imm8, Register.CL, 0x40),
            Instruction.CreateBranch(Code.Jae_rel8_32, 0x1000_0020UL),
            Instruction.Create(Code.Cmp_rm8_imm8, Register.CL, 0x20),
            Instruction.CreateBranch(Code.Jae_rel8_32, 0x1000_0018UL),
            Instruction.Create(Code.Shld_rm32_r32_CL, Register.EDX, Register.EAX, Register.CL),
            Instruction.Create(Code.Shl_rm32_CL, Register.EAX, Register.CL),
            Instruction.Create(Code.Retnd),
            Instruction.Create(Code.Xor_r32_rm32, Register.EAX, Register.EAX),
        };
        Assert.True(CrtMathDiscovery.TryMatchWin32Shift64(allshlInsns, out var shlName));
        Assert.Equal("_allshl", shlName);
    }

    [Fact]
    public void CrtMath_EmitsWin32Ftol2_And_Shift64()
    {
        var h = new MiniX86Harness();
        h.Regs.Set(Register.ST0, new FloatExpr(12.75, single: false));
        var ftol = CrtMath.Build("_ftol2", h.Regs, h.CorLib);
        var conv = Assert.IsType<ConvExpr>(ftol);
        Assert.Equal(ValueKind.I4, conv.Kind);

        h.Regs.Set(Register.EAX, new ConstExpr(0x11223344, ValueKind.I4));
        h.Regs.Set(Register.EDX, new ConstExpr(0x55667788, ValueKind.I4));
        h.Regs.Set(Register.ECX, new ConstExpr(24, ValueKind.I4));
        Assert.True(CrtMath.TryEmitWin32Shift64("_aullshr", h.Ctx, h.Regs, h.CorLib));
        Assert.Contains(h.Body.Instructions, i => i.OpCode.Code == CilCode.Shr_Un);
        Assert.IsType<ConvExpr>(h.Regs.Get(Register.RAX));
        Assert.IsType<ConvExpr>(h.Regs.Get(Register.RDX));
    }

    [Fact]
    public void RuntimeHelperMap_ClassifiesWin32CastClass_CompareExchange_And_Chkstk()
    {
        // Win32 _chkstk: push ecx; lea ecx, [esp+4]; sub ecx, eax; sbb eax, eax; not eax; and ecx, eax;
        // mov eax, esp; and eax, 0FFFFF000h; cmp ecx, eax; jb +0Ah; mov eax, ecx; pop ecx; xchg esp, eax; mov eax, [eax]; mov [esp], eax; ret;
        // sub eax, 1000h; test [eax], eax; jmp ...
        var chkstk = Decode32(
            0x51, 0x8D, 0x4C, 0x24, 0x04, 0x2B, 0xC8, 0x1B, 0xC0, 0xF7, 0xD0, 0x23, 0xC8, 0x8B, 0xC4,
            0x25, 0x00, 0xF0, 0xFF, 0xFF, 0x3B, 0xC8, 0x72, 0x0A, 0x8B, 0xC1, 0x59, 0x94, 0x8B, 0x00,
            0x89, 0x04, 0x24, 0xC3, 0x2D, 0x00, 0x10, 0x00, 0x00, 0x85, 0x00, 0xEB, 0xE9);
        Assert.True(RuntimeHelperMap.ClassifyStackProbe(chkstk, out _));

        // Win32 CompareExchange (sub_103EB0)
        var cmpxchg = Decode32(
            0x55, 0x8B, 0xEC, 0x8B, 0x55, 0x0C, 0x8B, 0x4D, 0x08, 0x56, 0x8B, 0x75, 0x10, 0x8B, 0xC6,
            0xF0, 0x0F, 0xB1, 0x11, 0x3B, 0xC6, 0x0F, 0x45, 0xF0, 0x8B, 0xC6, 0x5E, 0x5D, 0xC3);
        Assert.True(RuntimeHelperMap.IsWin32CompareExchangeInstructions(cmpxchg));

        // Win32 CastClass (il2cpp_codegen_castclass_class)
        var castClass = Decode32(
            0x55, 0x8B, 0xEC,
            0x8B, 0x45, 0x08,                         // mov eax, [ebp+8]
            0x85, 0xC0,                               // test eax, eax
            0x75, 0x02,                               // jne +2
            0x5D, 0xC3,                               // pop ebp; ret
            0x56, 0x8B, 0x75, 0x0C,                   // push esi; mov esi, [ebp+0Ch]
            0x57, 0x8B, 0x38,                         // push edi; mov edi, [eax]
            0x8A, 0x8F, 0xB8, 0x00, 0x00, 0x00,       // mov cl, [edi+0B8h]
            0x3A, 0x8E, 0xB8, 0x00, 0x00, 0x00,       // cmp cl, [esi+0B8h]
            0x72, 0x12,                               // jb slow
            0x0F, 0xB6, 0x96, 0xB8, 0x00, 0x00, 0x00, // movzx edx, byte ptr [esi+0B8h]
            0x8B, 0x4F, 0x64,                         // mov ecx, [edi+64h]
            0x39, 0x74, 0x91, 0xFC,                   // cmp [ecx+edx*4-4], esi
            0x75, 0x03,                               // jne slow
            0x5F, 0x5E, 0x5D, 0xC3,                   // pop edi; pop esi; pop ebp; ret
            0xCC);                                    // int3
        Assert.True(RuntimeHelperMap.IsWin32CastClassInstructions(castClass));
    }

    [Fact]
    public void OperandReader_InternalCallCacheGlobal_BecomesMethodPointerMarker()
    {
        var mod = new ModuleDefinition("X86Test", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
        var ops = new OperandReader(regs, new StructSlotTable(regs), null!, null!, mod.CorLibTypeFactory)
        {
            InternalCallCache = new Dictionary<ulong, int> { [0x1234] = 42 },
        };
        var expr = ops.ReadGlobal(0x1234, MemorySize.UInt64);
        var marker = Assert.IsType<MarkerExpr>(expr);
        Assert.Equal(MarkerKind.MethodPointer, marker.Marker);
        Assert.Equal(42, marker.Index);
        Assert.Equal(MetadataUsageKind.MethodDef, marker.Usage?.Kind);
    }

    [Fact]
    public void OperandReader_SubRegisterOfValueTypeThis_IsPointerBitsNotStructValue()
    {
        var h = new MiniX86Harness();
        var structDef = new TypeDefinition("Test", "S",
            AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public
            | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed
            | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.BeforeFieldInit);
        var sig = new TypeDefOrRefSignature(structDef, isValueType: true);
        h.Regs.Set(Register.RCX, new AddressExpr(new ThisStructExpr(sig)));
        var ins = Decode32(0x8B, 0xC9)[0]; // mov ecx, ecx
        var value = h.Ops.Read(ins, 1);
        var conv = Assert.IsType<ConvExpr>(value);
        Assert.IsType<AddressExpr>(conv.Operand);
    }

    [Fact]
    public void InstructionTranslators_LiftsShrd_Shld_Btr_Bts_And_Adc()
    {
        var h = new MiniX86Harness();

        // 1. shrd ecx, eax, 18h
        h.Regs.Set(Register.ECX, new ConstExpr(unchecked((int)0xAA000000u), ValueKind.I4));
        h.Regs.Set(Register.EAX, new ConstExpr(0x00000055, ValueKind.I4));
        var shrd = Decode32(0x0F, 0xAC, 0xC1, 0x18)[0];
        Assert.True(h.Translators.Translate(h.Ctx, shrd));
        Assert.Equal(0x000055AA, Assert.IsType<ConstExpr>(h.Regs.Get(Register.ECX)).Value);

        // 2. shld edx, esi, 18h
        h.Regs.Set(Register.EDX, new ConstExpr(0, ValueKind.I4));
        h.Regs.Set(Register.ESI, new ConstExpr(0x12000000, ValueKind.I4));
        var shld = Decode32(0x0F, 0xA4, 0xF2, 0x18)[0];
        Assert.True(h.Translators.Translate(h.Ctx, shld));
        Assert.Equal(0x00120000, Assert.IsType<ConstExpr>(h.Regs.Get(Register.EDX)).Value);

        // 3. btr esi, eax (clear bit 2) & bts eax, edx (set bit 3)
        var esiVal = new NativeExpr("maskA", ValueKind.I4);
        h.Regs.Set(Register.ESI, esiVal);
        h.Regs.Set(Register.EAX, new ConstExpr(2, ValueKind.I4));
        var btr = Decode32(0x0F, 0xB3, 0xC6)[0];
        Assert.True(h.Translators.Translate(h.Ctx, btr));
        var btrRes = Assert.IsType<BinaryExpr>(h.Regs.Get(Register.ESI));
        Assert.Equal(CilCode.And, btrRes.Op.Code);
        Assert.Equal(~(1 << 2), Assert.IsType<ConstExpr>(btrRes.Right).Value);

        h.Regs.Set(Register.EAX, new NativeExpr("maskB", ValueKind.I4));
        h.Regs.Set(Register.EDX, new ConstExpr(3, ValueKind.I4));
        var bts = Decode32(0x0F, 0xAB, 0xD0)[0];
        Assert.True(h.Translators.Translate(h.Ctx, bts));
        var btsRes = Assert.IsType<BinaryExpr>(h.Regs.Get(Register.EAX));
        Assert.Equal(CilCode.Or, btsRes.Op.Code);
        Assert.Equal(1 << 3, Assert.IsType<ConstExpr>(btsRes.Right).Value);

        // 3b. btc eax, edx (toggle bit 2) -> xor with (1 << 2)
        h.Regs.Set(Register.EAX, new NativeExpr("maskC", ValueKind.I4));
        h.Regs.Set(Register.EDX, new ConstExpr(2, ValueKind.I4));
        var btc = Decode32(0x0F, 0xBB, 0xD0)[0];
        Assert.True(h.Translators.Translate(h.Ctx, btc));
        var btcRes = Assert.IsType<BinaryExpr>(h.Regs.Get(Register.EAX));
        Assert.Equal(CilCode.Xor, btcRes.Op.Code);
        Assert.Equal(1 << 2, Assert.IsType<ConstExpr>(btcRes.Right).Value);

        // 4. add eax, ecx; adc edx, esi -> carries via LtUn on (add, add.Left)
        var loLeft = new NativeExpr("lo", ValueKind.I4);
        var addIns = Decode32(0x03, 0xC1)[0];
        h.Regs.Set(Register.EAX, loLeft);
        h.Regs.Set(Register.ECX, new NativeExpr("loRight", ValueKind.I4));
        Assert.True(h.Translators.Translate(h.Ctx, addIns));
        h.Branch.NoteResult(Register.EAX);

        h.Regs.Set(Register.EDX, new NativeExpr("hi", ValueKind.I4));
        h.Regs.Set(Register.ESI, new ConstExpr(0, ValueKind.I4));
        var adcIns = Decode32(0x13, 0xD6)[0];
        Assert.True(h.Branch.EmitAdc(h.Ctx, adcIns, h.Writer));
        var adcOuter = Assert.IsType<BinaryExpr>(h.Regs.Get(Register.EDX));
        Assert.Equal(CilCode.Add, adcOuter.Op.Code);
        var carryCmp = Assert.IsType<CompareExpr>(adcOuter.Right);
        Assert.Equal(Condition.LtUn, carryCmp.Condition);
    }

    [Fact]
    public void ScalarIdioms_LiftsAndpsRegMask_ShufpsBroadcast_PsrldqVector_And_Unpckhpd()
    {
        var h = new MiniX86Harness();

        // 1. andps xmm0, xmm1 (xmm1 holds 0x7FFFFFFF mask) -> Math.Abs
        h.Regs.Set(Register.XMM0, new NativeExpr("fval", ValueKind.R4));
        h.Regs.Set(Register.XMM1, new VectorConstExpr([0x7FFFFFFFu, 0x7FFFFFFFu, 0x7FFFFFFFu, 0x7FFFFFFFu], h.CorLib.Single));
        var andps = Decode32(0x0F, 0x54, 0xC1)[0];
        Assert.True(h.Translators.Translate(h.Ctx, andps));
        var absCall = Assert.IsType<MathCallExpr>(h.Regs.Get(Register.XMM0));
        Assert.Equal("Abs", absCall.Name);

        // 2. shufps xmm0, xmm1, 0FFh (lane 3 broadcast from VectorConstExpr [1, 2, 3, 4])
        var v = new VectorConstExpr([
            (uint)BitConverter.SingleToInt32Bits(1f),
            (uint)BitConverter.SingleToInt32Bits(2f),
            (uint)BitConverter.SingleToInt32Bits(3f),
            (uint)BitConverter.SingleToInt32Bits(4f)], h.CorLib.Single);
        h.Regs.Set(Register.XMM0, v);
        h.Regs.Set(Register.XMM1, v);
        var shufps = Decode32(0x0F, 0xC6, 0xC1, 0xFF)[0];
        Assert.True(h.Translators.Translate(h.Ctx, shufps));
        var shufLane = Assert.IsType<FloatExpr>(h.Regs.Get(Register.XMM0));
        Assert.Equal(4.0, shufLane.Value);

        // 3. psrldq xmm0, 8 on VectorConstExpr -> shifts lanes 2 & 3 down
        h.Regs.Set(Register.XMM0, v);
        var psrldq = Decode32(0x66, 0x0F, 0x73, 0xD8, 0x08)[0];
        Assert.True(h.Translators.Translate(h.Ctx, psrldq));
        var shifted = Assert.IsType<VectorConstExpr>(h.Regs.Get(Register.XMM0));
        Assert.Equal(3.0, Assert.IsType<FloatExpr>(shifted.Lane(0)).Value);
        Assert.Equal(4.0, Assert.IsType<FloatExpr>(shifted.Lane(1)).Value);
        Assert.Equal(0.0, Assert.IsType<FloatExpr>(shifted.Lane(2)).Value);

        // 4. unpckhpd xmm1, xmm1 -> PackedFloatsExpr(lane2, lane3)
        h.Regs.Set(Register.XMM1, v);
        var unpckhpd = Decode32(0x66, 0x0F, 0x15, 0xC9)[0];
        Assert.True(h.Translators.Translate(h.Ctx, unpckhpd));
        var packed = Assert.IsType<PackedFloatsExpr>(h.Regs.Get(Register.XMM1));
        Assert.Equal(3.0, Assert.IsType<FloatExpr>(packed.Lane0).Value);
        Assert.Equal(4.0, Assert.IsType<FloatExpr>(packed.Lane1).Value);
    }

    private static Instruction Decode64One(params byte[] bytes) =>
        Decoder.Create(64, new ByteArrayCodeReader(bytes)).Decode();

    [Fact]
    public void Setcc_AfterDistinctRegisterTest_MapsToMaskedComparison()
    {
        // test ecx,edx; seta al  =>  AL = ((ecx & edx) != 0), not an opaque native capture.
        var h = new MiniX86Harness();
        var ecx = new LocalExpr(h.Regs.NewLocal(h.CorLib.Int32));
        var edx = new LocalExpr(h.Regs.NewLocal(h.CorLib.Int32));
        h.Regs.Set(Register.ECX, ecx);
        h.Regs.Set(Register.EDX, edx);
        Assert.True(h.Branch.Observe(Decode64One(0x85, 0xD1))); // test ecx,edx
        h.Branch.EmitSet(h.Ctx, Decode64One(0x0F, 0x97, 0xC0)); // seta al
        var captured = h.Regs.Get(Register.AL);
        var compare = Assert.IsType<CompareExpr>(captured);
        Assert.Equal(Condition.Ne, compare.Condition);
        var mask = Assert.IsType<BinaryExpr>(compare.Left);
        Assert.Equal(CilOpCodes.And, mask.Op);
        Assert.Equal(0, (compare.Right as ConstExpr)?.Value);

        // Complement: test ecx,edx; setbe al  =>  AL = ((ecx & edx) == 0).
        var h2 = new MiniX86Harness();
        h2.Regs.Set(Register.ECX, new LocalExpr(h2.Regs.NewLocal(h2.CorLib.Int32)));
        h2.Regs.Set(Register.EDX, new LocalExpr(h2.Regs.NewLocal(h2.CorLib.Int32)));
        Assert.True(h2.Branch.Observe(Decode64One(0x85, 0xD1)));
        h2.Branch.EmitSet(h2.Ctx, Decode64One(0x0F, 0x96, 0xC0)); // setbe al
        var beCompare = Assert.IsType<CompareExpr>(h2.Regs.Get(Register.AL));
        Assert.Equal(Condition.Eq, beCompare.Condition);
    }

    [Fact]
    public void Setcc_AfterSameRegisterTest_StaysZeroTest()
    {
        // test eax,eax; seta al => CF=0 and ZF=(eax==0), so seta is never set: the zero test folds
        // through the mapper (Eq/Ne on eax itself), never a masked comparison of eax with itself.
        var h = new MiniX86Harness();
        var eax = new LocalExpr(h.Regs.NewLocal(h.CorLib.Int32));
        h.Regs.Set(Register.EAX, eax);
        Assert.True(h.Branch.Observe(Decode64One(0x85, 0xC0))); // test eax,eax
        h.Branch.EmitSet(h.Ctx, Decode64One(0x0F, 0x94, 0xC0)); // sete al
        var captured = h.Regs.Get(Register.AL);
        var compare = Assert.IsType<CompareExpr>(captured);
        Assert.Equal(Condition.Eq, compare.Condition);
        Assert.Same(eax, compare.Left);
    }

    [Fact]
    public void ScalarIdioms_LiftsBswap32_ToExactByteSwap()
    {
        var h = new MiniX86Harness();
        h.Regs.Set(Register.EAX, new NativeExpr("x", ValueKind.I4));

        // bswap eax (0F C8)
        var bswap = Decode32(0x0F, 0xC8)[0];
        Assert.True(h.Translators.Translate(h.Ctx, bswap));

        var swapped = Assert.IsType<BinaryExpr>(h.Regs.Get(Register.EAX));
        Assert.Equal(CilOpCodes.Or, swapped.Op);
        // The swap is built by folding bytes from the bottom up, so the outermost Or's right
        // operand is the last-folded term: ((x >> 0) & 0xFF) << 24 — the low byte moved to the top.
        var topAnd = Assert.IsType<BinaryExpr>(Assert.IsType<BinaryExpr>(swapped.Right).Left);
        Assert.Equal(CilOpCodes.And, topAnd.Op);
        var topShift = Assert.IsType<BinaryExpr>(topAnd.Left);
        Assert.Equal(CilOpCodes.Shr_Un, topShift.Op);
        Assert.Equal(0L, Assert.IsType<ConstExpr>(topShift.Right).Value);
        Assert.Equal(0xFFL, Assert.IsType<ConstExpr>(topAnd.Right).Value);
    }

    [Fact]
    public void ScalarIdioms_LiftsBswap64_ConstantFolds()
    {
        var h = new MiniX86Harness();
        h.Regs.Set(Register.RAX, new ConstExpr(0x0102030405060708L, ValueKind.I8));

        // bswap rax (48 0F C8) — decoded as 32-bit here, so use the 64-bit decoder path.
        static Instruction Decode64(params byte[] code) =>
            Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000_0000).Decode();
        var bswap = Decode64(0x48, 0x0F, 0xC8);
        Assert.True(h.Translators.Translate(h.Ctx, bswap));

        var folded = Assert.IsType<ConstExpr>(h.Regs.Get(Register.RAX));
        Assert.Equal(unchecked((long)0x0807060504030201UL), folded.Value);
    }

    [Fact]
    public void ScalarIdioms_DeclinesBswap16BitRegister()
    {
        var h = new MiniX86Harness();
        h.Regs.Set(Register.AX, new NativeExpr("x", ValueKind.I4));

        // 66 0F C8 — bswap ax: still a register form, but a 16-bit `bswap` leaves the upper
        // bits of the register untouched in a way the managed value does not model, so the
        // idiom declines it and the instruction stays honest residue.
        var bswap16 = Decode32(0x66, 0x0F, 0xC8)[0];
        Assert.False(h.Idioms.TryTranslate(h.Ctx, bswap16));
    }

    [Fact]
    public void OperandReader_FloatMemoryKind_ExcludesIntegerConversionSources()
    {
        static Instruction Decode64(params byte[] bytes) =>
            Decoder.Create(64, new ByteArrayCodeReader(bytes)).Decode();

        // Integer-source conversions must NOT be classified as float/double memory reads.
        Assert.Null(OperandReader.FloatMemoryKind(Decode64(0xF3, 0x0F, 0x2A, 0x00))); // cvtsi2ss xmm0, dword ptr [rax]
        Assert.Null(OperandReader.FloatMemoryKind(Decode64(0xF2, 0x0F, 0x2A, 0x00))); // cvtsi2sd xmm0, dword ptr [rax]
        Assert.Null(OperandReader.FloatMemoryKind(Decode64(0x0F, 0x5B, 0x00)));       // cvtdq2ps xmm0, xmmword ptr [rax]

        // Float/double memory operands and float-source conversions keep R4 / R8 classification.
        Assert.Equal(ValueKind.R4, OperandReader.FloatMemoryKind(Decode64(0xF3, 0x0F, 0x58, 0x00))); // addss xmm0, dword ptr [rax]
        Assert.Equal(ValueKind.R8, OperandReader.FloatMemoryKind(Decode64(0xF2, 0x0F, 0x58, 0x00))); // addsd xmm0, qword ptr [rax]
        Assert.Equal(ValueKind.R4, OperandReader.FloatMemoryKind(Decode64(0xF3, 0x0F, 0x2D, 0x00))); // cvtss2si eax, dword ptr [rax]
        Assert.Equal(ValueKind.R8, OperandReader.FloatMemoryKind(Decode64(0xF2, 0x0F, 0x2D, 0x00))); // cvtsd2si eax, qword ptr [rax]
    }

    [Fact]
    public void EmitCmov_LiftsFloatOrderedAndUnorderedWithoutAsm()
    {
        var h = new MiniX86Harness();
        static Instruction Decode64(params byte[] bytes) =>
            Decoder.Create(64, new ByteArrayCodeReader(bytes)).Decode();

        h.Regs.Set(Register.XMM0, new FloatExpr(1.5, true));
        h.Regs.Set(Register.RAX, new ConstExpr(10, ValueKind.I8));
        h.Regs.Set(Register.RCX, new ConstExpr(20, ValueKind.I8));

        // ucomisd xmm0, xmm0
        h.Branch.Observe(Decode64(0x66, 0x0F, 0x2E, 0xC0));
        // cmovnp rax, rcx
        h.Branch.EmitCmov(h.Ctx, Decode64(0x48, 0x0F, 0x4B, 0xC1));

        var result = h.Regs.Get(Register.RAX);
        Assert.IsNotType<NativeExpr>(result);
        Assert.IsType<LocalExpr>(result);

        // Unresolved stack/NativeExpr operands must NOT be duplicated into `fa == fa`.
        h.Regs.Set(Register.XMM0, new NativeExpr("stack[0x10]"));
        h.Branch.Observe(Decode64(0x66, 0x0F, 0x2E, 0xC0));
        h.Branch.EmitCmov(h.Ctx, Decode64(0x48, 0x0F, 0x4B, 0xC1));
        Assert.IsType<NativeExpr>(h.Regs.Get(Register.RAX));
    }

    [Fact]
    public void InlineWriteBarrier_ElidesMsvcCardTableVariantB_KeepingFieldStore()
    {
        // MSVC incremental Boehm write barrier Variant B:
        //   cmp dword ptr [rip+...], 0   (elided)
        //   lea r15, [rip+...]           (kept)
        //   mov [rsi+0x50], rax          (kept)
        //   je join                      (elided)
        // setup: lea r8, [rsi+0x50]; shr r8, 12; and r8d, 0x1FFFFF; mov eax, r8d;
        //        shr rax, 6; and r8d, 63; lea rdx, [r15+rax*8]; prefetchw [rdx+0x462E0]
        // retry: mov rax, [rdx+0x462E0]; mov rcx, rax; bts rcx, r8; lock cmpxchg [rdx+0x462E0], rcx; jne retry
        // join:  xor eax, eax; ret
        byte[] code =
        [
            0x83, 0x3D, 0x00, 0x01, 0x00, 0x00, 0x00,       // cmp dword ptr [rip+0x100], 0
            0x4C, 0x8D, 0x3D, 0x00, 0x02, 0x00, 0x00,       // lea r15, [rip+0x200]
            0x48, 0x89, 0x46, 0x50,                         // mov [rsi+0x50], rax
            0x74, 0x3E,                                     // je +0x3E (join)
            0x4C, 0x8D, 0x46, 0x50,                         // lea r8, [rsi+0x50]
            0x49, 0xC1, 0xE8, 0x0C,                         // shr r8, 12
            0x41, 0x81, 0xE0, 0xFF, 0xFF, 0x1F, 0x00,       // and r8d, 0x1FFFFF
            0x41, 0x8B, 0xC0,                               // mov eax, r8d
            0x48, 0xC1, 0xE8, 0x06,                         // shr rax, 6
            0x41, 0x83, 0xE0, 0x3F,                         // and r8d, 63
            0x49, 0x8D, 0x14, 0xC7,                         // lea rdx, [r15+rax*8]
            0x0F, 0x0D, 0x8A, 0xE0, 0x62, 0x04, 0x00,       // prefetchw [rdx+0x462E0]
            0x48, 0x8B, 0x82, 0xE0, 0x62, 0x04, 0x00,       // mov rax, [rdx+0x462E0]
            0x48, 0x8B, 0xC8,                               // mov rcx, rax
            0x4C, 0x0F, 0xAB, 0xC1,                         // bts rcx, r8
            0xF0, 0x48, 0x0F, 0xB1, 0x8A, 0xE0, 0x62, 0x04, 0x00, // lock cmpxchg [rdx+0x462E0], rcx
            0x75, 0xE7,                                     // jne retry
            0x33, 0xC0,                                     // xor eax, eax
            0xC3,                                           // ret
        ];
        var insns = new List<Instruction>();
        var dec = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1800_1000);
        while (dec.IP < 0x1800_1000UL + (ulong)code.Length)
        {
            dec.Decode(out var ins);
            insns.Add(ins);
        }

        using var img = new FakeWritableBinaryImage(0x1800_0000, [new Il2CppStudio.Core.Binary.BinarySection(".data", 0x1000, 0x80000, 0, 0, false, true, true)]);
        var reader = new Il2CppStudio.Core.Binary.VirtualReader(img);
        var reg = Il2CppRegistration.CreateEmptyForTest(reader);
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(insns, reg, elideColdGuards: false);
            Assert.Equal(1, graph.ElidedGuards);
            Assert.Contains(0, graph.Elided);          // cmp
            Assert.Contains(1, graph.Elided);          // dead lea r15 elided after barrier
            Assert.DoesNotContain(2, graph.Elided);    // mov [rsi+0x50], rax
            Assert.Contains(3, graph.Elided);          // je
            Assert.Contains(insns.Count - 3, graph.Elided); // jne retry
            Assert.DoesNotContain(insns.Count - 2, graph.Elided); // xor eax, eax
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void InlineWriteBarrier_ElidesInterleavedTableBaseAndImmediateNullStore()
    {
        // Exact LauncherMain._Fade_d__24.MoveNext shape:
        //   cmp dword ptr [rip+0x100], 0          (elided)
        //   mov qword ptr [rbx+0x18], 0           (kept!)
        //   je join                               (elided)
        // setup: lea r8, [rbx+0x18]; shr r8, 12; lea r9, [rip+0x200]; and r8d, 0x1FFFFF;
        //        mov edx, r8d; shr rdx, 6; and r8d, 63; prefetchw [r9+rdx*8]
        // retry: mov rax, [r9+rdx*8]; mov rcx, rax; bts rcx, r8; lock cmpxchg [r9+rdx*8], rcx; jne retry
        // join:  xor eax, eax; ret
        byte[] code =
        [
            0x83, 0x3D, 0x00, 0x01, 0x00, 0x00, 0x00,       // cmp dword ptr [rip+0x100], 0
            0x48, 0xC7, 0x43, 0x18, 0x00, 0x00, 0x00, 0x00, // mov qword ptr [rbx+0x18], 0
            0x74, 0x39,                                     // je join (+0x39 -> offset 74)
            0x4C, 0x8D, 0x43, 0x18,                         // lea r8, [rbx+0x18]
            0x49, 0xC1, 0xE8, 0x0C,                         // shr r8, 12
            0x4C, 0x8D, 0x0D, 0x00, 0x02, 0x00, 0x00,       // lea r9, [rip+0x200]
            0x41, 0x81, 0xE0, 0xFF, 0xFF, 0x1F, 0x00,       // and r8d, 0x1FFFFF
            0x41, 0x8B, 0xD0,                               // mov edx, r8d
            0x48, 0xC1, 0xEA, 0x06,                         // shr rdx, 6
            0x41, 0x83, 0xE0, 0x3F,                         // and r8d, 63
            0x41, 0x0F, 0x0D, 0x0C, 0xD1,                   // prefetchw [r9+rdx*8]
            0x49, 0x8B, 0x04, 0xD1,                         // mov rax, [r9+rdx*8]
            0x48, 0x8B, 0xC8,                               // mov rcx, rax
            0x4C, 0x0F, 0xAB, 0xC1,                         // bts rcx, r8
            0xF0, 0x49, 0x0F, 0xB1, 0x0C, 0xD1,             // lock cmpxchg [r9+rdx*8], rcx
            0x75, 0xED,                                     // jne retry (-19 -> offset 53)
            0x33, 0xC0,                                     // xor eax, eax
            0xC3,                                           // ret
        ];
        var insns = new List<Instruction>();
        var dec = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1800_1000);
        while (dec.IP < 0x1800_1000UL + (ulong)code.Length)
        {
            dec.Decode(out var ins);
            insns.Add(ins);
        }

        using var img = new FakeWritableBinaryImage(0x1800_0000, [new Il2CppStudio.Core.Binary.BinarySection(".data", 0x1000, 0x80000, 0, 0, false, true, true)]);
        var reader = new Il2CppStudio.Core.Binary.VirtualReader(img);
        var reg = Il2CppRegistration.CreateEmptyForTest(reader);
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(insns, reg, elideColdGuards: false);
            Assert.Equal(1, graph.ElidedGuards);
            Assert.Contains(0, graph.Elided);          // cmp
            Assert.DoesNotContain(1, graph.Elided);    // mov qword ptr [rbx+0x18], 0
            Assert.Contains(2, graph.Elided);          // je
            Assert.Contains(insns.Count - 3, graph.Elided); // jne retry
            Assert.DoesNotContain(insns.Count - 2, graph.Elided); // xor eax, eax
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void RuntimeHelperAnchors_FollowsSysVStackCanaryThunk_AndRejectsMultiCall()
    {
        const ulong baseVa = 0x1000;
        const ulong thunkVa = 0x1000;
        const ulong implVa = 0x1080;
        var buf = new byte[0x100];
        // Thunk at 0x00 -> multiCall at 0x80: push rax; mov rax, fs:[28h]; mov [rsp], rax; call 0x1080; mov rax, fs:[28h]; cmp rax, [rsp]; jne +2; pop rax; ret; call 0x10C0
        byte[] thunk =
        [
            0x50,
            0x64, 0x48, 0x8B, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00,
            0x48, 0x89, 0x04, 0x24,
            0xE8, 0x6D, 0x00, 0x00, 0x00, // next=0x1013, target=0x1080
            0x64, 0x48, 0x8B, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00,
            0x48, 0x3B, 0x04, 0x24,
            0x75, 0x02,
            0x58,
            0xC3,
            0xE8, 0x97, 0x00, 0x00, 0x00, // next=0x1029, target=0x10C0
        ];
        thunk.CopyTo(buf, 0x00);
        // Thunk at 0x40 -> leaf at 0xC0: push rax; mov rax, fs:[28h]; mov [rsp], rax; call 0x10C0; mov rax, fs:[28h]; cmp rax, [rsp]; jne +2; pop rax; ret
        byte[] thunkToLeaf =
        [
            0x50,
            0x64, 0x48, 0x8B, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00,
            0x48, 0x89, 0x04, 0x24,
            0xE8, 0x6D, 0x00, 0x00, 0x00, // next=0x1053, target=0x10C0
            0x64, 0x48, 0x8B, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00,
            0x48, 0x3B, 0x04, 0x24,
            0x75, 0x02,
            0x58,
            0xC3,
        ];
        thunkToLeaf.CopyTo(buf, 0x40);
        // Non-thunk at 0x80: push rax; mov rax, fs:[28h]; mov [rsp], rax; call 0x10C0; call 0x10D0; ret
        byte[] multiCall =
        [
            0x50,
            0x64, 0x48, 0x8B, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00,
            0x48, 0x89, 0x04, 0x24,
            0xE8, 0x2D, 0x00, 0x00, 0x00, // next=0x1093, target=0x10C0
            0xE8, 0x38, 0x00, 0x00, 0x00, // next=0x1098, target=0x10D0
            0xC3,
        ];
        multiCall.CopyTo(buf, 0x80);
        // Leaf target at 0xC0: ret
        buf[0xC0] = 0xC3;

        using var img = new FakeReadableBinaryImage(baseVa, buf);
        var reader = new Il2CppStudio.Core.Binary.VirtualReader(img);
        // Thunk -> multiCall stops at multiCall (0x1080); thunk -> leaf resolves to leaf (0x10C0).
        Assert.Equal(0x1080UL, RuntimeHelperAnchors.ResolveImplementation(reader, thunkVa));
        Assert.Equal(0x10C0UL, RuntimeHelperAnchors.ResolveImplementation(reader, baseVa + 0x40));
        Assert.Equal(0x1080UL, RuntimeHelperAnchors.ResolveImplementation(reader, implVa));
    }

    [Fact]
    public void RuntimeHelperMap_IsSysVBoehmWriteBarrier_MatchesAndRejects()
    {
        const ulong baseVa = 0x1000;
        var buf = new byte[0x80];
        // Boehm barrier: cmp dword [rip+0x50], 0; je +24; mov rcx, rdi; shr rcx, 0Ch; shr rdi, 0Fh; and edi, 3FFF8h; lea rax, [rip+0x40]; mov edx, 1; shl rdx, cl; lock or [rdi+rax], rdx; ret
        byte[] barrier =
        [
            0x83, 0x3D, 0x50, 0x00, 0x00, 0x00, 0x00,
            0x74, 0x24,
            0x48, 0x89, 0xF9,
            0x48, 0xC1, 0xE9, 0x0C,
            0x48, 0xC1, 0xEF, 0x0F,
            0x81, 0xE7, 0xF8, 0xFF, 0x03, 0x00,
            0x48, 0x8D, 0x05, 0x40, 0x00, 0x00, 0x00,
            0xBA, 0x01, 0x00, 0x00, 0x00,
            0x48, 0xD3, 0xE2,
            0xF0, 0x48, 0x09, 0x14, 0x07,
            0xC3,
        ];
        barrier.CopyTo(buf, 0);
        // Same but with a call inside: must reject.
        var bad = (byte[])barrier.Clone();
        bad[9] = 0xE8; bad[10] = 0x00; bad[11] = 0x00; bad[12] = 0x00; bad[13] = 0x00;
        bad.CopyTo(buf, 0x40);

        static List<Instruction> Decode64(byte[] bytes, ulong startVa)
        {
            var dec = Decoder.Create(64, new ByteArrayCodeReader(bytes), startVa);
            var list = new List<Instruction>();
            while (dec.IP < startVa + (ulong)bytes.Length)
            {
                dec.Decode(out var ins);
                list.Add(ins);
            }
            return list;
        }
        Assert.True(RuntimeHelperMap.IsSysVBoehmWriteBarrierInstructions(Decode64(barrier, baseVa)));
        Assert.False(RuntimeHelperMap.IsSysVBoehmWriteBarrierInstructions(Decode64(bad, baseVa + 0x40)));

        // Unity 6000 Clang ChromeOS/SysV qword-indexed variant: shr edi, 0x12; and edi, 0x7FFF; lock or
        byte[] clang6000Barrier =
        [
            0x83, 0x3D, 0x00, 0x01, 0x00, 0x00, 0x00,             // cmp dword ptr [rip+0x100], 0
            0x74, 0x27,                                           // je +0x27
            0x89, 0xF9,                                           // mov ecx, edi
            0xC1, 0xE9, 0x0C,                                     // shr ecx, 0xC
            0x48, 0xC1, 0xEF, 0x12,                               // shr rdi, 0x12
            0x81, 0xE7, 0xFF, 0x7F, 0x00, 0x00,                   // and edi, 0x7FFF
            0x48, 0x8D, 0x05, 0x40, 0x00, 0x00, 0x00,             // lea rax, [rip+0x40]
            0xBA, 0x01, 0x00, 0x00, 0x00,                         // mov edx, 1
            0x48, 0xD3, 0xE2,                                     // shl rdx, cl
            0xF0, 0x48, 0x09, 0x94, 0xF8, 0xE0, 0x64, 0x04, 0x00, // lock or [rax+rdi*8+0x464E0], rdx
            0xC3,                                                 // ret
        ];
        Assert.True(RuntimeHelperMap.IsSysVBoehmWriteBarrierInstructions(Decode64(clang6000Barrier, baseVa)));
        var noLockOr = (byte[])clang6000Barrier.Clone();
        noLockOr[39] = 0x90; // strip lock prefix -> must reject
        Assert.False(RuntimeHelperMap.IsSysVBoehmWriteBarrierInstructions(Decode64(noLockOr, baseVa)));
    }

    [Fact]
    public void ScalarIdioms_LiftsBitCountInstructions()
    {
        var h = new MiniX86Harness();
        h.Regs.Set(Register.ECX, new NativeExpr("bits", ValueKind.I4));
        foreach (var (bytes, expected) in new[]
        {
            (new byte[] { 0xF3, 0x0F, 0xB8, 0xC1 }, "PopCount"),
            (new byte[] { 0xF3, 0x0F, 0xBD, 0xC1 }, "LeadingZeroCount"),
            (new byte[] { 0xF3, 0x0F, 0xBC, 0xC1 }, "TrailingZeroCount"),
        })
        {
            var ins = Decode32(bytes)[0];
            Assert.True(h.Translators.Translate(h.Ctx, ins));
            var call = Assert.IsType<BitOperationExpr>(h.Regs.Get(Register.EAX));
            Assert.Equal(expected, call.Name);
        }
    }

    [Fact]
    public void ScalarIdioms_LiftsRoundsd_Movsldup_Haddps_Addps_Mulps()
    {
        var h = new MiniX86Harness();

        // roundsd xmm0, xmm1, imm8 (0=Round, 1=Floor, 2=Ceiling, 3=Truncate)
        h.Regs.Set(Register.XMM1, new NativeExpr("dval", ValueKind.R8));
        foreach (var (imm, expected) in new[] { ((byte)0, "Round"), ((byte)1, "Floor"), ((byte)2, "Ceiling"), ((byte)3, "Truncate") })
        {
            var roundsd = Decode32(0x66, 0x0F, 0x3A, 0x0B, 0xC1, imm)[0];
            Assert.True(h.Translators.Translate(h.Ctx, roundsd));
            var call = Assert.IsType<MathCallExpr>(h.Regs.Get(Register.XMM0));
            Assert.Equal(expected, call.Name);
        }

        // movsldup xmm0, xmm1 on [1, 2, 3, 4] -> [1, 1, 3, 3]
        var v1 = new PackedFloat4Expr(new FloatExpr(1, true), new FloatExpr(2, true), new FloatExpr(3, true), new FloatExpr(4, true), h.CorLib.Single);
        var v2 = new PackedFloat4Expr(new FloatExpr(10, true), new FloatExpr(20, true), new FloatExpr(30, true), new FloatExpr(40, true), h.CorLib.Single);
        h.Regs.Set(Register.XMM1, v1);
        var movsldup = Decode32(0xF3, 0x0F, 0x12, 0xC1)[0];
        Assert.True(h.Translators.Translate(h.Ctx, movsldup));
        var duped = Assert.IsType<PackedFloat4Expr>(h.Regs.Get(Register.XMM0));
        Assert.Equal(1.0, Assert.IsType<FloatExpr>(duped.Lane0).Value);
        Assert.Equal(1.0, Assert.IsType<FloatExpr>(duped.Lane1).Value);
        Assert.Equal(3.0, Assert.IsType<FloatExpr>(duped.Lane2).Value);
        Assert.Equal(3.0, Assert.IsType<FloatExpr>(duped.Lane3).Value);

        // addps xmm0, xmm1 -> lane-wise Add
        h.Regs.Set(Register.XMM0, v1);
        h.Regs.Set(Register.XMM1, v2);
        var addps = Decode32(0x0F, 0x58, 0xC1)[0];
        Assert.True(h.Translators.Translate(h.Ctx, addps));
        var added = Assert.IsType<PackedFloat4Expr>(h.Regs.Get(Register.XMM0));
        Assert.Equal(CilOpCodes.Add, Assert.IsType<BinaryExpr>(added.Lane0).Op);
        Assert.Equal(CilOpCodes.Add, Assert.IsType<BinaryExpr>(added.Lane3).Op);

        // mulps xmm0, xmm1 -> lane-wise Mul
        h.Regs.Set(Register.XMM0, v1);
        h.Regs.Set(Register.XMM1, v2);
        var mulps = Decode32(0x0F, 0x59, 0xC1)[0];
        Assert.True(h.Translators.Translate(h.Ctx, mulps));
        var mulled = Assert.IsType<PackedFloat4Expr>(h.Regs.Get(Register.XMM0));
        Assert.Equal(CilOpCodes.Mul, Assert.IsType<BinaryExpr>(mulled.Lane1).Op);

        // haddps xmm0, xmm1 -> [a0+a1, a2+a3, b0+b1, b2+b3]
        h.Regs.Set(Register.XMM0, v1);
        h.Regs.Set(Register.XMM1, v2);
        var haddps = Decode32(0xF2, 0x0F, 0x7C, 0xC1)[0];
        Assert.True(h.Translators.Translate(h.Ctx, haddps));
        var hadded = Assert.IsType<PackedFloat4Expr>(h.Regs.Get(Register.XMM0));
        Assert.Equal(1.0, Assert.IsType<FloatExpr>(Assert.IsType<BinaryExpr>(hadded.Lane0).Left).Value);
        Assert.Equal(2.0, Assert.IsType<FloatExpr>(Assert.IsType<BinaryExpr>(hadded.Lane0).Right).Value);
        Assert.Equal(30.0, Assert.IsType<FloatExpr>(Assert.IsType<BinaryExpr>(hadded.Lane3).Left).Value);
        Assert.Equal(40.0, Assert.IsType<FloatExpr>(Assert.IsType<BinaryExpr>(hadded.Lane3).Right).Value);
    }

    [Fact]
    public void Arm32HelperClassifier_BoehmWriteBarrier_ThunkUnwrap_And_Negative()
    {
        var buf = new byte[0x200];
        const ulong baseVa = 0x10000;
        // At 0x00: b #0x10020 (thunk wrapping the write barrier)
        WriteU32(buf, 0x00, 0xEA000006); // b +0x20
        // At 0x20: Boehm card-marking barrier (ubfx r2, r0, #12, #5; lsr r0, r0, #17; ldrex r1, [r0]; strex r1, r3, [r0]; bx lr)
        WriteU32(buf, 0x20, 0xE7E42650); // ubfx r2, r0, #12, #5
        WriteU32(buf, 0x24, 0xE1A008A0); // lsr r0, r0, #17
        WriteU32(buf, 0x28, 0xE1901F9F); // ldrex r1, [r0]
        WriteU32(buf, 0x2C, 0xE1801F93); // strex r1, r3, [r0]
        WriteU32(buf, 0x30, 0xE12FFF1E); // bx lr
        // At 0x60: negative — missing strex -> must not classify as WriteBarrier
        WriteU32(buf, 0x60, 0xE7E42650); // ubfx r2, r0, #12, #5
        WriteU32(buf, 0x64, 0xE1A008A0); // lsr r0, r0, #17
        WriteU32(buf, 0x68, 0xE12FFF1E); // bx lr

        var img = new FakeReadableBinaryImage(baseVa, buf);
        var reader = new Il2CppStudio.Core.Binary.VirtualReader(img);
        var classifier = new Il2CppStudio.Core.Lifting.Arm32.Arm32HelperClassifier(reader, new Il2CppStudio.Core.Disassembly.Arm32Disassembler());

        Assert.Equal(Il2CppStudio.Core.Lifting.Arm32.Arm32HelperKind.WriteBarrier, classifier.Classify(baseVa));
        Assert.Equal(Il2CppStudio.Core.Lifting.Arm32.Arm32HelperKind.WriteBarrier, classifier.Classify(baseVa + 0x20));
        Assert.NotEqual(Il2CppStudio.Core.Lifting.Arm32.Arm32HelperKind.WriteBarrier, classifier.Classify(baseVa + 0x60));

        static void WriteU32(byte[] dst, int off, uint val) => System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(dst.AsSpan(off, 4), val);
    }

    [Fact]
    public void Arm64_IsCompactClassInitStub_PositiveAndNegative()
    {
        // Positive: ldr w8, [x0, #220 (0xDC)]; cbnz w8, +8; b +0x100; ret
        var pos = new byte[16];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(pos.AsSpan(0, 4), 0xB940DC08);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(pos.AsSpan(4, 4), 0x35000048);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(pos.AsSpan(8, 4), 0x14000040);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(pos.AsSpan(12, 4), 0xD65F03C0);
        Assert.True(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.IsCompactArm64ClassInitStub(pos));

        // Negative: unrelated offset 0x10
        var negOff = (byte[])pos.Clone();
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(negOff.AsSpan(0, 4), 0xB9401008);
        Assert.False(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.IsCompactArm64ClassInitStub(negOff));

        // Negative: ends in add instead of ret
        var negNoRet = (byte[])pos.Clone();
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(negNoRet.AsSpan(12, 4), 0x91000400);
        Assert.False(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.IsCompactArm64ClassInitStub(negNoRet));
    }

    [Theory]
    [InlineData(-1, 0, true)]
    [InlineData(0x107, 0x72, false)]
    [InlineData(0x108, 0x05, false)]
    [InlineData(0x10A, 0x89, false)]
    [InlineData(0x118, 0xC3, false)]
    [InlineData(0x20D, 0xC9, false)]
    [InlineData(0x250, 0x4F, false)]
    [InlineData(0x289, 0x0F, false)]
    [InlineData(0x29C, 0x22, false)]
    [InlineData(0x36F, 0x49, false)]
    public void Win64ByteArrayStoreRequiresExactChecksAndAnchoredException(int mutationOffset, byte mutationByte, bool matched)
    {
        const ulong imageBase = 0x140000000;
        var data = new byte[0x400];
        Write(0x100, "4883EC283B5118730A4488440A204883C428C3E800000000CC");
        Write(0x190, "4883EC28E800000000CC");
        Write(0x200, "4883EC28E800000000488BC833D2E800000000CC");
        Write(0x250, "496E6465784F75744F6652616E6765457863657074696F6E00");
        Write(0x270, "53797374656D00");
        Write(0x280, "40534883EC20488B0D000000004C8D0500000000488D1500000000E800000000488BC8E80000000033D2488BC8488BD8E800000000488BC34883C4205BC3");
        Write(0x31B, "C3");
        Write(0x32C, "C3");
        Write(0x33D, "C3");
        Write(0x34E, "E900000000");
        Write(0x360, "C3");
        Write(0x36C, "488B0500000000C3");
        Rel(0x114, 0x190);
        Rel(0x195, 0x200);
        Rel(0x205, 0x280);
        Rel(0x20F, 0x360);
        Rel(0x289, 0x390);
        Rel(0x290, 0x250);
        Rel(0x297, 0x270);
        Rel(0x29C, 0x31B);
        Rel(0x2A4, 0x32C);
        Rel(0x2B1, 0x33D);
        Rel(0x34F, 0x360);
        Rel(0x36F, 0x390);
        if (mutationOffset >= 0) data[mutationOffset] = mutationByte;
        using var image = new FakeReadableBinaryImage(imageBase, data);
        var exports = new Dictionary<ulong, string>
        {
            [imageBase + 0x31B] = "il2cpp_class_from_name",
            [imageBase + 0x32C] = "il2cpp_object_new",
            [imageBase + 0x33D] = "il2cpp_runtime_object_init_exception",
            [imageBase + 0x34E] = "il2cpp_raise_exception",
            [imageBase + 0x36C] = "il2cpp_get_corlib",
        };
        Assert.Equal(matched, RuntimeHelperMap.IsWin64ByteArrayStore(new VirtualReader(image), imageBase + 0x100, 0x18, 0x20, exports));

        void Write(int offset, string bytes) => Convert.FromHexString(bytes).CopyTo(data, offset);
        void Rel(int offset, int target) => System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(data.AsSpan(offset), target - offset - 4);
    }

    [Theory]
    [InlineData("bool", 0, true)]
    [InlineData("byte", 1, true)]
    [InlineData("byte-nonconst-i4", 0, true)]
    [InlineData("byte-nonconst-i8", 0, true)]
    [InlineData("unknown", 0, false)]
    [InlineData("wide", 0, false)]
    [InlineData("bool", -1, false)]
    [InlineData("bool-uncanonical", 0, false)]
    public void Win64ByteArrayStoreEmitsOnlyWithMatchingManagedOperands(string shape, int index, bool emitted)
    {
        var harness = new MiniX86Harness();
        var element = shape switch
        {
            "byte" or "byte-nonconst-i4" or "byte-nonconst-i8" => harness.CorLib.Byte,
            "wide" => harness.CorLib.Int32,
            _ => harness.CorLib.Boolean,
        };
        Expr array = shape == "unknown" ? new NativeExpr("array")
            : new LocalExpr(harness.Regs.NewLocal(new SzArrayTypeSignature(element)));
        var zero = new ConstExpr(0, ValueKind.I4);
        Expr indexExpr = shape switch
        {
            "byte-nonconst-i4" => new LocalExpr(harness.Regs.NewLocal(harness.CorLib.Int32)),
            "byte-nonconst-i8" => new LocalExpr(harness.Regs.NewLocal(harness.CorLib.Int64)),
            _ => new ConstExpr(index, ValueKind.I4),
        };
        Expr value = shape == "bool" ? new CompareExpr(Condition.Ne, zero, zero) : new ConstExpr(255, ValueKind.I4);
        Assert.Equal(emitted, RuntimeHelperEmitter.TryEmitByteArrayStore(harness.Ctx, array, indexExpr, value));
        Assert.Equal(emitted, harness.Body.Instructions.Any(instruction => instruction.OpCode == CilOpCodes.Stelem));
        if (!emitted) Assert.Empty(harness.Body.Instructions);
    }

    private sealed class FakeReadableBinaryImage(ulong imageBase, byte[] data) : Il2CppStudio.Core.Binary.IBinaryImage
    {
        public string Path => "fake.so";
        public Il2CppStudio.Core.Binary.BinaryFormat Format => Il2CppStudio.Core.Binary.BinaryFormat.Elf;
        public Il2CppStudio.Core.Binary.CpuArchitecture Architecture => Il2CppStudio.Core.Binary.CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<Il2CppStudio.Core.Binary.BinarySection> Sections { get; } =
            [new Il2CppStudio.Core.Binary.BinarySection(".text", 0, (ulong)data.Length, 0, (long)data.Length, true, true, false)];
        public ReadOnlyMemory<byte> Data => data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset)
        {
            if (rva < (ulong)data.Length) { fileOffset = (long)rva; return true; }
            fileOffset = 0; return false;
        }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva)
        {
            if (fileOffset >= 0 && fileOffset < data.Length) { rva = (ulong)fileOffset; return true; }
            rva = 0; return false;
        }
        public void Dispose() { }
    }

    private sealed class FakeWritableBinaryImage(ulong imageBase, IReadOnlyList<Il2CppStudio.Core.Binary.BinarySection> sections) : Il2CppStudio.Core.Binary.IBinaryImage
    {
        public string Path => "fake.dll";
        public Il2CppStudio.Core.Binary.BinaryFormat Format => Il2CppStudio.Core.Binary.BinaryFormat.PE;
        public Il2CppStudio.Core.Binary.CpuArchitecture Architecture => Il2CppStudio.Core.Binary.CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<Il2CppStudio.Core.Binary.BinarySection> Sections => sections;
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
