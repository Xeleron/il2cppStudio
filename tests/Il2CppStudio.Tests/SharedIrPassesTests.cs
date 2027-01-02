using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class SharedIrPassesTests
{
    // ArgumentLocations.Abi is thread-static and workspace loads set it per
    // platform; pin the ABI these tests assume so pooled threads cannot leak
    // another platform's ABI into them.
    public SharedIrPassesTests() => ArgumentLocations.Abi = NativeAbi.Win64;

    private static ModuleDefinition CreateScratchModule(out TypeReference vec2, out TypeReference vec3, out TypeReference quat)
    {
        var mod = new ModuleDefinition("TestMod", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var unityRef = new AssemblyReference("UnityEngine.CoreModule", new Version(0, 0, 0, 0));
        vec2 = new TypeReference(mod, unityRef, "UnityEngine", "Vector2");
        vec3 = new TypeReference(mod, unityRef, "UnityEngine", "Vector3");
        quat = new TypeReference(mod, unityRef, "UnityEngine", "Quaternion");
        return mod;
    }

    [Fact]
    public void PackedFloatHelpers_EmitsVectorCtors_ForVector2Vector3AndQuaternion()
    {
        var mod = CreateScratchModule(out var vec2, out var vec3, out var quat);
        var dummyType = new TypeDefinition("Dummy", "Native", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public);
        var dummyMethod = new MethodDefinition("Noop",
            AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Static,
            MethodSignature.CreateStatic(mod.CorLibTypeFactory.Void));
        var intrinsics = new NativeIntrinsics
        {
            Type = dummyType,
            Asm = dummyMethod,
            Stmt = dummyMethod,
            CallNative = dummyMethod,
            Reinterpret = dummyMethod,
            AsRef = dummyMethod,
        };

        var body2 = new CilMethodBody();
        var ctx2 = new EmitContext(body2.Instructions, mod, intrinsics);
        Assert.True(PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx2, vec2.ToTypeSignature(isValueType: true),
            [new FloatExpr(1f, true), new FloatExpr(2f, true)]));
        Assert.Equal(CilCode.Newobj, body2.Instructions[^1].OpCode.Code);

        var body3 = new CilMethodBody();
        var ctx3 = new EmitContext(body3.Instructions, mod, intrinsics);
        Assert.True(PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx3, vec3.ToTypeSignature(isValueType: true),
            [new FloatExpr(1f, true), new FloatExpr(2f, true), new FloatExpr(3f, true)]));
        Assert.Equal(CilCode.Newobj, body3.Instructions[^1].OpCode.Code);
        Assert.Equal(4, body3.Instructions.Count);

        var body4 = new CilMethodBody();
        var ctx4 = new EmitContext(body4.Instructions, mod, intrinsics);
        Assert.True(PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx4, quat.ToTypeSignature(isValueType: true),
            [new FloatExpr(0f, true), new FloatExpr(0f, true), new FloatExpr(0f, true), new FloatExpr(1f, true)]));
        Assert.Equal(CilCode.Newobj, body4.Instructions[^1].OpCode.Code);
        Assert.Equal(5, body4.Instructions.Count);
    }

    [Fact]
    public void PackedFloatHelpers_LoadsPackedFloatPairsAndQuads_FromStackSlots()
    {
        var mod = CreateScratchModule(out _, out _, out _);
        var single = mod.CorLibTypeFactory.Single;

        var slots = new Dictionary<long, Expr>
        {
            [0] = new FloatExpr(1.5f, true),
            [4] = new ConstExpr(BitConverter.SingleToInt32Bits(2.5f), ValueKind.I4),
            [8] = new FloatExpr(3.5f, true),
            [12] = new FloatExpr(4.5f, true),
        };

        var p2 = Assert.IsType<PackedFloatsExpr>(PackedFloatHelpers.TryLoadPackedFloatFromSlots(slots, 0, 8, single));
        Assert.Equal(ValueKind.R4, p2.Lane0.Kind);
        Assert.Equal(ValueKind.R4, p2.Lane1.Kind);

        var p4 = Assert.IsType<PackedFloat4Expr>(PackedFloatHelpers.TryLoadPackedFloatFromSlots(slots, 0, 16, single));
        Assert.Equal(ValueKind.R4, p4.Lane3.Kind);

        var halfPacked = new Dictionary<long, Expr>
        {
            [0] = new PackedFloatsExpr(new FloatExpr(1f, true), new FloatExpr(2f, true), single),
            [8] = new PackedFloatsExpr(new FloatExpr(3f, true), new FloatExpr(4f, true), single),
        };
        var combined = Assert.IsType<PackedFloat4Expr>(PackedFloatHelpers.TryLoadPackedFloatFromSlots(halfPacked, 0, 16, single));
        Assert.Equal(1d, Assert.IsType<FloatExpr>(combined.Lane0).Value);
        Assert.Equal(4d, Assert.IsType<FloatExpr>(combined.Lane3).Value);
    }

    [Fact]
    public void JoinPhiHelpers_ReconcilesTypesAndZeroBranchFacts()
    {
        var mod = CreateScratchModule(out _, out _, out _);
        var corlib = mod.CorLibTypeFactory;

        var strOrNull = JoinPhiHelpers.ChooseSlotPhiType([new StringExpr("hi", corlib.String), new ConstExpr(0, ValueKind.I8)], corlib, null);
        Assert.Equal(corlib.String.FullName, strOrNull?.FullName);

        var floatOrConst = JoinPhiHelpers.ChooseSlotPhiType([new FloatExpr(1f, true), new ConstExpr(0x3F800000, ValueKind.I4)], corlib, null);
        Assert.Equal(corlib.Single.FullName, floatOrConst?.FullName);

        var boolOrCmp = JoinPhiHelpers.ChooseSlotPhiType([new CompareExpr(Condition.Eq, new ConstExpr(1, ValueKind.I4), new ConstExpr(1, ValueKind.I4)), new ConstExpr(0, ValueKind.I4)], corlib, null);
        Assert.NotNull(boolOrCmp);

        var zRef = Assert.IsType<ConstExpr>(JoinPhiHelpers.ZeroBranchFact(new StringExpr("a", corlib.String), isZeroBranch: true));
        Assert.Equal(ValueKind.Ref, zRef.Kind);
        var zFloat = Assert.IsType<FloatExpr>(JoinPhiHelpers.ZeroBranchFact(new FloatExpr(2f, true), isZeroBranch: true));
        Assert.Equal(0d, zFloat.Value);
        Assert.Null(JoinPhiHelpers.ZeroBranchFact(new ConstExpr(5, ValueKind.I4), isZeroBranch: false));
    }

    [Theory]
    [InlineData(true, true)]
    [InlineData(true, false)]
    [InlineData(false, true)]
    public void SignExtendedSpillReadsTheIncomingLocalBeforeItIsOverwritten(bool aliasesDestination, bool overwriteFirst)
    {
        var module = CreateScratchModule(out _, out _, out _);
        var body = new CilMethodBody();
        var context = new EmitContext(body.Instructions, module, null!);
        var registers = new RegisterTracker(body, module.CorLibTypeFactory);
        var narrow = registers.SpillLocalFor(Register.RDI, module.CorLibTypeFactory.Int32);
        var wide = registers.SpillLocalFor(Register.R12, module.CorLibTypeFactory.Int64);
        var source = aliasesDestination ? narrow : registers.NewLocal(narrow.VariableType);
        var block = new NativeBlock();
        if (overwriteFirst)
            block.LiveOut.UnionWith([Register.RDI, Register.R12]);
        else
            block.LiveOut.UnionWith([Register.R12, Register.RDI]);

        registers.Set(Register.RDI, new ConstExpr(0, ValueKind.I4));
        registers.Set(Register.R12, new ConvExpr(new LocalExpr(source), wide.VariableType));
        registers.SpillLiveOut(context, block);

        var instructions = body.Instructions.ToList();
        var sourceRead = instructions.FindIndex(instruction => instruction.OpCode == CilOpCodes.Ldloc && instruction.Operand == source);
        var overwrite = instructions.FindIndex(instruction => instruction.OpCode == CilOpCodes.Stloc && instruction.Operand == narrow);
        Assert.True(sourceRead >= 0 && overwrite >= 0);
        if (aliasesDestination)
            Assert.True(sourceRead < overwrite);
        var wideStore = instructions.FindIndex(instruction => instruction.OpCode == CilOpCodes.Stloc && instruction.Operand == wide);
        Assert.True(wideStore >= 2);
        Assert.Equal(CilOpCodes.Conv_I8, instructions[wideStore - 1].OpCode);
        Assert.Equal(CilOpCodes.Ldloc, instructions[wideStore - 2].OpCode);
        // Acyclic topological spill ordering emits the reader (wideStore) before the writer (overwrite)
        // with no redundant snapshot local.
        Assert.Same(source, instructions[wideStore - 2].Operand);
    }

    [Fact]
    public void Win64StackJoin_PreservesScalarStoresOnBothPaths()
    {
        var module = CreateScratchModule(out _, out _, out _);
        var body = new CilMethodBody();
        var context = new EmitContext(body.Instructions, module, null!);
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var zero = new NativeBlock();
        var nonzero = new NativeBlock();
        var join = new NativeBlock();
        join.Predecessors.AddRange([zero, nonzero]);
        zero.Successors.Add(join);
        nonzero.Successors.Add(join);
        const long Slot = 0x10;
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var zeroAnchor = body.Instructions.Add(CilOpCodes.Nop);
            regs.SetSlot(Slot, new ConstExpr(0, ValueKind.I4));
            regs.SpillLiveOut(context, zero);
            var nonzeroAnchor = body.Instructions.Add(CilOpCodes.Nop);
            regs.SetSlot(Slot, new ConstExpr(7, ValueKind.I4));
            regs.SpillLiveOut(context, nonzero);

            regs.EnterBlock(join, isEntry: false);

            var merged = Assert.IsType<LocalExpr>(regs.GetSlot(Slot));
            Assert.Same(zeroAnchor, body.Instructions[0]);
            Assert.Equal(0, body.Instructions[1].Operand);
            Assert.Same(merged.Local, body.Instructions[2].Operand);
            Assert.Same(nonzeroAnchor, body.Instructions[3]);
            Assert.Equal(7, body.Instructions[4].Operand);
            Assert.Same(merged.Local, body.Instructions[5].Operand);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData("", "498BE9", "4C8B4008", "488BD5", 1)]
    [InlineData("", "0F1F00", "488B5008", "4C8B00", 0)]
    [InlineData("", "498BEA", "4C8B4008", "488BD5", -1)]
    [InlineData("574883EC20498BF8", "498BE9", "4C8B4808", "488BD5440FB6442450", 2)]
    [InlineData("574883EC20498BF8", "498BE9", "4C8B4808", "488BD5440FB6442448", -1)]
    // The fifth incoming argument may be forwarded at full width from its stack home.
    [InlineData("574883EC20498BF8", "498BE9", "4C8B4808", "488BD54C8B442450", 2)]
    [InlineData("574883EC20498BF8", "498BE9", "4C8B4808", "488BD54C8B442448", -1)]
    public void Win64InterfaceTail_RequiresForwardingFromTheIncomingArgumentLocations(
        string frame, string captureArgument, string loadMethodInfo, string bindArgument, int expectedArity)
    {
        var code = Convert.FromHexString(
            frame + captureArgument
            + "450FB7982E010000" // movzx r11d, word ptr [r8+12Eh]
            + "4D8B90B0000000"   // mov r10, [r8+0B0h]
            + "48C1E004"         // shl rax, 4
            + "480538010000"     // add rax, 138h
            + "E800000000"       // call slow lookup
            + loadMethodInfo
            + bindArgument
            + "488BCF"           // mov rcx, rdi
            + "48FF20");         // jmp [rax]
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Assert.Equal(expectedArity, RuntimeHelperMap.ProveInterfaceTailArity(instructions, 0x12E, 0x138));
    }

    [Fact]
    public void Win64InterfaceTail_ArityZeroWithSlowTailBeforeFastBlock()
    {
        // push rbx; sub rsp,20h; mov rbx,r8; xor eax,eax; movzx r8d,cx;
        // mov r11,[rbx]; movzx r9d,[r11+12Eh]; cmp ax,r9w; jae slow;
        // mov r10,[r11+0B0h]; loop: movzx ecx,ax; add rcx,rcx;
        // cmp [r10+rcx*8],rdx; je fast; inc ax; cmp ax,r9w; jb loop;
        // slow: mov rcx,rbx; call lookup; mov rcx,rbx; mov r8,[rax];
        // mov rdx,[rax+8]; add rsp,20h; pop rbx; jmp r8;
        // fast: movzx edx,ax; mov rcx,rbx; add rdx,rdx;
        // mov eax,[r10+rdx*8+8]; add eax,r8d; movsxd rax,eax; shl rax,4;
        // add rax,138h; add rax,r11; mov r8,[rax]; mov rdx,[rax+8];
        // add rsp,20h; pop rbx; jmp r8
        var code = Convert.FromHexString(
            "40534883EC20498BD833C0440FB7C14C8B1B450FB78B2E01000066413BC17325"
            + "4D8B93B00000000FB7C84803C9493914CA742366FFC066413BC172EB"
            + "488BCBE800000000488BCB4C8B00488B50084883C4205B49FFE0"
            + "0FB7D0488BCB4803D2418B44D2084103C0489848C1E004480538010000"
            + "4903C34C8B00488B50084883C4205B49FFE0");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Assert.Equal(0, RuntimeHelperMap.ProveInterfaceTailArity(instructions, 0x12E, 0x138));
    }

    [Theory]
    [InlineData("83C008", "41B808000000", 8)]   // add eax, 8 / mov r8d, 8 — baked-in slot
    [InlineData("FFC0", "41B801000000", 1)]     // inc eax / mov r8d, 1 — baked-in slot 1
    [InlineData("", "4533C0", 0)]               // no adjustment / xor r8d, r8d — baked-in slot 0
    [InlineData("", "41B801000000", -1)]        // fast/slow paths disagree
    [InlineData("83C008", "4533C0", -1)]        // fast/slow paths disagree
    [InlineData("83C008", "", -1)]              // no slow-path slot to cross-check
    [InlineData("0FB7C1", "4533C0", -1)]        // movzx eax, cx — dynamic slot declines
    [InlineData("03C7", "4533C0", -1)]          // add eax, edi — dynamic slot declines
    public void FixedIfaceSlot_ExtractsBakedInSlotOnly(string slotSetup, string slowSetup, int expectedSlot)
    {
        var code = Convert.FromHexString(
            "498BE9"
            + "450FB7982E010000" // movzx r11d, word ptr [r8+12Eh]
            + "4D8B90B0000000"   // mov r10, [r8+0B0h]
            + "418B44C808"       // mov eax, [r8+rcx*8+8] — interface offset
            + slotSetup
            + "48C1E004"         // shl rax, 4
            + "480538010000"     // add rax, 138h
            + slowSetup
            + "E800000000"       // call slow lookup
            + "4C8B4008"
            + "488BD5"
            + "488BCF"           // mov rcx, rdi
            + "48FF20");         // jmp [rax]
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Assert.Equal(expectedSlot, RuntimeHelperMap.ExtractFixedIfaceSlot(instructions, 0x12E));
    }

    [Theory]
    // mov rdx, [rip+1234h]; receiver captured from r8 — fixed interface.
    [InlineData("498BD8", "488B1534120000", "", 0x1244)]
    // Receiver captured from r9 instead of the incoming r8 declines.
    [InlineData("498BD9", "488B1534120000", "", 0)]
    // Interface arriving in a register instead of the baked-in global declines.
    [InlineData("498BD8", "488BD1", "", 0)]
    // The loaded interface overwritten before the table comparison declines.
    [InlineData("498BD8", "488B1534120000", "33D2", 0)]
    public void FixedInterface_ExtractsBakedInGlobalOnly(
        string captureReceiver, string loadInterface, string clobber, int expectedGlobal)
    {
        var code = Convert.FromHexString(
            "4053"               // push rbx
            + "4883EC20"         // sub rsp, 20h
            + captureReceiver    // mov rbx, r8 (or r9)
            + loadInterface      // mov rdx, [rip+1234h] (or mov rdx, rcx)
            + clobber
            + "450FB7932E010000" // movzx r10d, word ptr [r11+12Eh]
            + "4D8B83B0000000"   // mov r8, [r11+0B0h]
            + "493914C8"         // cmp [r8+rcx*8], rdx
            + "418B44C808"       // mov eax, [r8+rcx*8+8]
            + "48C1E004"         // shl rax, 4
            + "480538010000"     // add rax, 138h
            + "E800000000"       // call slow lookup
            + "4C8B00"           // mov r8, [rax]
            + "488B5008"         // mov rdx, [rax+8]
            + "488BCB"           // mov rcx, rbx
            + "4883C420"         // add rsp, 20h
            + "5B"               // pop rbx
            + "49FFE0");         // jmp r8
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Assert.Equal((ulong)expectedGlobal,
            RuntimeHelperMap.ExtractFixedInterfaceGlobal(instructions, 0x12E));
    }

    [Theory]
    [InlineData(5, true, 5)]
    [InlineData(0, true, 0)]
    [InlineData(-1, false, 0)]
    [InlineData(70000, false, 0)]
    public void ConstSlot_AcceptsPlainConstantsInSlotRange(int value, bool expectedOk, int expectedSlot)
    {
        Assert.Equal(expectedOk, CallDispatcher.TryConstSlot(new ConstExpr(value, ValueKind.I4), out var slot));
        Assert.Equal(expectedSlot, slot);
    }

    [Fact]
    public void ConstSlot_FoldsConstantAdditionFromLeaZeroBase()
    {
        var lea = new BinaryExpr(CilOpCodes.Add, new ConstExpr(0, ValueKind.I4), new ConstExpr(5, ValueKind.I4), ValueKind.I4);
        Assert.True(CallDispatcher.TryConstSlot(lea, out var slot));
        Assert.Equal(5, slot);

        var nested = new BinaryExpr(CilOpCodes.Add,
            new BinaryExpr(CilOpCodes.Add, new ConstExpr(0, ValueKind.I4), new ConstExpr(2, ValueKind.I4), ValueKind.I4),
            new ConstExpr(3, ValueKind.I4), ValueKind.I4);
        Assert.True(CallDispatcher.TryConstSlot(nested, out slot));
        Assert.Equal(5, slot);
    }

    [Fact]
    public void ConstSlot_RejectsNonAdditionOrNonConstantOperands()
    {
        foreach (var op in new[] { CilOpCodes.Sub, CilOpCodes.Mul })
        {
            var expr = new BinaryExpr(op, new ConstExpr(0, ValueKind.I4), new ConstExpr(5, ValueKind.I4), ValueKind.I4);
            Assert.False(CallDispatcher.TryConstSlot(expr, out _));
        }
        var withFloat = new BinaryExpr(CilOpCodes.Add, new ConstExpr(0, ValueKind.I4), new FloatExpr(1f, true), ValueKind.I4);
        Assert.False(CallDispatcher.TryConstSlot(withFloat, out _));
    }

    [Fact]
    public void InterfaceTailArgument_RequiresExactTypeOrUnambiguousLiteral()
    {
        var module = CreateScratchModule(out _, out _, out _);
        var factory = module.CorLibTypeFactory;
        var intLocal = new LocalExpr(new CilLocalVariable(factory.Int32));
        var longLocal = new LocalExpr(new CilLocalVariable(factory.Int64));
        var stringLocal = new LocalExpr(new CilLocalVariable(factory.String));

        Assert.True(CallDispatcher.InterfaceTailArgumentMatches(intLocal, factory.Int32));
        Assert.True(CallDispatcher.InterfaceTailArgumentMatches(stringLocal, factory.String));
        // A wider scalar in the shifted location is not the parameter value:
        // dispatch must decline rather than truncate it into the member call.
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(longLocal, factory.Int32));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(intLocal, factory.String));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(null, factory.Int32));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(new NativeExpr("native"), factory.Int32));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(
            new MarkerExpr(MarkerKind.TypeInfo, 0, "type"), factory.Object));
    }

    [Fact]
    public void InterfaceTailArgument_AcceptsOnlyUnambiguousLiterals()
    {
        var module = CreateScratchModule(out _, out _, out _);
        var factory = module.CorLibTypeFactory;

        Assert.True(CallDispatcher.InterfaceTailArgumentMatches(new ConstExpr(0, ValueKind.I8), factory.String));
        Assert.True(CallDispatcher.InterfaceTailArgumentMatches(new ConstExpr(1, ValueKind.I4), factory.Boolean));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(new ConstExpr(2, ValueKind.I4), factory.Boolean));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(new ConstExpr(1, ValueKind.I8), factory.String));
        Assert.False(CallDispatcher.InterfaceTailArgumentMatches(new ConstExpr(0, ValueKind.I4), factory.Int32));
    }

    [Theory]
    [InlineData("08", "08", true)]
    [InlineData("00", "08", false)]
    [InlineData("08", "00", false)]
    public void Win64InterfaceMethodInfo_RequiresTheMetadataFieldOnBothPaths(string slowField, string fastField, bool matches)
    {
        var code = Convert.FromHexString(
            "40574883EC204D8BD00FB7FA4C8BD94885C90F848600000048895C2430488B1933C9"
            + "440FB7832E01000066413BC873274C8B8BB0000000660F1F840000000000"
            + "0FB7D18BC24803C04D3914C1742766FFC166413BC872E9440FB7C7498BD2498BCBE801020304"
            + "488B5C2430488B40" + slowField + "4883C4205FC3"
            + "4803D20FB7C7410344D108489848C1E0044805380100004803C3488B5C2430488B40" + fastField
            + "4883C4205FC3E8F0E0D0C0CC");

        Assert.Equal(matches, RuntimeHelperMap.IsInterfaceMethodInfoLookup(code));
        Assert.False(RuntimeHelperMap.IsInterfaceMethodInfoLookup(code.AsSpan(0, code.Length - 1)));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Win64NullCheckGate_RequiresTestJeRetAndNoReturnTrap(bool trapNeverReturns)
    {
        // sub rsp,28h; test rcx,rcx; je trap; add rsp,28h; ret; trap: call noreturn; int3
        var code = Convert.FromHexString("4883EC28" + "4885C9" + "7405" + "4883C428" + "C3" + "E83DC92400" + "CC");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Assert.Equal(trapNeverReturns,
            RuntimeHelperMap.IsWin64NullCheckGateInstructions(instructions, _ => trapNeverReturns));
    }

    [Fact]
    public void Win64NullCheckGate_RejectsWrongTestRegisterAndReturningTrapShape()
    {
        // test rax,rax instead of rcx,rcx — a different gate, not this helper.
        var wrongReg = Convert.FromHexString("4883EC28" + "4885C0" + "7405" + "4883C428" + "C3" + "E83DC92400" + "CC");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(wrongReg), 0x1000);
        var wrong = new List<Instruction>();
        while (decoder.IP < (ulong)wrongReg.Length + 0x1000) { decoder.Decode(out var i); wrong.Add(i); }
        Assert.False(RuntimeHelperMap.IsWin64NullCheckGateInstructions(wrong, _ => true));

        // Conditional return whose failure path is a plain ret — not a trap.
        var returning = Convert.FromHexString("4885C9" + "7403" + "C3" + "4883C428" + "C3");
        decoder = Decoder.Create(64, new ByteArrayCodeReader(returning), 0x1000);
        var ret = new List<Instruction>();
        while (decoder.IP < (ulong)returning.Length + 0x1000) { decoder.Decode(out var i); ret.Add(i); }
        Assert.False(RuntimeHelperMap.IsWin64NullCheckGateInstructions(ret, _ => true));
    }

    [Fact]
    public void NullCheckEmission_ThrowsOnNullEvenWithoutFollowingDereference()
    {
        // sub_4180 sites may feed a following opaque call/store instead of a dereference, so the check
        // must be explicit: evaluate, dup, brtrue over ldnull;throw, pop. Declined shapes emit nothing.
        var module = new ModuleDefinition("NullCheckFixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        var local = new CilLocalVariable(module.CorLibTypeFactory.Object);
        Assert.True(RuntimeHelperEmitter.TryEmitNullCheck(ctx, new LocalExpr(local)));
        Assert.Equal(
            [CilOpCodes.Ldloc, CilOpCodes.Dup, CilOpCodes.Brtrue, CilOpCodes.Ldnull, CilOpCodes.Throw, CilOpCodes.Pop],
            body.Instructions.Select(i => i.OpCode).ToArray());

        var declinedBody = new CilMethodBody();
        var declinedCtx = new EmitContext(declinedBody.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        Assert.False(RuntimeHelperEmitter.TryEmitNullCheck(declinedCtx,
            new MarkerExpr(MarkerKind.Klass, 0, "TypeInfo")));
        Assert.False(RuntimeHelperEmitter.TryEmitNullCheck(declinedCtx, null));
        // I8 (reference through a Reinterpret<long> slot / opaque call result) declines to honest
        // residue rather than spilling `if (x == 0) throw null`; floats likewise decline.
        Assert.False(RuntimeHelperEmitter.TryEmitNullCheck(declinedCtx, new ConstExpr(1, ValueKind.I8)));
        Assert.False(RuntimeHelperEmitter.TryEmitNullCheck(declinedCtx, new FloatExpr(1.0, single: false)));
        Assert.Empty(declinedBody.Instructions);
    }

    [Theory]
    [InlineData("4883EC28" + "3B5118" + "730A" + "664489445120" + "4883C428" + "C3" + "E800000000" + "CC", true)]   // ushort store, scale 2
    [InlineData("4883EC28" + "3B5118" + "730A" + "4488440A20" + "4883C428" + "C3" + "E800000000" + "CC", true)]    // byte store, scale 1 (mov [rdx+rcx+0x20])
    [InlineData("4883EC28" + "3B5118" + "730A" + "4489449120" + "4883C428" + "C3" + "E800000000" + "CC", true)]    // int store, scale 4
    [InlineData("4883EC28" + "3B5118" + "730A" + "4C8944D120" + "4883C428" + "C3" + "E800000000" + "CC", true)]    // ref store, scale 8
    [InlineData("4883EC28" + "3B5118" + "730A" + "4883C428" + "C3" + "E800000000" + "CC", false)]                  // no store
    [InlineData("4883EC28" + "488944D120" + "4883C428" + "C3" + "CC", false)]                                        // no bounds cmp
    public void Win64ArrayElementStore_AcceptsAnyElementWidth(string hex, bool expected)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        Assert.Equal(expected, RuntimeHelperMap.IsWin64ArrayElementStoreInstructions(instructions, 0x18, 0x20));
    }

    [Theory]
    [InlineData("valid", false, true)]
    [InlineData("wrong-scale", false, false)]
    [InlineData("no-bounds", false, false)]
    [InlineData("valid", true, true)]
    [InlineData("valid-interleaved-wb", true, true)]
    [InlineData("wrong-val-reg", true, false)]
    public void Win64Array2DElement_MatchesExactShape(string shape, bool isStore, bool expected)
    {
        const ulong baseVa = 0x4000;
        var instructions = Assemble64(baseVa, a =>
        {
            var oob = a.CreateLabel();
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + 0x10]);
            if (shape != "no-bounds")
            {
                a.cmp(AssemblerRegisters.edx, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rax]);
                a.jae(oob);
            }
            a.mov(AssemblerRegisters.r10d, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rax + 0x10]);
            a.cmp(AssemblerRegisters.r8d, AssemblerRegisters.r10d);
            a.jae(oob);
            a.imul(AssemblerRegisters.r10d, AssemblerRegisters.edx);
            if (shape == "valid-interleaved-wb")
                a.cmp(AssemblerRegisters.__dword_ptr[0x5000], 0);
            a.add(AssemblerRegisters.r10d, AssemblerRegisters.r8d);
            var scale = shape == "wrong-scale" ? 4 : 8;
            if (!isStore)
                a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + AssemblerRegisters.r10 * scale + 0x20]);
            else
                a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + AssemblerRegisters.r10 * scale + 0x20],
                    shape == "wrong-val-reg" ? AssemblerRegisters.r8 : AssemblerRegisters.r9);
            a.ret();
            a.Label(ref oob);
            a.int3();
        });
        var actual = isStore
            ? RuntimeHelperMap.IsWin64Array2DElementStoreInstructions(instructions, 0x20)
            : RuntimeHelperMap.IsWin64Array2DElementLoadInstructions(instructions, 0x20);
        Assert.Equal(expected, actual);
    }

    [Theory]
    [InlineData("488B81B8000000" + "C3", 0xB8, true)]       // mov rax,[rcx+0xB8]; ret
    [InlineData("488B81B8000000" + "C3", 0x18, false)]      // wrong offset (array length)
    [InlineData("488B81B8000000" + "90" + "C3", 0xB8, false)] // nop between load and ret
    [InlineData("488B81B8000000" + "E800000000", 0xB8, false)] // tail call, not a ret
    public void StaticFieldsLoad_RequiresExactLoadAndRet(string hex, int offset, bool expected)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        Assert.Equal(expected, RuntimeHelperMap.IsStaticFieldsLoadInstructions(instructions, offset));
    }

    [Theory]
    [InlineData("8D0411" + "C3", true)]        // lea eax,[rcx+rdx]; ret
    [InlineData("8D441101" + "C3", false)]     // lea eax,[rcx+rdx+1] — non-zero displacement
    [InlineData("8D0408" + "C3", false)]       // lea eax,[rax+rcx]
    [InlineData("8D0411" + "90" + "C3", false)]
    public void CheckedAdd_RequiresExactLeaAndRet(string hex, bool expected)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        Assert.Equal(expected, RuntimeHelperMap.IsCheckedAddInstructions(instructions));
    }

    [Theory]
    // sub_2230: mov r9,rdx; movzx edx,cx; add rdx,rdx; mov rcx,r9; mov rax,[r9]; mov r8,[rax+rdx*8+138h]; mov rdx,[rax+rdx*8+140h]; jmp r8
    [InlineData("4C8BCA" + "0FB7D1" + "4803D2" + "498BC9" + "498B01" + "4C8B84D038010000" + "488B94D040010000" + "49FFE0", 0x138, true, -1)]
    // wrong vtable offset
    [InlineData("4C8BCA" + "0FB7D1" + "4803D2" + "498BC9" + "498B01" + "4C8B84D038010000" + "488B94D040010000" + "49FFE0", 0x130, false, -1)]
    // direct ret instead of the indirect tail jump
    [InlineData("4C8BCA" + "0FB7D1" + "4803D2" + "498BC9" + "498B01" + "4C8B84D038010000" + "488B94D040010000" + "C3", 0x138, false, -1)]
    // int3 alignment padding and a following function inside the window
    [InlineData("4C8BCA" + "0FB7D1" + "4803D2" + "498BC9" + "498B01" + "4C8B84D038010000" + "488B94D040010000" + "49FFE0" + "CCCCCC" + "488B02C3", 0x138, true, -1)]
    public void Win64VirtSlotTailCall_RequiresSlotArgThunkShape(string hex, int vtableOffset, bool expected, int expectedSlot)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        var ok = RuntimeHelperMap.IsWin64VirtSlotTailCallInstructions(instructions, vtableOffset, out var slotPos);
        Assert.Equal(expected, ok);
        Assert.Equal(expectedSlot, slotPos == 0 && ok ? -1 : slotPos);
    }

    [Theory]
    // sub_20DB0: mov rcx,rdx; mov rdx,[rdx]; mov rax,[rdx+218h]; mov rdx,[rdx+220h]; jmp rax → slot (0x218-0x138)/16 = 0xE0/16 = 14
    [InlineData("488BCA" + "488B12" + "488B8218020000" + "488B9220020000" + "48FFE0", 0x138, true, 14)]
    // sub_7BE0: disp 0x208 → slot (0x208-0x138)/16 = 13
    [InlineData("488BCA" + "488B12" + "488B8208020000" + "488B9210020000" + "48FFE0", 0x138, true, 13)]
    // misaligned displacement (not a vtable entry boundary)
    [InlineData("488BCA" + "488B12" + "488B821A020000" + "488B9222020000" + "48FFE0", 0x138, false, -1)]
    // second load displacement does not follow the first
    [InlineData("488BCA" + "488B12" + "488B8218020000" + "488B9224020000" + "48FFE0", 0x138, false, -1)]
    // ret instead of jmp rax
    [InlineData("488BCA" + "488B12" + "488B8218020000" + "488B9220020000" + "C3", 0x138, false, -1)]
    // int3 padding after the tail jump
    [InlineData("488BCA" + "488B12" + "488B8218020000" + "488B9220020000" + "48FFE0" + "CCCC", 0x138, true, 14)]
    public void Win64FixedSlotTailCall_RequiresExactThunkAndReportsSlot(string hex, int vtableOffset, bool expected, int expectedSlot)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        var ok = RuntimeHelperMap.IsWin64FixedSlotTailCallInstructions(instructions, vtableOffset, out var slot);
        Assert.Equal(expected, ok);
        Assert.Equal(expectedSlot, ok ? slot : -1);
    }

    [Theory]
    // push rbx; sub rsp,30h; mov r10,r8; mov rbx,rcx; movzx r8d,dx; lea rcx,[rsp+20h];
    // add r8,r8; mov rdx,r10; mov rax,[r10]; mov r9,[rax+r8*8+138h];
    // mov r8,[rax+r8*8+140h]; call r9; movups xmm0,[rax]; mov rax,rbx;
    // movups [rbx],xmm0; add rsp,30h; pop rbx; ret
    [InlineData("53" + "4883EC30" + "4D8BD0" + "488BD9" + "440FB7C2" + "488D4C2420"
        + "4D03C0" + "498BD2" + "498B02" + "4E8B8CC038010000" + "4E8B84C040010000"
        + "41FFD1" + "0F1000" + "488BC3" + "0F1103" + "4883C430" + "5B" + "C3", 0x138, true)]
    // slot read from cx (unshifted layout) declines
    [InlineData("53" + "4883EC30" + "4D8BD0" + "488BD9" + "440FB7C1" + "488D4C2420"
        + "4D03C0" + "498BD2" + "498B02" + "4E8B8CC038010000" + "4E8B84C040010000"
        + "41FFD1" + "0F1000" + "488BC3" + "0F1103" + "4883C430" + "5B" + "C3", 0x138, false)]
    // wrong vtable offset declines
    [InlineData("53" + "4883EC30" + "4D8BD0" + "488BD9" + "440FB7C2" + "488D4C2420"
        + "4D03C0" + "498BD2" + "498B02" + "4E8B8CC038010000" + "4E8B84C040010000"
        + "41FFD1" + "0F1000" + "488BC3" + "0F1103" + "4883C430" + "5B" + "C3", 0x130, false)]
    public void BufferFirstVirtInvoker_RequiresShiftedSlotAndResultCopy(string hex, int vtableOffset, bool expected)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        Assert.Equal(expected, RuntimeHelperMap.IsBufferFirstVirtInvokerInstructions(instructions, vtableOffset));
    }

    [Theory]
    // mov rdi,r9; xor eax,eax; mov r10,r8; movzx r9d,dx; mov rsi,rcx; mov rbx,[rdi];
    // movzx r11d,word ptr [rbx+12Eh]; cmp ax,r11w; jae slow; mov r8,[rbx+0B0h];
    // loop: movzx ecx,ax; add rcx,rcx; cmp [r8+rcx*8],r10; je fast; inc ax;
    // cmp ax,r11w; jb loop; slow: movzx r8d,r9w; mov rdx,r10; mov rcx,rdi; call lookup;
    // mov r9,[rax]; lea rcx,[rsp+20h]; mov r8,[rax+8]; mov rdx,rdi; call r9;
    // movups xmm0,[rax]; mov rax,rsi; movups [rsi],xmm0; add rsp,30h; pop rdi; ret;
    // fast: movzx edx,ax; add rdx,rdx; mov eax,[r8+rdx*8+8]; add eax,r9d; cdqe;
    // shl rax,4; add rax,138h; add rax,rbx; jmp slow-tail
    [InlineData("498BF9" + "33C0" + "4D8BD0" + "440FB7CA" + "488BF1" + "488B1F"
        + "440FB79B2E010000" + "66413BC3" + "7323" + "4C8B83B0000000"
        + "0FB7C8" + "4803C9" + "4D3914C8" + "7430" + "66FFC0" + "66413BC3" + "72EB"
        + "450FB7C1" + "498BD2" + "488BCF" + "E800000000" + "4C8B08" + "488D4C2420"
        + "4C8B4008" + "488BD7" + "41FFD1" + "0F1000" + "488BC6" + "0F1106"
        + "4883C430" + "5F" + "C3"
        + "0FB7D0" + "4803D2" + "418B44D008" + "4103C1" + "4898" + "48C1E004"
        + "480538010000" + "4803C3" + "EBB0", true)]
    // slot read from cx (unshifted layout) declines
    [InlineData("498BF9" + "33C0" + "4D8BD0" + "440FB7C9" + "488BF1" + "488B1F"
        + "440FB79B2E010000" + "66413BC3" + "7323" + "4C8B83B0000000"
        + "0FB7C8" + "4803C9" + "4D3914C8" + "7430" + "66FFC0" + "66413BC3" + "72EB"
        + "450FB7C1" + "498BD2" + "488BCF" + "E800000000" + "4C8B08" + "488D4C2420"
        + "4C8B4008" + "488BD7" + "41FFD1" + "0F1000" + "488BC6" + "0F1106"
        + "4883C430" + "5F" + "C3"
        + "0FB7D0" + "4803D2" + "418B44D008" + "4103C1" + "4898" + "48C1E004"
        + "480538010000" + "4803C3" + "EBB0", false)]
    public void BufferFirstIfaceInvoker_RequiresShiftedSlotAndResultCopy(string hex, bool expected)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length + 0x1000) { decoder.Decode(out var i); instructions.Add(i); }
        Assert.Equal(expected, RuntimeHelperMap.IsBufferFirstIfaceInvokerInstructions(instructions, 0x12E, 0x138));
    }

    [Fact]
    public void WordArithmeticSignChecksUseTheWordSignBit()
    {
        var result = new ConstExpr(0xFC00, ValueKind.I4);
        var flags = new FlagState(FlagSource.Result, result, null, ResultSignBit: 0x8000);

        var condition = Assert.IsType<CompareExpr>(ConditionMapper.Map(flags, ConditionCode.ns));
        var masked = Assert.IsType<BinaryExpr>(condition.Left);
        Assert.Equal(Condition.Eq, condition.Condition);
        Assert.Equal(CilOpCodes.And, masked.Op);
        Assert.Same(result, masked.Left);
        Assert.Equal(0x8000, Assert.IsType<ConstExpr>(masked.Right).Value);
    }

    [Fact]
    public void ByteTestSignChecksUseTheByteSignBit()
    {
        // `test al,al; js` after a zero-extended byte load is a bit-7 test on the
        // tracked integer, not `value < 0` (which would never hold).
        var value = new ConstExpr(0x80, ValueKind.I4);
        var flags = new FlagState(FlagSource.Test, value, value, ResultSignBit: 0x80);

        var condition = Assert.IsType<CompareExpr>(ConditionMapper.Map(flags, ConditionCode.s));
        var masked = Assert.IsType<BinaryExpr>(condition.Left);
        Assert.Equal(Condition.Ne, condition.Condition);
        Assert.Equal(CilOpCodes.And, masked.Op);
        Assert.Same(value, masked.Left);
        Assert.Equal(0x80, Assert.IsType<ConstExpr>(masked.Right).Value);

        var zero = Assert.IsType<CompareExpr>(ConditionMapper.Map(flags, ConditionCode.e));
        var zeroMasked = Assert.IsType<BinaryExpr>(zero.Left);
        Assert.Equal(0xFF, Assert.IsType<ConstExpr>(zeroMasked.Right).Value);
    }

    [Fact]
    public void Win64InternalCallResolverRequiresMoreThanTheStringLengthLoop()
    {
        var code = Convert.FromHexString(
            "48895C2408488974241848897C2420554154415541564157488D6C24C94881EC90000000"
            + "488BD933C00F57C00F11450F4889451F4889452749C7C0FFFFFFFF9049FFC04238040175F7"
            + "488BD3488D4D0FE8010203044C8D450F488D55D7E8111213144C8B3D21222324"
            + "4C8B6D27488B7D0F488B75E7807E19007550");

        Assert.True(RuntimeHelperMap.IsWin64InternalCallResolver(code));
        Assert.False(RuntimeHelperMap.IsWin64InternalCallResolver(code.AsSpan(0, 0x50)));
        code[0x76] = 0x90;
        Assert.False(RuntimeHelperMap.IsWin64InternalCallResolver(code));
    }

    [Fact]
    public void Win64MemZeroThunkRequiresTheZeroValueAndTheMemsetTarget()
    {
        var thunk = Convert.FromHexString("4C8BC233D2E9F6000000");
        var target = Convert.FromHexString("488BC14C8BC94C8D15010203040FB6D249BB01010101010101014C0FAFDA66490F6EC34983F80F");

        Assert.True(RuntimeHelperMap.IsWin64MemZeroThunk(thunk, target, 0x1000, 0x1100));
        Assert.False(RuntimeHelperMap.IsWin64MemZeroThunk(thunk, target, 0x1000, 0x1101));
        thunk[4] = 0xC9;
        Assert.False(RuntimeHelperMap.IsWin64MemZeroThunk(thunk, target, 0x1000, 0x1100));
    }

    [Fact]
    public void Win64MemZeroThunk_FollowsDirectAndTwoHopTargetsViaResolveImplementation()
    {
        const ulong imageBase = 0x180000000UL;
        var bytes = new byte[0x400];
        // Thunk at +0x100 -> direct jump to +0x180 (intermediate jmp stub) -> memset body at +0x200
        Convert.FromHexString("4C8BC233D2E976000000").CopyTo(bytes, 0x100);
        // Intermediate ILT jmp stub at +0x180 -> +0x200 (0x200 - (0x180 + 5) = 0x7B)
        Convert.FromHexString("E97B000000").CopyTo(bytes, 0x180);
        // Memset implementation at +0x200
        Convert.FromHexString("488BC14C8BC94C8D15010203040FB6D249BB01010101010101014C0FAFDA66490F6EC34983F80F")
            .CopyTo(bytes, 0x200);

        using var img = new TestCodeBinaryImage(imageBase, bytes);
        var reader = new VirtualReader(img);
        var impl = RuntimeHelperAnchors.ResolveImplementation(reader, imageBase + 0x100);
        Assert.Equal(imageBase + 0x200, impl);
        Assert.True(RuntimeHelperMap.IsWin64MemZeroThunk(reader, imageBase + 0x100, impl));
        Assert.False(RuntimeHelperMap.IsWin64MemZeroThunk(reader, imageBase + 0x100, imageBase + 0x180));
    }

    private sealed class TestCodeBinaryImage(ulong imageBase, byte[] data, bool withWritableData = false) : IBinaryImage
    {
        private readonly List<BinarySection> _sections =
        [
            new(".text", 0, (ulong)data.Length, 0, (uint)data.Length, IsExecutable: true, IsWritable: false, IsReadable: true),
            .. (withWritableData ? new[] { new BinarySection(".data", 0x100, 0x50000, 0, 0, IsExecutable: false, IsWritable: true, IsReadable: true) } : []),
        ];
        public string Path => "memzero.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections => _sections;
        public ReadOnlyMemory<byte> Data => data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(_sections, rva, out fileOffset);
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(_sections, fileOffset, out rva);
        public void Dispose() { }
    }

    [Theory]
    [InlineData("same-receiver", true, true)]
    [InlineData("different-receiver", false, false)]
    [InlineData("partial-overwrite", false, true)]
    [InlineData("truncated-spill", false, true)]
    [InlineData("missing-register", true, false)]
    [InlineData("unseen-predecessor", false, false)]
    public void DispatchMarkers_RequireAnExactSpillAndAgreementAtTheNativeJoin(string variant, bool slotProven, bool registerProven)
    {
        const ulong imageBase = 0x1000;
        var stores = variant == "truncated-spill" ? "4089442418EB0A4089542418" : "4889442418EB0A4889542418";
        var code = Convert.FromHexString("85C97407" + stores
            + (variant == "partial-overwrite" ? "C644241C00" : "0F1F440000") + "488B5C24184C89D1FFE3");
        using var img = new TestCodeBinaryImage(imageBase, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }

        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration);
            var module = new ModuleDefinition("DispatchFixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory) { RspDelta = 32 };
            var slots = new StructSlotTable(regs);
            var writer = new OperandWriter(regs, slots, null!);
            var reader = new OperandReader(regs, slots, null!, null!, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, null!);
            var receiver = regs.NewLocal(module.CorLibTypeFactory.Object);
            var changedReceiver = variant == "different-receiver" ? regs.NewLocal(receiver.VariableType) : receiver;
            var left = graph.Blocks.Single(block => block.Va == imageBase + 4);
            var right = graph.Blocks.Single(block => block.Va == imageBase + 11);
            var join = graph.Blocks.Single(block => block.Va == imageBase + 21);
            var usage = new MetadataUsage(0, MetadataUsageKind.TypeInfo, 6);
            var marker = new MarkerExpr(MarkerKind.VTableEntry, 2, "dispatch entry", new LocalExpr(receiver), usage);

            Assert.Equal(2, join.Predecessors.Count);
            writer.Write(ctx, instructions[left.Start], marker);
            regs.Set(Register.R10, marker);
            regs.SpillLiveOut(ctx, left);
            if (variant != "unseen-predecessor")
            {
                regs.EnterBlock(right, false);
                var other = new MarkerExpr(MarkerKind.VTableEntry, 2, "dispatch entry", new LocalExpr(changedReceiver), usage);
                writer.Write(ctx, instructions[right.Start], other);
                if (variant == "partial-overwrite")
                    writer.Write(ctx, instructions[right.Start + 1], new ConstExpr(0, ValueKind.I4));
                if (variant != "missing-register") regs.Set(Register.R10, other);
                regs.SpillLiveOut(ctx, right);
            }
            regs.EnterBlock(join, false);

            Assert.Equal(slotProven, reader.Read(instructions[join.Start], 1) is MarkerExpr);
            Assert.Equal(registerProven, regs.Get(Register.R10) is MarkerExpr);
            Assert.IsNotType<MarkerExpr>(reader.ReadStack(regs.SlotKey(24), 4));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData("backedge", true)]
    [InlineData("definition", false)]
    [InlineData("unknown-entry", false)]
    [InlineData("missing-register", false)]
    [InlineData("dynamic-marker", false)]
    public void EntryMethodInfo_RequiresProofAcrossAnUnliftedPredecessor(string path, bool preservesMarker)
    {
        var module = CreateScratchModule(out _, out _, out _);
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module, null!);
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var entry = new NativeBlock();
        var unseen = new NativeBlock();
        var join = new NativeBlock();
        const Register register = Register.R13;
        join.LiveIn.Add(register);
        entry.LiveOut.Add(register);
        join.Predecessors.AddRange([entry, unseen]);
        if (path != "unknown-entry") unseen.Predecessors.Add(join);
        if (path == "definition") unseen.Def.Add(register);
        if (path == "missing-register")
        {
            var otherEntry = new NativeBlock();
            join.Predecessors.Add(otherEntry);
            regs.SpillLiveOut(ctx, otherEntry);
        }

        var marker = new MarkerExpr(MarkerKind.MethodInfo, 1, "method") { IsEntryMethodInfo = path != "dynamic-marker" };
        regs.Set(register, marker);
        regs.SpillLiveOut(ctx, entry);
        regs.EnterBlock(join, false);

        Assert.Equal(preservesMarker, ReferenceEquals(regs.Get(register), marker));
    }

    [Theory]
    [InlineData("exact", true)]
    [InlineData("wrong-bit-mask", false)]
    [InlineData("non-image-base", false)]
    [InlineData("live-result", false)]
    [InlineData("live-flags", false)]
    [InlineData("non-runtime-data", false)]
    // Tail flag reload into the update register, consumed only by the next guard test.
    [InlineData("tail-reload-guard", true)]
    // Same reload from a different cell than the guard flag: not proven plumbing.
    [InlineData("tail-reload-wrong-flag", false)]
    // Reload destination consumed as a real value at the join.
    [InlineData("tail-reload-real-use", false)]
    // Bit register live into the join but read only by a guard test there.
    [InlineData("live-bit-guard-only", true)]
    // Bit register live into the join and consumed as a real value.
    [InlineData("live-bit-real-use", false)]
    // Guard store farther before the compare, interleaved address recomputes.
    [InlineData("guard-store-far", true)]
    // Same distance but the store base is overwritten before the guard.
    [InlineData("guard-store-far-clobbered", false)]
    // A call between guard store and flag compare may rewrite the field
    // through an alias: the store is no longer proven barriered, declines.
    [InlineData("guard-store-call", false)]
    [InlineData("guard-store-call-volatile", false)]
    // Guard store in the predecessor block, guard block holds only cmp/je.
    [InlineData("guard-store-predecessor", true)]
    public void BlockGraph_ElidesOnlyOwnedInlineCardMarking(string variant, bool elides)
    {
        const ulong imageBase = 0x1000;
        var tailReload = variant.StartsWith("tail-reload", StringComparison.Ordinal);
        var code = Convert.FromHexString(
            (variant == "non-image-base" ? "488D3DFAFFFFFF" : "488D3DF9FFFFFF")
            // Guard je skips the setup (and the tail reload, when present) to the join.
            + (variant == "guard-store-call-volatile" ? "48894110" : "48894310") + (variant switch
            {
                "guard-store-far" => "488D4B10488D4B10488D4B10" + "833DE200000000",
                "guard-store-far-clobbered" => "488BD90F1F4400000F1F4400006690" + "833DDF00000000",
                "guard-store-call" or "guard-store-call-volatile" => "E800000000" + "833DE900000000",
                "guard-store-predecessor" => "EB00" + "833DEC00000000",
                _ => "833DEE00000000",
            }) + (tailReload ? "7444" : "743E")
            + (variant == "guard-store-call-volatile" ? "4C8D4110" : "4C8D4310")
            + "49C1E80C4181E0FFFF1F00418BD048C1EA064183E0"
            + (variant == "wrong-bit-mask" ? "1F" : "3F")
            + "0F0D8CD70002000090488B84D700020000488BC84C0FABC1F0480FB18CD70002000075E5"
            + (variant switch
            {
                "live-result" => "488BC2C3",
                "live-flags" => "0F94C033C0C3",
                // mov ecx,[flag]; test ecx,ecx; je done; done: xor eax,eax; ret
                "tail-reload-guard" => "8B0DA800000085C9740033C0C3",
                "tail-reload-wrong-flag" => "8B0DA900000085C9740033C0C3",
                // mov ecx,[flag]; mov eax,ecx; ret
                "tail-reload-real-use" => "8B0DA800000089C8C3",
                // test r8d,r8d; je done; done: xor eax,eax; ret
                "live-bit-guard-only" => "4585C0740033C0C3",
                // mov eax,r8d; ret
                "live-bit-real-use" => "448BC0C3",
                _ => "33C0C3",
            }));
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }

        using var img = new TestCodeBinaryImage(imageBase, code, withWritableData: variant != "non-runtime-data");
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            Assert.DoesNotContain(1, graph.Elided);
            Assert.Equal(elides, graph.Elided.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg)));
            if (variant == "exact") Assert.Single(graph.Blocks);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(true, true)]   // void return: flag reload in RAX is dead at ret
    [InlineData(false, false)] // RAX return: the reload value is observable, declines
    public void BlockGraph_TailFlagReloadIntoRax_RequiresVoidReturn(bool voidReturn, bool elides)
    {
        const ulong imageBase = 0x1000;
        // lea rdi,[imageBase]; mov [rbx+10h],rax; cmp [flag],0; je join; setup;
        // retry loop; mov eax,[flag]; join: test eax,eax; je done; done: ret
        var code = Convert.FromHexString(
            "488D3DF9FFFFFF" + "48894310" + "833DEE00000000" + "7444"
            + "4C8D431049C1E80C4181E0FFFF1F00418BD048C1EA064183E03F"
            + "0F0D8CD70002000090488B84D700020000488BC84C0FABC1F0480FB18CD70002000075E5"
            + "8B05A8000000" + "85C07400" + "C3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var img = new TestCodeBinaryImage(imageBase, code, withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg,
                returnReg: voidReturn ? Register.None : Register.RAX);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(true, true)]   // off = (idx + 4) * 8 proven by its definition chain
    [InlineData(false, false)] // off = (idx + 5) * 8: not the element address, declines
    public void BlockGraph_ArrayElementBarrier_ByteOffsetGuardStore(bool exactOffset, bool elides)
    {
        const ulong imageBase = 0x1000;
        // lea rdi,[imageBase]; movsxd r15,ebp; add r15,4 (or 5); shl r15,3;
        // mov [r15+rbx],r14; cmp [flag],0; je join;
        // movsxd r8,ebp; add r8,4; lea r8,[rbx+r8*8]; shr/and/mov/shr/and;
        // prefetchw; retry loop; join: xor eax,eax; ret
        var code = Convert.FromHexString(
            "488D3DF9FFFFFF" + "4C63FD" + (exactOffset ? "4983C704" : "4983C705") + "49C1E703"
            + "4D89341F" + "833DE300000000" + "7445"
            + "4C63C5" + "4983C004" + "4E8D04C3" + "49C1E80C4181E0FFFF1F00418BD048C1EA064183E03F"
            + "0F0D8CD70002000090488B84D700020000488BC84C0FABC1F0480FB18CD70002000075E5"
            + "33C0C3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var img = new TestCodeBinaryImage(imageBase, code, withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            Assert.DoesNotContain(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Movsxd), graph.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void BlockGraph_OutOfLineJeMetadataAndClassInitGuards_KeepHotBodyAndPruneColdStub()
    {
        // SysV x64 layout mirroring GCC/Clang out-of-line cold guards:
        var code = new List<byte>();
        const ulong baseVa = 0x1000UL;
        // 0: cmp byte [0x1100], 0 (7 bytes at 0x1000..0x1007 -> rip_next=0x1007, disp=0xF9)
        code.AddRange([0x80, 0x3D, 0xF9, 0x00, 0x00, 0x00, 0x00]);
        // 1: je 0x1019 (+0x10 bytes from 0x1009 -> 0x1019)
        code.AddRange([0x74, 0x10]);
        // 2: cmp dword [rdi+0E0h], 0 (7 bytes at 0x1009..0x1010)
        code.AddRange([0x83, 0xBF, 0xE0, 0x00, 0x00, 0x00, 0x00]);
        // 3: je 0x1027 (+0x15 bytes from 0x1012 -> 0x1027)
        code.AddRange([0x74, 0x15]);
        // 4: call 0x1080 (+0x69 bytes from 0x1017 -> 0x1080) — HOT BODY
        code.AddRange([0xE8, 0x69, 0x00, 0x00, 0x00]);
        // 5: jmp 0x102E (+0x15 from 0x1019 -> 0x102E)
        code.AddRange([0xEB, 0x15]);
        // 0x1019: cold metadata init -> call 0x1090 (+0x72 from 0x101E), mov byte [0x1100], 1 (rip_next=0x1025, disp=0xDB), jmp 0x1009 (-0x1E = E2)
        code.AddRange([0xE8, 0x72, 0x00, 0x00, 0x00]);
        code.AddRange([0xC6, 0x05, 0xDB, 0x00, 0x00, 0x00, 0x01]);
        code.AddRange([0xEB, 0xE2]);
        // 0x1027: cold class init -> call 0x1098 (+0x6C from 0x102C), jmp 0x1012 (-0x1C = E4)
        code.AddRange([0xE8, 0x6C, 0x00, 0x00, 0x00]);
        code.AddRange([0xEB, 0xE4]);
        // 0x102E: ret
        code.Add(0xC3);

        var buf = new byte[0x200];
        code.CopyTo(buf, 0);
        using var img = new TestCodeBinaryImage(baseVa, buf);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));

        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code.ToArray()), baseVa);
        var instructions = new List<Instruction>();
        while (decoder.IP < baseVa + (ulong)code.Count)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }

        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.SysV;
        try
        {
            var graph = new BlockGraph(instructions, reg, va => va is 0x1090UL or 0x1098UL ? RuntimeHelperKind.ClassInit : RuntimeHelperKind.Unknown);

            Assert.Equal(2, graph.ElidedGuards);
            // Hot call at 0x1012 MUST NOT be elided
            var hotCallIdx = instructions.FindIndex(ins => ins.IP == 0x1012UL);
            Assert.DoesNotContain(hotCallIdx, graph.Elided);
            // Unreachable cold stub block at 0x1019 must be marked padding with no successors
            var coldBlock = graph.BlockAt(0x1019UL);
            Assert.NotNull(coldBlock);
            Assert.True(coldBlock!.IsPadding);
            Assert.Empty(coldBlock.Successors);
            var retBlock = graph.BlockAt(0x102EUL);
            Assert.NotNull(retBlock);
            Assert.DoesNotContain(coldBlock, retBlock!.Predecessors);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_IndirectCallMergedWithTrapStub_IsNotMarkedTrap()
    {
        // load callback; test; jne invoke; jmp done;
        // invoke: setup; call [rax+18h]; mov ecx,1; call ThrowHelper; int3; done: ret
        // The trailing trap stub merges into the invoke block; the indirect
        // call is real work and must not be elided as trap plumbing.
        var code = Convert.FromHexString(
            "488B4110" + "4885C0" + "7502" + "EB12"
            + "488B4820" + "FF5018" + "B901000000" + "E874000000" + "CC" + "C3");
        const ulong baseVa = 0x1000UL;
        var buf = new byte[0x200];
        code.CopyTo(buf, 0);
        using var img = new TestCodeBinaryImage(baseVa, buf);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), baseVa);
        var instructions = new List<Instruction>();
        while (decoder.IP < baseVa + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg,
                va => va == 0x1090UL ? RuntimeHelperKind.ThrowHelper : RuntimeHelperKind.Unknown);
            var invokeBlock = graph.BlockAt(0x100BUL);
            Assert.NotNull(invokeBlock);
            Assert.False(invokeBlock!.IsTrap);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win64InterfaceInvokeDataLookup_ReturnsTheRecord()
    {
        var code = Convert.FromHexString(
            "48895C240848896C24104889742418574883EC20488B39488BD9488BCF410FB7F0488BEAE801020304"
            + "4885C07536F6873601000010744248394310743C440FB7C6488BD5488BCBE811121314"
            + "488BD84885C07425488B4808488B4920E821222324"
            + "488BC3488B5C2430488B6C2438488B7424404883C4205FC3440FB7C6488BD5488BCFE831323334CC");

        Assert.True(RuntimeHelperMap.IsInterfaceInvokeDataLookup(code));
        Assert.False(RuntimeHelperMap.IsInterfaceInvokeDataLookup(code.AsSpan(0, code.Length - 1)));
        code[0x63] = 0x03; // mov rax, [rbx] would return the code pointer instead of the record
        Assert.False(RuntimeHelperMap.IsInterfaceInvokeDataLookup(code));
    }

    [Theory]
    [InlineData("488BD0488B02488B5208488BCBFFD0", 0, true)] // move record, load code and metadata, call register
    [InlineData("4C8B4008488BD6488BCBFF10", 1, true)] // call [rax], metadata follows one argument
    [InlineData("4C8B4008488BD6488BCBFF10", 0, false)] // metadata is in the wrong argument
    [InlineData("488BD0488B4208488B5208488BCBFFD0", 0, false)] // branch through metadata instead of code
    [InlineData("488BD0488B02488B5108488BCBFFD0", 0, false)] // metadata from a different base
    [InlineData("488910488B5008488BCBFF10", 0, false)] // intervening memory store
    [InlineData("488BD8488B5008488BCFFF13", 0, false)] // leaves the record in a nonvolatile register
    public void Win64InterfaceInvokePair_ProvesBothFieldsAndTheirConsumers(string hex, int arity, bool matches)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[3];
        var call = InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, arity, false, sources, out _);
        Assert.Equal(matches ? instructions.Count - 1 : -1, call);
        if (matches)
        {
            Assert.Equal(Register.RBX, sources[0].SavedRegister);
            if (arity == 1) Assert.Equal(Register.RSI, sources[1].SavedRegister);
            Assert.Equal(-1, InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, call, arity, false, sources, out _));
        }
    }

    [Theory]
    [InlineData("4C8B08488D4DB74C8B4008488BD341FFD1", 0, Register.RBP, -0x49)]
    [InlineData("4C8B10488D4C24304C8B48084C8BC6488BD341FFD2", 1, Register.RSP, 0x30)]
    [InlineData("4C8B08488D4C8DB74C8B4008488BD341FFD1", 0, Register.None, 0)]
    [InlineData("4C8B08488D4DB7488B5008488BCB41FFD1", 0, Register.None, 0)]
    [InlineData("4C8B10488D4C24304C8B48084C8BC6488BD341FFD2", 2, Register.None, 0)]
    public void Win64InterfaceInvokePair_ProvesTheStackReturnBuffer(string hex, int arity, Register @base, long displacement)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[3];
        var call = InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, arity, true, sources, out var buffer);
        if (@base == Register.None)
        {
            Assert.Equal(-1, call);
            Assert.Null(buffer);
            return;
        }

        Assert.Equal(instructions.Count - 1, call);
        Assert.Equal(new InterfaceInvokePair.StackAddress(@base, displacement), buffer);
        Assert.Equal(Register.RBX, sources[0].SavedRegister);
        if (arity == 1) Assert.Equal(Register.RSI, sources[1].SavedRegister);
    }

    [Theory]
    [InlineData("41B001", 1, 1)] // mov r8b, 1
    [InlineData("41B8FFFFFFFF", 4, uint.MaxValue)] // mov r8d, -1
    [InlineData("41B201", 0, 0)] // mov r10b, 1 overwrites part of the call target
    [InlineData("B501", 0, 0)] // mov ch, 1 is not a low-byte write
    public void Win64InterfaceInvokePair_KeepsTheWidthOfLiteralArguments(string instruction, int width, uint bits)
    {
        var code = Convert.FromHexString("4C8B104C8B4808" + instruction + "488BD7488BCB41FFD2");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }

        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[3];
        var call = InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, 2, false, sources, out _);
        Assert.Equal(width == 0 ? -1 : instructions.Count - 1, call);
        if (width > 0)
        {
            Assert.Equal(Register.RBX, sources[0].SavedRegister);
            Assert.Equal(Register.RDI, sources[1].SavedRegister);
            Assert.Equal(new InterfaceInvokePair.ArgumentSource(Register.None, bits, width), sources[2]);
        }
    }

    private static List<Instruction> DecodeWin64(string hex)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }
        return instructions;
    }

    [Theory]
    [InlineData("0F28DE", true)] // move the saved xmm6 into the argument register xmm3
    [InlineData("0F28FE", false)] // xmm7 is not volatile
    [InlineData("90", false)] // the float argument is left unproven
    public void Win64InterfaceInvokePair_ValidatesFloatArgumentsInVolatileXmm(string floatMove, bool matches)
    {
        // record -> rdx; method pointer -> rax; metadata stacked at [rsp+20];
        // rcx <- rbx, rdx <- rsi, r8 <- rdi, float xmm3 <- xmm6.
        var instructions = DecodeWin64(
            "488BD0488B02488B52084889542420488BCB488BD64C8BC7" + floatMove + "FFD0");
        bool[] parameterIsFloat = [false, false, true];
        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[4];
        var call = InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count,
            3, false, parameterIsFloat, sources, out _);
        Assert.Equal(matches ? instructions.Count - 1 : -1, call);
        if (!matches) return;
        Assert.Equal(Register.RBX, sources[0].SavedRegister);
        Assert.Equal(Register.RSI, sources[1].SavedRegister);
        Assert.Equal(Register.RDI, sources[2].SavedRegister);
        Assert.Equal(Register.XMM6, sources[3].SavedRegister);
    }

    [Theory]
    [InlineData("0F28D6", true)] // movaps xmm2, xmm6
    [InlineData("0F28FE", false)] // writes xmm7 instead, leaving xmm2 unproven
    public void Win64InterfaceInvokePair_ValidatesFloatArgumentWithReturnBuffer(string floatMove, bool matches)
    {
        // record method pointer -> r10; rcx receives the stack return buffer; r9 gets method info;
        // rdx <- rbx receiver; xmm2 <- xmm6 float argument.
        var instructions = DecodeWin64("4C8B10488D4C24304C8B4808488BD3" + floatMove + "41FFD2");
        bool[] parameterIsFloat = [true];
        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[2];
        var call = InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count,
            1, true, parameterIsFloat, sources, out var buffer);
        Assert.Equal(matches ? instructions.Count - 1 : -1, call);
        if (!matches) return;
        Assert.Equal(new InterfaceInvokePair.StackAddress(Register.RSP, 0x30), buffer);
        Assert.Equal(Register.RBX, sources[0].SavedRegister);
        Assert.Equal(Register.XMM6, sources[1].SavedRegister);
    }

    [Fact]
    public void Win64InterfaceInvokePair_RejectsElidedInstructionsAndCallsOutsideTheScanWindow()
    {
        const string sequence = "4C8B4008488BD6488BCBFF10";
        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[2];

        var instructions = DecodeWin64(sequence);
        Assert.Equal(instructions.Count - 1,
            InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, 1, false, sources, out _));
        Assert.Equal(-1,
            InterfaceInvokePair.FindCall(instructions, new HashSet<int> { 2 }, 0, instructions.Count, 1, false, sources, out _));

        var withinWindow = DecodeWin64(string.Concat(Enumerable.Repeat("90", 8)) + sequence);
        Assert.Equal(withinWindow.Count - 1,
            InterfaceInvokePair.FindCall(withinWindow, new HashSet<int>(), 0, withinWindow.Count, 1, false, sources, out _));

        var outsideWindow = DecodeWin64(string.Concat(Enumerable.Repeat("90", 9)) + sequence);
        Assert.Equal(-1,
            InterfaceInvokePair.FindCall(outsideWindow, new HashSet<int>(), 0, outsideWindow.Count, 1, false, sources, out _));
    }

    [Fact]
    public void Win64InterfaceInvokePair_ProvesStackedArgumentsAndStackedMethodInfo()
    {
        List<Instruction> Build(string methodInfoStore, string argumentStore) => DecodeWin64(
            "488BD0488B02488B5208" + methodInfoStore + argumentStore + "488BCB488BD64C8BC74D8BCCFFD0");
        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[5];

        // Arity 4: rcx <- rbx, rdx <- rsi, r8 <- rdi, r9 <- r12, fifth argument at [rsp+20] <- rbp,
        // metadata for position 5 at [rsp+28].
        var instructions = Build("4889542428", "48896C2420");
        var call = InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, 4, false, sources, out _);
        Assert.Equal(instructions.Count - 1, call);
        Assert.Equal(Register.RBX, sources[0].SavedRegister);
        Assert.Equal(Register.RSI, sources[1].SavedRegister);
        Assert.Equal(Register.RDI, sources[2].SavedRegister);
        Assert.Equal(Register.R12, sources[3].SavedRegister);
        Assert.Equal(Register.RBP, sources[4].SavedRegister);

        // Metadata stored at the first stacked argument slot instead of the metadata slot.
        instructions = Build("4889542420", "48896C2420");
        Assert.Equal(-1, InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, 4, false, sources, out _));

        // The fifth argument is never stored.
        instructions = Build("4889542428", "90");
        Assert.Equal(-1, InterfaceInvokePair.FindCall(instructions, new HashSet<int>(), 0, instructions.Count, 4, false, sources, out _));
    }

    [Fact]
    public void Win64ObjectAllocatorRequiresTheHeaderInitialization()
    {
        var code = Convert.FromHexString(
            "48895C2418574883EC30488BD9E80102030448837B6000740DF68335010000087404488B5B40F68335010000208B8BF8"
            + "000000755D33D2E80102030433D2488BF8488918488D48104889500881BBF800000080000000448B83F80000007328"
            + "4903C04C8BC04C2BC14983C00749C1E803483BC84C0F47C24D85C0743A49C1E003E800000000EB2F4983C0F0"
            + "E800000000EB2448837B0800740D488BD3E800000000488BF8EB18BA01000000E800000000488BF8488918"
            + "F048FF0500000000F6833601000002741E488D442440488BCF4C8D4C24484889442420488D1500000000"
            + "E800000000F6050000000080740B488BD3488BCFE800000000488BCBE800000000488B5C2450488BC74883C4305FC3");

        Assert.True(RuntimeHelperMap.IsWin64ObjectAllocation(code));
        Assert.False(RuntimeHelperMap.IsWin64ObjectAllocation(code.AsSpan(0, code.Length - 1)));
        code[0x43] = 0x10; // first header store would use a different class register
        Assert.False(RuntimeHelperMap.IsWin64ObjectAllocation(code));
    }

    [Theory]
    [InlineData("488BD6", true, true)] // the consumer reads the saved allocation
    [InlineData("488BD3", true, false)] // the consumer reads the target object
    [InlineData("488BD6", false, false)] // the branch has an unproven successor
    public void Win64DelegateAllocationPairRequiresTheSameObjectAtTheConsumer(string consumerArgument, bool trap, bool matches)
    {
        var code = Convert.FromHexString(
            "488B0D10000000E800000000488BF04533C94C8B0520000000488BD3488BC8E800000000"
            + "4885FF74104533C0" + consumerArgument + "488BCFE800000000");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var instruction);
            instructions.Add(instruction);
        }

        var site = DelegateAllocationPair.Match(instructions, new HashSet<int>(), 0, instructions.Count, 1, _ => trap);
        Assert.Equal(matches, site.HasValue);
        if (site is { } pair)
        {
            Assert.Equal(Register.RSI, pair.SavedDelegate);
            Assert.Equal(Register.RBX, pair.TargetReceiver);
            Assert.Equal(Register.RDI, pair.ConsumerReceiver);
        }
    }

    [Theory]
    [InlineData("exact backing", true)]
    [InlineData("different signedness", false)]
    [InlineData("different width", false)]
    [InlineData("ordinary struct", false)]
    [InlineData("missing backing", false)]
    public void Win64DelegateInvocationRequiresTheExactBackingForAnEnumArgument(string variant, bool expected)
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var baseType = new TypeReference(module, corlib.Object.Type.Scope, "System", variant == "ordinary struct" ? "ValueType" : "Enum");
        var argument = new TypeDefinition("Fixture", "Argument", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Sealed, baseType);
        if (variant != "missing backing")
        {
            var backing = variant switch { "different signedness" => corlib.UInt32, "different width" => corlib.Int64, _ => corlib.Int32 };
            argument.Fields.Add(new FieldDefinition("value__", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, backing));
        }
        var value = new LocalExpr(new CilLocalVariable(argument.ToTypeSignature(true)));
        Assert.Equal(expected, CallDispatcher.CanForwardDelegateArgument(value, corlib.Int32));
    }

    [Theory]
    [InlineData(4, 0x20, 4, true)]
    [InlineData(5, 0x28, 8, true)]
    [InlineData(4, 0x20, 8, false)]
    [InlineData(5, 0x28, 4, false)]
    [InlineData(4, 0x28, 4, false)]
    [InlineData(3, 0x18, 8, false)]
    public void Win64DelegateStackArgumentsRequireAnExactOutgoingSlot(int position, long displacement, int width, bool expected)
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var registers = new RegisterTracker(new CilMethodBody(), module.CorLibTypeFactory) { RspDelta = 128 };
        var stored = new ConstExpr(1, width == 4 ? ValueKind.I4 : ValueKind.I8);
        registers.SetSlot(registers.SlotKey(displacement), stored, width);
        var previousAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            Assert.Same(expected ? stored : null, CallDispatcher.ReadDelegateStackArgument(registers, position));
            ArgumentLocations.Abi = NativeAbi.SysV;
            Assert.Null(CallDispatcher.ReadDelegateStackArgument(registers, position));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void Win64StackProbe_RequiresTheRegisterAndStackRestore()
    {
        var code = Convert.FromHexString(
            "4883EC104C8914244C895C24084D33DB4C8D5424184C2BD04D0F42D3654C8B1C2510000000"
            + "4D3BD3F27317664181E200F04D8D9B00F0FFFF41C603004D3BD3F275EF"
            + "4C8B14244C8B5C24084883C410F2C3");

        Assert.True(RuntimeHelperMap.IsPreservingStackProbe(code));
        Assert.False(RuntimeHelperMap.IsPreservingStackProbe(code.AsSpan(0, code.Length - 1)));
        code[^3] = 8;
        Assert.False(RuntimeHelperMap.IsPreservingStackProbe(code));
    }

    [Theory]
    [InlineData("F0480FB111", true)]
    [InlineData("90480FB111", false)]
    [InlineData("F0480FB112", false)]
    public void ReferenceCompareExchange_RequiresAtomicStoreToTheFirstArgument(string exchange, bool matches)
    {
        var code = Convert.FromHexString("40534883EC20498BD8498BC0" + exchange + "480F45D8E8E6FFFFFF488BC34883C4205BC3");

        Assert.Equal(matches ? 0x1000UL : (ulong?)null, RuntimeHelperMap.ReferenceCompareExchangeBarrier(code, 0x1000));
    }

    [Fact]
    public void InternalCallSignatures_SplitParameters_HandlesNestedGenericsAndReferences()
    {
        var parts = InternalCallSignatures.SplitParameters(
            "System.Collections.Generic.List<int>, ref UnityEngine.Vector3, System.Func<int, string>");
        Assert.Equal(3, parts.Count);
        Assert.Equal("System.Collections.Generic.List<int>", parts[0]);
        Assert.Equal("ref UnityEngine.Vector3", parts[1]);
        Assert.Equal("System.Func<int, string>", parts[2]);
        Assert.Empty(InternalCallSignatures.SplitParameters("void"));
        Assert.Empty(InternalCallSignatures.SplitParameters(""));
    }

    [Fact]
    public void BlockGraph_RegisterTailCandidate_AllowsCalleeSavedRestoresBeforeJmp()
    {
        var code = Convert.FromHexString("4883C4205BFFE0"); // add rsp,20h; pop rbx; jmp rax
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var img = new TestCodeBinaryImage(0x1000, code);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg);
            Assert.True(graph.IsRegisterTailCandidate(instructions.Count - 1));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_PreElidedInstructionsAndGuardsAreRecorded()
    {
        var code = Convert.FromHexString("90C3"); // nop; ret
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var img = new TestCodeBinaryImage(0x1000, code);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var graph = new BlockGraph(instructions, reg, preElided: new HashSet<int> { 0 }, preElidedGuards: 1);
        Assert.Contains(0, graph.Elided);
        Assert.Equal(1, graph.ElidedGuards);
    }

    [Theory]
    [InlineData("EB080F1F84000000000085C07402EBFAC3", true)]
    [InlineData("EB000F1F84000000000085C07402EBFAC3", false)]
    [InlineData("EB080F1F84000000000085C07402FFE0C3", false)]
    [InlineData("EB080F1F84000000000085C07402EBFAC3EBEF", false)]
    public void BlockGraph_AlignmentNopMustNotInventAnEmptyLoopPredecessor(string bytes, bool pruned)
    {
        const ulong start = 0x1000;
        const long slot = -8;
        var code = Convert.FromHexString(bytes);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        decoder.IP = start;
        var instructions = new List<Instruction>();
        while (decoder.IP < start + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }

        using var image = new TestCodeBinaryImage(start, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration);
            var entry = Assert.IsType<NativeBlock>(graph.BlockAt(start));
            var padding = Assert.IsType<NativeBlock>(graph.BlockAt(start + 2));
            var header = Assert.IsType<NativeBlock>(graph.BlockAt(start + 10));
            Assert.Equal(pruned, padding.IsPadding);
            Assert.Equal(!pruned, header.Predecessors.Contains(padding));
            if (!pruned) return;

            var backEdge = Assert.IsType<NativeBlock>(graph.BlockAt(start + 14));
            Assert.Equal(new[] { entry, backEdge }, header.Predecessors);
            var module = CreateScratchModule(out _, out _, out _);
            var body = new CilMethodBody();
            var context = new EmitContext(body.Instructions, module, null!);
            var regs = new RegisterTracker(body, module.CorLibTypeFactory) { RspDelta = 32 };
            var receiver = new CilLocalVariable(module.CorLibTypeFactory.String);
            body.LocalVariables.Add(receiver);
            body.Instructions.Add(CilOpCodes.Nop);
            regs.SetSlot(slot, new LocalExpr(receiver));
            regs.SpillLiveOut(context, entry);

            regs.EnterBlock(header, isEntry: false);

            Assert.Same(receiver, Assert.IsType<LocalExpr>(regs.GetSlot(slot)).Local);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(MetadataUsageKind.MethodRef, 2, 1, "", true)]
    [InlineData(MetadataUsageKind.MethodDef, 2, 1, "", false)]
    [InlineData(MetadataUsageKind.MethodRef, 1, 1, "", false)]
    [InlineData(MetadataUsageKind.MethodRef, 2, 2, "", false)]
    [InlineData(MetadataUsageKind.MethodRef, 2, 1, "4C8B4424504D8BCC488B542448", true)]
    [InlineData(MetadataUsageKind.MethodRef, 2, 1, "4C8BC189D1", false)]
    public void StackMethodInfoJoinRequiresDistinctExactSpecsForOneDefinition(MetadataUsageKind kind, int spec, int definition, string setup, bool expected)
    {
        var code = Convert.FromHexString("85C07409488B0D10000000EB07488B0D18000000" + setup + "48894C2440E802000000C3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        using var img = new TestCodeBinaryImage(0x1000, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var graph = new BlockGraph(instructions, registration);
        var join = Assert.Single(graph.Blocks, block => block.Predecessors.Count == 2);
        var usages = new Dictionary<ulong, MetadataUsage>
        {
            [0x1B] = new(0x1B, MetadataUsageKind.MethodRef, 1),
            [0x2C] = new(0x2C, kind, spec),
        };

        Assert.Equal(expected, LifterDriver.HasDistinctMethodInfoInputs(graph, join, usages, index => index == 1 ? 1 : definition));
    }

    [Theory]
    [InlineData("488BCE", 1, Register.R8, 1, true)]
    [InlineData("4C8BC1", 1, Register.R8, 1, false)]
    [InlineData("488BCE", 2, Register.R8, 1, false)]
    [InlineData("488BCE", 1, Register.R9, 1, false)]
    [InlineData("488BCE", 1, Register.R8, 2, false)]
    public void TerminalRegisterMethodInfoJoinPreservesDistinctReachableSpecs(string setup, int targetDefinition,
        Register infoRegister, int laterDefinition, bool expected)
    {
        var code = Convert.FromHexString("85C074104C8B0510000000" + setup + "E80D000000C34C8B0518000000EBEE");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        using var img = new TestCodeBinaryImage(0x1000, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration);
            var join = Assert.Single(graph.Blocks, block => block.Predecessors.Count == 2);
            Assert.Contains(join.Predecessors, block => block.Start > join.Start);
            var usages = new Dictionary<ulong, MetadataUsage>
            {
                [0x1B] = new(0x1B, MetadataUsageKind.MethodRef, 1),
                [0x33] = new(0x33, MetadataUsageKind.MethodRef, 2),
            };
            Assert.Equal(expected, LifterDriver.HasDistinctMethodInfoInputs(graph, join, usages,
                index => index == 1 ? 1 : laterDefinition, target => target == 32 ? (targetDefinition, infoRegister) : null));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData("741385C0741A4C8B0510000000488BCEE80D000000488B5C24304883C4205FC34C8B0518000000EBE4", true)]
    [InlineData("741385C074124C8B0510000000488BCEE80D00000031C0C34C8B0518000000EBEC", false)]
    public void TerminalRegisterMethodInfoJoinAllowsOnlyReturnRestoresInSharedExit(string bytes, bool expected)
    {
        var code = Convert.FromHexString(bytes);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        using var img = new TestCodeBinaryImage(0x1000, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration);
            var call = Assert.Single(instructions, ins => ins.FlowControl == FlowControl.Call);
            var join = Assert.Single(graph.Blocks, block => block.Va == 13);
            Assert.Equal(2, join.Predecessors.Count);
            var exit = Assert.Single(join.Successors);
            Assert.Equal(call.NextIP, exit.Va);
            Assert.Equal(2, exit.Predecessors.Count);
            var addresses = instructions.Where(ins => ins.IsIPRelativeMemoryOperand).Select(ins => ins.IPRelativeMemoryAddress).ToArray();
            var usages = new Dictionary<ulong, MetadataUsage>
            {
                [addresses[0]] = new(addresses[0], MetadataUsageKind.MethodRef, 1),
                [addresses[1]] = new(addresses[1], MetadataUsageKind.MethodRef, 2),
            };
            Assert.Equal(expected, LifterDriver.HasDistinctMethodInfoInputs(graph, join, usages,
                _ => 1, target => target == call.NearBranchTarget ? (1, Register.R8) : null));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData("4533FF85C0740B4C8BF941BF00000000EBF14D85FFC3", true)]
    [InlineData("4533FF85C0740B4C8BF96641BF000090EBF14D85FFC3", false)]
    [InlineData("85C074034533FF4D85FFC3", false)]
    [InlineData("4533FFE8100000004D85FFC3", true)]
    [InlineData("4533FFFFD04D85FFC3", true)]
    [InlineData("4533FFE8FCFFFFFF4D85FFC3", false)]
    [InlineData("4533FF41FFE74D85FFC3", false)]
    public void NativeRegisterZeroProofChecksEveryRawPredecessor(string bytes, bool expected)
    {
        var code = Convert.FromHexString(bytes);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        using var img = new TestCodeBinaryImage(0x1000, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration);
            var test = instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Test && ins.Op0Register == Register.R15);
            Assert.True(test > 0);
            Assert.Equal(expected, new NativeRegisterZeroProof(graph).IsZeroBefore(test, Register.R15));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_SharesCallRegisterEffectsBetweenBlockAndInstructionLiveness()
    {
        var code = Convert.FromHexString("9031D2E810000000C3");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instructions = new List<Instruction>();
        while (decoder.IP < (ulong)code.Length) instructions.Add(decoder.Decode());
        using var img = new TestCodeBinaryImage(0x1000, code);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var callReads = 0;
        var graph = new BlockGraph(instructions, reg, returnReg: Register.RAX, callReads: _ =>
        {
            callReads++;
            return [Register.RCX];
        });
        var block = graph.Blocks[0];

        Assert.Equal(1, callReads);
        Assert.Contains(Register.RCX, block.Use);
        Assert.DoesNotContain(Register.RDX, block.Use);
        Assert.True(graph.IsLiveAfter(block, 0, Register.RCX));
        Assert.False(graph.IsLiveAfter(block, 0, Register.RDX));
    }

    [Fact]
    public void BlockGraph_TracksLogicalIndexAfterJumpTableSetupIsElided()
    {
        const ulong imageBase = 0x1000;
        const int tableOffset = 25;
        var code = Convert.FromHexString("83F901771390488D150C0000004863048A4801D0FFE0C3C3C3FDFFFFFFFEFFFFFF");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + tableOffset) instructions.Add(decoder.Decode());
        using var img = new TestCodeBinaryImage(imageBase, code);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var graph = new BlockGraph(instructions, reg, returnReg: Register.None);
        var jumpTable = Assert.Single(graph.JumpTables).Value;
        var block = Assert.IsType<NativeBlock>(graph.BlockAt(imageBase + 5));

        Assert.Equal(new[] { imageBase + 22, imageBase + 23 }, jumpTable.Targets);
        Assert.Contains(Register.RCX, block.Use);
        Assert.True(graph.IsLiveAfter(block, block.Start, Register.RCX));
        Assert.False(graph.IsLiveAfter(block, block.Start, Register.RAX));
        Assert.False(graph.IsLiveAfter(block, block.Start, Register.RDX));
    }

    [Theory]
    [InlineData("hoisted", true)]
    [InlineData("base clobber", false)]
    [InlineData("guard bypass", false)]
    [InlineData("wrong guard register", false)]
    [InlineData("table entry bypass", false)]
    [InlineData("unknown indirect predecessor", false)]
    [InlineData("live arithmetic flags", false)]
    [InlineData("live target register", false)]
    public void BlockGraph_ProvesHoistedJumpTableBaseAcrossLoopAndCall(string variant, bool expected)
    {
        const ulong imageBase = 0x1000;
        const int tableOffset = 40;
        var code = Convert.FromHexString("4C8D2DF9FFFFFFE80001000090904863C183F8017710418B9485280000004903D5FFE2EBE2C3C3902300000025000000");
        switch (variant)
        {
            case "base clobber": Convert.FromHexString("4183C50190").CopyTo(code, 7); break;
            case "guard bypass": Convert.FromHexString("EB0D909090").CopyTo(code, 7); break;
            case "wrong guard register": code[18] = 0xF9; break;
            case "table entry bypass": code[tableOffset] = 22; break;
            case "unknown indirect predecessor": Convert.FromHexString("FFE1").CopyTo(code, 38); break;
            case "live arithmetic flags": Convert.FromHexString("7301").CopyTo(code, 35); break;
            case "live target register": Convert.FromHexString("89D0").CopyTo(code, 35); break;
        }
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + tableOffset) instructions.Add(decoder.Decode());
        using var image = new TestCodeBinaryImage(imageBase, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration, returnReg: Register.None, callReads: _ => [Register.RCX]);
            if (!expected)
            {
                Assert.Empty(graph.JumpTables);
                return;
            }
            var (index, table) = Assert.Single(graph.JumpTables);
            Assert.Equal(new[] { imageBase + 35, imageBase + 37 }, table.Targets);
            Assert.Equal(imageBase + 38, table.DefaultTargetVa);
            Assert.Equal(Register.RAX, table.IndexRegister);
            Assert.DoesNotContain(0, graph.Elided);
            Assert.Contains(index - 2, graph.Elided);
            Assert.Contains(index - 1, graph.Elided);
            Assert.Contains(graph.BlockAt(imageBase + 35), graph.BlockAt(imageBase + 22)!.Successors);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void BlockGraph_ByteIndexJumpTable_RemapsCasesOrDeclines(bool validEntry)
    {
        // cmp ecx,2; ja default; lea r8,[imageBase]; movsxd rax,ecx;
        // movzx eax,byte [r8+rax+0x40]; mov edx,[r8+rax*4+0x48];
        // add rdx,r8; jmp rdx; case0: ret; case1: nop; ret; default: ret;
        // byte table [1,0,1] at +0x40, offset table [case0,case1] at +0x48.
        const ulong imageBase = 0x1000;
        var code = Convert.FromHexString(
            "83F902771D4C8D05F4FFFFFF4863C1410FB6440040418B5480484C01C2FFE2C390C3C3"
            + "000000000000000000000000000000000000000000000000000000000001000100000000001F00000020000000");
        if (!validEntry) code[0x40] = 9;   // entry beyond the offset table
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + 35) instructions.Add(decoder.Decode());
        using var image = new TestCodeBinaryImage(imageBase, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration, returnReg: Register.None);
            if (!validEntry)
            {
                Assert.Empty(graph.JumpTables);
                return;
            }
            var table = Assert.Single(graph.JumpTables).Value;
            Assert.Equal(Register.RCX, table.IndexRegister);
            Assert.Equal(new[] { imageBase + 32, imageBase + 31, imageBase + 32 }, table.Targets);
            Assert.Equal(imageBase + 34, table.DefaultTargetVa);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(1, true)]
    [InlineData(2, false)]
    public void BlockGraph_InterfaceEntryJoin_RequiresStubAndSlowSlotAgreement(int slowSlot, bool expected)
    {
        // Interface offset loop with fast stub (slot 1) and slow lookup call
        // joining at the entry loads before a tail jump through the entry.
        const ulong imageBase = 0x1000;
        var code = Convert.FromHexString(
            "4C8B1B31C94C8B1500010000450FB7832E010000664139C8731E4D8B8BB0000000"
            + "0FB7D189D04801C04D3B14C1742766FFC1664139C872E941B8010000004C89D24889D9"
            + "E8240000004C8B004889D9488B500841FFE04801D2496344D10848C1E0044805480100004C01D8EBDCC3");
        code[0x3A] = (byte)slowSlot;
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length) instructions.Add(decoder.Decode());
        using var image = new TestCodeBinaryImage(imageBase, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration,
                helperKind: va => va == imageBase + 0x6D
                    ? RuntimeHelperKind.InterfaceLookup : RuntimeHelperKind.Unknown,
                tryGetUsage: va => va == imageBase + 0x10C
                    ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 3) : null);
            if (!expected)
            {
                Assert.Empty(graph.InterfaceEntryJoins);
                return;
            }
            var join = Assert.Single(graph.InterfaceEntryJoins);
            Assert.Equal(imageBase + 0x49, instructions[join.Key].IP);
            Assert.Equal(Register.RAX, join.Value.EntryRegister);
            Assert.Equal(Register.RBX, join.Value.ReceiverRegister);
            Assert.Equal(1, join.Value.Slot);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void LiftedBodyRepair_AnchorsEveryDanglingLabelInstance()
    {
        var body = new CilMethodBody();
        var first = new CilInstructionLabel();
        var second = new CilInstructionLabel();
        body.Instructions.Add(CilOpCodes.Br, first);
        body.Instructions.Add(CilOpCodes.Br, second);

        Assert.Equal(2, LiftedBodyRepair.AnchorDanglingLabels(body));
        Assert.NotNull(first.Instruction);
        Assert.NotNull(second.Instruction);
        Assert.Same(first.Instruction, second.Instruction);
        Assert.Contains(first.Instruction!, body.Instructions);
        body.VerifyLabels();
    }

    [Fact]
    public void LiftedBodyRepair_AnchorsDanglingSwitchLabels()
    {
        var body = new CilMethodBody();
        var target = body.Instructions.Add(CilOpCodes.Nop);
        var valid = new CilInstructionLabel { Instruction = target };
        var dangling = new CilInstructionLabel();
        var cases = new List<ICilLabel> { valid, dangling };
        body.Instructions.Add(CilOpCodes.Switch, cases);
        body.Instructions.Add(CilOpCodes.Ret);

        Assert.Equal(1, LiftedBodyRepair.AnchorDanglingLabels(body));
        Assert.Same(valid.Instruction, target);
        Assert.NotNull(dangling.Instruction);
        Assert.Contains(dangling.Instruction!, body.Instructions);
        body.VerifyLabels();
    }

    [Fact]
    public void Arm64Fixture_DecompilesVectorAndBranchMethodsCleanly()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeArm64, new MetadataVersion(31));
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(build.Root, sink, new WorkspaceOptions { SubstituteBcl = true, UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);

        var player = Assert.Single(ws.FindTypes("Game.Player"));
        var run = player.Methods.First(m => m.Name == "Run");
        var cs = ws.Render(player, run, CodeView.CSharp);
        Assert.Contains("lane = hp;", cs);
        Assert.Contains(SyntheticWorkspaceFixture.Literal, cs);
        Assert.DoesNotContain("Unsupported", cs);
        Assert.DoesNotContain("NativeIntrinsics", cs);
        Assert.False(sink.HasErrors);
    }

    private static List<Instruction> Assemble64(ulong baseVa, Action<Assembler> emit)
    {
        var asm = new Assembler(64);
        emit(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), baseVa);
        var code = ms.ToArray();
        var dec = Decoder.Create(64, new ByteArrayCodeReader(code), baseVa);
        var list = new List<Instruction>();
        while (dec.IP < baseVa + (ulong)code.Length)
        {
            dec.Decode(out var ins);
            if ((ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None && ins.MemoryDisplacement64 >= 0x2000)
            {
                ins.MemoryBase = Register.RIP;
                ins.MemoryDisplSize = 8;
            }
            list.Add(ins);
        }
        return list;
    }

    [Theory]
    [InlineData("exact", true)]
    [InlineData("wrong-scale", false)]
    [InlineData("unproven-base", false)]
    [InlineData("wrong-bit-mask", false)]
    [InlineData("live-pointer", false)]
    [InlineData("register-zero", true)]
    [InlineData("register-nonzero", false)]
    [InlineData("register-zero-overwritten", false)]
    [InlineData("register-zero-volatile", true)]
    [InlineData("register-zero-volatile-partial", false)]
    [InlineData("register-zero-volatile-called", false)]
    [InlineData("in-place-address", true)]
    [InlineData("in-place-wrong-offset", false)]
    [InlineData("in-place-live", false)]
    [InlineData("volatile-in-place-address", true)]
    [InlineData("volatile-in-place-live", false)]
    [InlineData("shr-first-offset0", true)]
    [InlineData("shr-first-wrong-offset", false)]
    [InlineData("shr-first-live", false)]
    [InlineData("slot-base-overwritten", false)]
    [InlineData("slot-base-copy", true)]
    [InlineData("slot-base-copy-wrong-source", false)]
    [InlineData("slot-base-copy-source-overwritten", false)]
    [InlineData("slot-base-copy-destination-overwritten", false)]
    public void BlockGraph_InlineWriteBarrier_SplitCardTableAddress(string shape, bool elides)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;
        var instructions = Assemble64(baseVa, assembler =>
        {
            var retry = assembler.CreateLabel();
            var join = assembler.CreateLabel();
            var shrFirst = shape.StartsWith("shr-first", StringComparison.Ordinal);
            var inPlace = shape.StartsWith("in-place", StringComparison.Ordinal)
                || shape.StartsWith("volatile-in-place", StringComparison.Ordinal);
            var bit = shape.StartsWith("volatile-in-place", StringComparison.Ordinal)
                ? AssemblerRegisters.r8
                : inPlace || shrFirst ? AssemblerRegisters.rdi : AssemblerRegisters.r8;
            var bitLow = shape.StartsWith("volatile-in-place", StringComparison.Ordinal)
                ? AssemblerRegisters.r8d
                : inPlace || shrFirst ? AssemblerRegisters.edi : AssemblerRegisters.r8d;
            var compareRegister = shape.StartsWith("register-", StringComparison.Ordinal);
            var volatileZero = shape is "register-zero-volatile" or "register-zero-volatile-partial" or "register-zero-volatile-called";
            var copiedBase = shape.StartsWith("slot-base-copy", StringComparison.Ordinal);
            if (compareRegister && !volatileZero) assembler.xor(AssemblerRegisters.ebp, AssemblerRegisters.ebp);
            if (volatileZero)
            {
                assembler.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
                if (shape == "register-zero-volatile-partial") assembler.mov(AssemblerRegisters.al, 1);
                if (shape == "register-zero-volatile-called") assembler.call(0x100u);
            }
            if (shape is "register-nonzero" or "register-zero-overwritten")
            {
                var testFlag = assembler.CreateLabel();
                if (shape == "register-zero-overwritten")
                {
                    assembler.test(AssemblerRegisters.r9, AssemblerRegisters.r9);
                    assembler.je(testFlag);
                }
                assembler.mov(AssemblerRegisters.bpl, 1);
                assembler.Label(ref testFlag);
            }
            if (volatileZero) assembler.cmp(AssemblerRegisters.__dword_ptr[flagVa], AssemblerRegisters.eax);
            else if (compareRegister) assembler.cmp(AssemblerRegisters.__dword_ptr[flagVa], AssemblerRegisters.ebp);
            else if (!copiedBase) assembler.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            if (copiedBase)
                assembler.mov(AssemblerRegisters.r9, shape == "slot-base-copy-wrong-source"
                    ? AssemblerRegisters.rsi : AssemblerRegisters.rax);
            assembler.lea(AssemblerRegisters.rbx, AssemblerRegisters.__qword_ptr[tableVa]);
            if (copiedBase)
            {
                if (shape == "slot-base-copy-source-overwritten") assembler.mov(AssemblerRegisters.ax, AssemblerRegisters.si);
                if (shape == "slot-base-copy-destination-overwritten") assembler.mov(AssemblerRegisters.r9d, AssemblerRegisters.esi);
                assembler.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rax + 0x28], AssemblerRegisters.rsi);
                assembler.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            }
            else if (shape.StartsWith("volatile-in-place", StringComparison.Ordinal))
                assembler.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.r8 + 0x28], AssemblerRegisters.rsi);
            else if (shrFirst)
                assembler.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + (shape == "shr-first-wrong-offset" ? 0x28 : 0)], AssemblerRegisters.rsi);
            else
                assembler.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + 0x28], AssemblerRegisters.rsi);
            if (shape == "slot-base-overwritten") assembler.mov(AssemblerRegisters.rdi, AssemblerRegisters.rsi);
            if (!compareRegister) assembler.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            assembler.je(join);
            if (shrFirst) { /* offset-0: rdi already holds the field address; barrier starts with shr edi,12 */ }
            else if (inPlace) assembler.add(bit, shape == "in-place-wrong-offset" ? 0x30 : 0x28);
            // volatile in-place guard store targets [r8+0x28] like the lea arm's [rdi+0x28] below
            else assembler.lea(bit, AssemblerRegisters.__qword_ptr[(copiedBase ? AssemblerRegisters.r9 : AssemblerRegisters.rdi) + 0x28]);
            assembler.shr(bit, 12);
            assembler.and(bitLow, 0x1FFFFF);
            assembler.mov(AssemblerRegisters.eax, bitLow);
            assembler.shr(AssemblerRegisters.rax, 6);
            assembler.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rax * (shape == "wrong-scale" ? 4 : 8)]);
            assembler.add(AssemblerRegisters.rdx, shape == "unproven-base" ? AssemblerRegisters.rsi : AssemblerRegisters.rbx);
            assembler.and(bitLow, shape == "wrong-bit-mask" ? 31 : 63);
            var card = AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx + 0x100];
            assembler.prefetchw(card);
            assembler.nop();
            assembler.Label(ref retry);
            assembler.mov(AssemblerRegisters.rax, card);
            assembler.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            assembler.bts(AssemblerRegisters.rcx, bit);
            assembler.@lock.cmpxchg(card, AssemblerRegisters.rcx);
            assembler.jne(retry);
            assembler.Label(ref join);
            if (shape == "live-pointer") assembler.mov(AssemblerRegisters.rax, AssemblerRegisters.rdx);
            else if (shape == "volatile-in-place-live") assembler.mov(AssemblerRegisters.rax, AssemblerRegisters.r8);
            else if (shape == "in-place-live" || shape == "shr-first-live") assembler.mov(AssemblerRegisters.rax, AssemblerRegisters.rdi);
            else assembler.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            assembler.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x100], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            Assert.Equal(elides, graph.Elided.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg)));
            Assert.DoesNotContain(instructions.FindIndex(ins => ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory }), graph.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(false)] // eax dead at join -> both chained barriers peel
    [InlineData(true)]  // eax live at final join -> barriers decline elision of postReload
    public void BlockGraph_InlineWriteBarrier_ChainedCachedFlagAndPostReload(bool keepFlagLiveAtEnd)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry1 = a.CreateLabel();
            var skip1 = a.CreateLabel();
            var retry2 = a.CreateLabel();
            var skip2 = a.CreateLabel();

            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            a.lea(AssemblerRegisters.rbx, AssemblerRegisters.__qword_ptr[tableVa]);
            // Barrier 1: offset-0 mov [rcx], rdx; mov r10, rcx; test eax, eax; je skip1; mov r11, rcx ... postReload
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx], AssemblerRegisters.rdx);
            a.mov(AssemblerRegisters.r10, AssemblerRegisters.rcx);
            a.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.je(skip1);
            a.mov(AssemblerRegisters.r11, AssemblerRegisters.rcx);
            a.shr(AssemblerRegisters.r11, 12);
            a.and(AssemblerRegisters.r11d, 0x1FFFFF);
            a.mov(AssemblerRegisters.edx, AssemblerRegisters.r11d);
            a.shr(AssemblerRegisters.rdx, 6);
            a.and(AssemblerRegisters.r11d, 63);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.Label(ref retry1);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r11);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100], AssemblerRegisters.rcx);
            a.jne(retry1);
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            a.Label(ref skip1);
            // Barrier 2: [r10+8], r8
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.r10 + 8], AssemblerRegisters.r8);
            a.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.je(skip2);
            a.lea(AssemblerRegisters.r8, AssemblerRegisters.__qword_ptr[AssemblerRegisters.r10 + 8]);
            a.shr(AssemblerRegisters.r8, 12);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.edx, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rdx, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.Label(ref retry2);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100], AssemblerRegisters.rcx);
            a.jne(retry2);
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            a.Label(ref skip2);
            if (keepFlagLiveAtEnd)
            {
                a.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            }
            else
            {
                a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            }
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            if (keepFlagLiveAtEnd)
                Assert.Equal(0, graph.ElidedGuards);
            else
                Assert.Equal(2, graph.ElidedGuards);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_InlineWriteBarrier_StaticFieldReloadAndFlagsAcrossElidedGuard()
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong initFlagVa = 0x2100;
        const ulong typeInfoVa = 0x2200;
        const ulong tableVa = 0x3000;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry = a.CreateLabel();
            var skip = a.CreateLabel();
            var skipInit = a.CreateLabel();

            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[typeInfoVa]);
            a.lea(AssemblerRegisters.rdi, AssemblerRegisters.__qword_ptr[tableVa]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rax + 0xB8]);
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + 8], AssemblerRegisters.rbx);
            a.cmp(AssemblerRegisters.__dword_ptr[flagVa], 0);
            a.je(skip);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[typeInfoVa]);
            a.mov(AssemblerRegisters.r8, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rax + 0xB8]);
            a.add(AssemblerRegisters.r8, 8);
            a.shr(AssemblerRegisters.r8, 12);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.ecx, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rcx, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rcx * 8 + 0x100]);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx]);
            a.Label(ref retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx], AssemblerRegisters.rcx);
            a.jne(retry);
            a.Label(ref skip);
            // Elided metadata init guard immediately after barrier join — flags must still die in successor!
            a.cmp(AssemblerRegisters.__byte_ptr[initFlagVa], 0);
            a.jne(skipInit);
            a.mov(AssemblerRegisters.__byte_ptr[initFlagVa], 1);
            a.Label(ref skipInit);
            a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(2, graph.ElidedGuards); // 1 metadata init guard + 1 static-field write barrier
            Assert.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg), graph.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData("hoisted-image-base", true)]
    [InlineData("hoisted-wrong-base", false)]
    [InlineData("hoisted-base-clobbered", false)]
    [InlineData("forward-exit", true)]
    [InlineData("different-exit", false)]
    [InlineData("shared-exit-branch", false)]
    [InlineData("forward-exit-live-pointer", false)]
    [InlineData("long-hoisted-base", true)]
    [InlineData("long-hoisted-base-partial-write", false)]
    [InlineData("long-hoisted-base-unknown-edge", false)]
    [InlineData("long-hoisted-zero", true)]
    [InlineData("long-hoisted-zero-partial-write", false)]
    [InlineData("shared-store", true)]
    [InlineData("shared-store-wrong-offset", false)]
    [InlineData("shared-store-missing", false)]
    [InlineData("shared-store-clobbered", false)]
    [InlineData("shared-store-call", false)]
    public void BlockGraph_InlineWriteBarrier_HoistedImageBaseTableAddress(string shape, bool elides)
    {
        // baseVa doubles as the image base; the hoisted `lea r13,[imageBase]` must decode as IP-relative,
        // which the assembler helper only rewrites for displacements >= 0x2000.
        const ulong baseVa = 0x4000;
        const ulong flagVa = 0x5000;
        const ulong tableVa = 0x6000;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry = a.CreateLabel();
            var join = a.CreateLabel();
            var exitBranch = a.CreateLabel();
            var alternate = a.CreateLabel();
            var hoistedZero = shape.StartsWith("long-hoisted-zero", StringComparison.Ordinal);
            // Entry: hoist the image base into a nonvolatile register; every barrier adds the table displacement.
            a.lea(AssemblerRegisters.r13, AssemblerRegisters.__qword_ptr[baseVa]);
            if (shape == "hoisted-base-clobbered") a.mov(AssemblerRegisters.r13, AssemblerRegisters.rsi);
            if (hoistedZero) a.xor(AssemblerRegisters.r12d, AssemblerRegisters.r12d);
            if (hoistedZero || shape.StartsWith("long-hoisted-base", StringComparison.Ordinal))
            {
                var loop = a.CreateLabel();
                a.Label(ref loop);
                for (var index = 0; index < 70; index++)
                {
                    var step = a.CreateLabel();
                    a.jmp(step);
                    a.Label(ref step);
                    a.nop();
                }
                if (shape == "long-hoisted-base-partial-write") a.mov(AssemblerRegisters.r13b, AssemblerRegisters.al);
                if (shape == "long-hoisted-zero-partial-write") a.mov(AssemblerRegisters.r12b, AssemblerRegisters.al);
                a.test(AssemblerRegisters.edi, AssemblerRegisters.edi);
                a.jne(loop);
                if (shape == "long-hoisted-base-unknown-edge")
                {
                    var selected = a.CreateLabel();
                    a.test(AssemblerRegisters.esi, AssemblerRegisters.esi);
                    a.je(selected);
                    a.jmp(AssemblerRegisters.r10);
                    a.Label(ref selected);
                }
            }
            if (shape == "shared-exit-branch")
            {
                a.test(AssemblerRegisters.edi, AssemblerRegisters.edi);
                a.je(exitBranch);
            }
            if (shape.StartsWith("shared-store", StringComparison.Ordinal))
            {
                var storeArm = a.CreateLabel();
                var guard = a.CreateLabel();
                a.test(AssemblerRegisters.esi, AssemblerRegisters.esi);
                a.jne(storeArm);
                a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + 0x28], AssemblerRegisters.rsi);
                a.jmp(guard);
                a.Label(ref storeArm);
                if (shape != "shared-store-missing")
                    a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + (shape == "shared-store-wrong-offset" ? 0x30 : 0x28)],
                        AssemblerRegisters.rbx);
                if (shape == "shared-store-clobbered") a.mov(AssemblerRegisters.dil, AssemblerRegisters.al);
                if (shape == "shared-store-call") a.call(0x7000);
                a.mov(AssemblerRegisters.r10, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi]);
                a.Label(ref guard);
                a.cmp(AssemblerRegisters.__dword_ptr[flagVa], 0);
            }
            else
            {
                if (hoistedZero) a.cmp(AssemblerRegisters.__dword_ptr[flagVa], AssemblerRegisters.r12d);
                else a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
                a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + 0x28], AssemblerRegisters.rsi);
                if (!hoistedZero) a.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            }
            a.je(join);
            a.lea(AssemblerRegisters.r8, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + 0x28]);
            a.shr(AssemblerRegisters.r8, 12);
            // Table base: `lea rdx,[r13+tableDisp]` with r13 = image base (non-IP-relative form).
            // wrong base: displacement lands outside the writable data range, so the card-table address is rejected
            var tableDisp = shape == "hoisted-wrong-base" ? 0x100000 : (int)(tableVa - baseVa);
            a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.r13 + tableDisp]);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rax, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx + AssemblerRegisters.rax * 8]);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx]);
            a.nop();
            a.Label(ref retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx], AssemblerRegisters.rcx);
            a.jne(retry);
            if (shape is "forward-exit" or "different-exit" or "shared-exit-branch" or "forward-exit-live-pointer")
            {
                a.Label(ref exitBranch);
                a.jmp(shape == "different-exit" ? alternate : join);
                a.Label(ref alternate);
                a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
                a.ret();
            }
            a.Label(ref join);
            if (shape == "forward-exit-live-pointer") a.mov(AssemblerRegisters.rax, AssemblerRegisters.rdx);
            else a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x100], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            Assert.Equal(elides, graph.Elided.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg)));
            Assert.DoesNotContain(graph.Elided, index => instructions[index].Mnemonic == Mnemonic.Jmp
                || instructions[index].Mnemonic == Mnemonic.Mov && instructions[index].Op0Kind == OpKind.Memory);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData(true)]  // interleaved parameter movs + lock or [rsp],0 -> elides guard, keeps movs
    [InlineData(false)] // interleaved flag-modifying sub -> declines elision
    public void BlockGraph_MetadataInitGuard_InterleavedMovesAndMemoryFence(bool pureMoves)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong usageVa = 0x2100;
        const ulong initHelperVa = 0x1080;

        var instructions = Assemble64(baseVa, a =>
        {
            var skip = a.CreateLabel();
            a.cmp(AssemblerRegisters.__byte_ptr[flagVa], 0);
            if (pureMoves)
            {
                a.mov(AssemblerRegisters.rbx, AssemblerRegisters.rcx);
                a.mov(AssemblerRegisters.rsi, AssemblerRegisters.rdx);
            }
            else
            {
                a.sub(AssemblerRegisters.rbx, 1);
            }
            a.jne(skip);
            a.lea(AssemblerRegisters.rcx, AssemblerRegisters.__qword_ptr[usageVa]);
            a.call(initHelperVa);
            a.@lock.or(AssemblerRegisters.__dword_ptr[AssemblerRegisters.rsp], 0);
            a.mov(AssemblerRegisters.__byte_ptr[flagVa], 1);
            a.Label(ref skip);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var metaUsages = new Dictionary<ulong, MetadataUsage> { [usageVa] = new(0, MetadataUsageKind.TypeInfo, 0) };
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.MetadataUsages))!.SetValue(reg, metaUsages);

        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, va => va == initHelperVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown, elideColdGuards: false);
            Assert.Equal(pureMoves ? 1 : 0, graph.ElidedGuards);
            if (pureMoves)
            {
                Assert.Contains(0, graph.Elided);     // cmp [flag], 0
                Assert.DoesNotContain(1, graph.Elided); // mov rbx, rcx preserved
                Assert.DoesNotContain(2, graph.Elided); // mov rsi, rdx preserved
                Assert.Contains(3, graph.Elided);     // jne skip
                Assert.Contains(6, graph.Elided);     // lock or [rsp], 0
                Assert.Contains(7, graph.Elided);     // mov [flag], 1
            }
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData("arm-def", true)]       // mov r8b, 1 inside the arm, then mov [flag], r8b
    [InlineData("interleaved-def", true)] // mov r12b, 1 between cmp and jne, kept verbatim
    [InlineData("clobbered-def", false)]  // volatile def before the init call proves nothing
    [InlineData("live-after", false)]     // arm def read after the join must not be elided
    [InlineData("wrong-value", false)]    // mov r8b, 2 is not the flag value
    public void BlockGraph_MetadataInitGuard_RegisterFlagStore(string shape, bool elides)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong usageVa = 0x2100;
        const ulong initHelperVa = 0x1080;

        var instructions = Assemble64(baseVa, a =>
        {
            var skip = a.CreateLabel();
            a.cmp(AssemblerRegisters.__byte_ptr[flagVa], AssemblerRegisters.bl);
            if (shape == "interleaved-def") a.mov(AssemblerRegisters.r12b, 1);
            a.jne(skip);
            if (shape == "clobbered-def") a.mov(AssemblerRegisters.r8b, 1);
            a.lea(AssemblerRegisters.rcx, AssemblerRegisters.__qword_ptr[usageVa]);
            a.call(initHelperVa);
            if (shape is "arm-def" or "live-after") a.mov(AssemblerRegisters.r8b, 1);
            if (shape == "wrong-value") a.mov(AssemblerRegisters.r8b, 2);
            a.mov(AssemblerRegisters.__byte_ptr[flagVa],
                shape == "interleaved-def" ? AssemblerRegisters.r12b : AssemblerRegisters.r8b);
            a.Label(ref skip);
            if (shape == "live-after") a.movzx(AssemblerRegisters.eax, AssemblerRegisters.r8b);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var metaUsages = new Dictionary<ulong, MetadataUsage> { [usageVa] = new(0, MetadataUsageKind.TypeInfo, 0) };
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.MetadataUsages))!.SetValue(reg, metaUsages);

        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, va => va == initHelperVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown, elideColdGuards: false);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            if (shape == "interleaved-def")
                Assert.DoesNotContain(1, graph.Elided); // mov r12b, 1 preserved
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void RuntimeHelperMap_IncomingArgumentProof_TracksReadsUntilClobberOrReturn()
    {
        const ulong baseVa = 0x4000;
        var rcxOnly = Assemble64(baseVa, a =>
        {
            a.mov(AssemblerRegisters.rdi, AssemblerRegisters.rcx);
            a.xor(AssemblerRegisters.r15d, AssemblerRegisters.r15d);
            a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + 0x10]);
            a.mov(AssemblerRegisters.r8d, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rcx + 0x24]);
            a.call(0x6000);
            a.test(AssemblerRegisters.rax, AssemblerRegisters.rax);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(rcxOnly, out var rcxRegs));
        Assert.Equal([Register.RCX], rcxRegs);

        var readsR8 = Assemble64(baseVa, a =>
        {
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.r8);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(readsR8, out var r8Regs));
        Assert.Equal([Register.R8], r8Regs);

        var branchRead = Assemble64(baseVa, a =>
        {
            var skip = a.CreateLabel();
            a.test(AssemblerRegisters.rcx, AssemblerRegisters.rcx);
            a.je(skip);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.rdx);
            a.ret();
            a.Label(ref skip);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(branchRead, out var branchRegs));
        Assert.Equal([Register.RCX, Register.RDX], branchRegs);

        var bothPathsWrite = Assemble64(baseVa, a =>
        {
            var skip = a.CreateLabel();
            var done = a.CreateLabel();
            a.test(AssemblerRegisters.rcx, AssemblerRegisters.rcx);
            a.je(skip);
            a.mov(AssemblerRegisters.rdx, AssemblerRegisters.rcx);
            a.jmp(done);
            a.Label(ref skip);
            a.xor(AssemblerRegisters.edx, AssemblerRegisters.edx);
            a.Label(ref done);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.rdx);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(bothPathsWrite, out var mergeRegs));
        Assert.Equal([Register.RCX], mergeRegs);

        var memoryBase = Assemble64(baseVa, a =>
        {
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rcx]);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(memoryBase, out var memoryRegs));
        Assert.Equal([Register.RCX], memoryRegs);

        var indirect = Assemble64(baseVa, a => a.jmp(AssemblerRegisters.rcx));
        Assert.False(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(indirect, out _));

        var truncated = Assemble64(baseVa, a =>
        {
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.rcx);
        });
        Assert.False(RuntimeHelperMap.TryProvenIncomingArgumentRegisters(truncated, out _));
    }

    [Fact]
    public void UnliftedMarkerReload_RequiresSameMarkerAndNoLaterClobber()
    {
        const ulong baseVa = 0x4000;
        var usage = new MetadataUsage(0, MetadataUsageKind.TypeInfo, 3);
        var marker = new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: usage);
        var other = new MarkerExpr(MarkerKind.TypeInfo, 2, "Other", usage: usage);
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var blockFor = (List<Instruction> code) => new NativeBlock { Start = 0, End = code.Count, Va = baseVa };
            var load = Assemble64(baseVa, a =>
            {
                a.mov(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[0x5000]);
                a.ret();
            });
            Assert.True(UnliftedMarkerReload.Matches(load, new HashSet<int>(), blockFor(load), Register.RDX, marker,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));
            Assert.False(UnliftedMarkerReload.Matches(load, new HashSet<int>(), blockFor(load), Register.RDX, other,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));

            var conditional = Assemble64(baseVa, a =>
            {
                a.mov(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[0x5000]);
                a.cmovne(AssemblerRegisters.rdx, AssemblerRegisters.rcx);
                a.ret();
            });
            Assert.False(UnliftedMarkerReload.Matches(conditional, new HashSet<int>(), blockFor(conditional), Register.RDX, marker,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));

            var called = Assemble64(baseVa, a =>
            {
                a.mov(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[0x5000]);
                a.call(0x6000);
                a.ret();
            });
            Assert.False(UnliftedMarkerReload.Matches(called, new HashSet<int>(), blockFor(called), Register.RDX, marker,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));

            var registerMove = Assemble64(baseVa, a =>
            {
                a.mov(AssemblerRegisters.rdx, AssemblerRegisters.rcx);
                a.ret();
            });
            Assert.False(UnliftedMarkerReload.Matches(registerMove, new HashSet<int>(), blockFor(registerMove), Register.RDX, marker,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));

            var overwritten = Assemble64(baseVa, a =>
            {
                a.mov(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[0x5000]);
                a.mov(AssemblerRegisters.rdx, AssemblerRegisters.rcx);
                a.ret();
            });
            Assert.True(UnliftedMarkerReload.Matches(overwritten, new HashSet<int> { 1 }, blockFor(overwritten), Register.RDX, marker,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));
            Assert.False(UnliftedMarkerReload.Matches(overwritten, new HashSet<int>(), blockFor(overwritten), Register.RDX, marker,
                va => usage, u => new MarkerExpr(MarkerKind.TypeInfo, 1, "TypeInfo", usage: u)));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData("sub-negative-ok", true)]
    [InlineData("sub-negative-wrong-store", false)]
    [InlineData("sub-positive", false)]
    [InlineData("sub-zero", true)] // exact affine form: bit address equals store address
    [InlineData("add-negative", false)]
    [InlineData("sub-negative-mismatch", false)]
    public void BlockGraph_InlineWriteBarrier_SignedAddressAdjustment(string shape, bool elides)
    {
        const ulong baseVa = 0x4000;
        const ulong flagVa = 0x5000;
        const ulong tableVa = 0x6000;
        var instructions = Assemble64(baseVa, a =>
        {
            var retry = a.CreateLabel();
            var skip = a.CreateLabel();
            a.lea(AssemblerRegisters.rdi, AssemblerRegisters.__qword_ptr[tableVa]);
            a.cmp(AssemblerRegisters.__dword_ptr[flagVa], 0);
            var storeOffset = shape == "sub-negative-wrong-store" ? 0x78 : shape == "sub-zero" ? 0 : 0x80;
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.r8 + storeOffset], AssemblerRegisters.rbx);
            a.je(skip);
            switch (shape)
            {
                case "sub-positive": a.sub(AssemblerRegisters.r8, 0x80); break;
                case "sub-zero": a.sub(AssemblerRegisters.r8, 0); break;
                case "add-negative": a.add(AssemblerRegisters.r8, -0x80); break;
                case "sub-negative-mismatch": a.sub(AssemblerRegisters.r8, -0x100); break;
                default: a.sub(AssemblerRegisters.r8, -0x80); break;
            }
            a.shr(AssemblerRegisters.r8, 12);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.ecx, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rcx, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rcx * 8 + 0x100]);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx]);
            a.Label(ref retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx], AssemblerRegisters.rcx);
            a.jne(retry);
            a.Label(ref skip);
            a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x100], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            Assert.Equal(elides, graph.Elided.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg)));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData("direct-fallthrough", true)]
    [InlineData("trailing-jmp", true)]
    [InlineData("wrong-helper", false)]
    [InlineData("wrong-bit-reg", false)]
    public void BlockGraph_InlineWriteBarrier_HelperCallGuard(string shape, bool elides)
    {
        const ulong baseVa = 0x4000;
        const ulong flagVa = 0x5000;
        const ulong helperVa = 0x6000;
        var instructions = Assemble64(baseVa, a =>
        {
            var join = a.CreateLabel();
            var other = a.CreateLabel();
            a.cmp(AssemblerRegisters.__dword_ptr[flagVa], 0);
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi + 0x20], AssemblerRegisters.rax);
            a.je(join);
            if (shape == "wrong-bit-reg")
                a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi + 0x20]);
            else
                a.lea(AssemblerRegisters.rcx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi + 0x20]);
            a.call(helperVa);
            if (shape == "trailing-jmp")
            {
                a.jmp(join);
                a.Label(ref other);
                a.nop();
            }
            a.Label(ref join);
            a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x100], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false,
                helperKind: va => va == helperVa && shape != "wrong-helper"
                    ? RuntimeHelperKind.WriteBarrier
                    : RuntimeHelperKind.Unknown);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            var callIdx = instructions.FindIndex(ins => ins.FlowControl == FlowControl.Call);
            Assert.Equal(elides, graph.Elided.Contains(callIdx));
            if (shape == "trailing-jmp")
            {
                var jmpIdx = instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Jmp);
                Assert.DoesNotContain(jmpIdx, graph.Elided);
            }
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Arm64_TryExtractArrayDataBase_HandlesPositiveAndNegativeCases()
    {
        var mod = CreateScratchModule(out _, out _, out _);
        var arrSig = new SzArrayTypeSignature(mod.CorLibTypeFactory.Int32);
        var arrLocal = new CilLocalVariable(arrSig);
        var arrExpr = new LocalExpr(arrLocal);
        var intLocal = new CilLocalVariable(mod.CorLibTypeFactory.Int64);
        var intExpr = new LocalExpr(intLocal);

        var arrPlus32 = new BinaryExpr(CilOpCodes.Add, arrExpr, new ConstExpr(32, ValueKind.I8), ValueKind.I8);
        Assert.True(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.TryExtractArrayDataBase(arrPlus32, 32, out var extracted));
        Assert.Same(arrExpr, extracted);

        var commuted = new BinaryExpr(CilOpCodes.Add, new ConstExpr(32, ValueKind.I8), arrExpr, ValueKind.I8);
        Assert.True(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.TryExtractArrayDataBase(commuted, 32, out var extractedComm));
        Assert.Same(arrExpr, extractedComm);

        // Wrong offset or non-array base must return false.
        var arrPlus16 = new BinaryExpr(CilOpCodes.Add, arrExpr, new ConstExpr(16, ValueKind.I8), ValueKind.I8);
        Assert.False(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.TryExtractArrayDataBase(arrPlus16, 32, out _));

        var intPlus32 = new BinaryExpr(CilOpCodes.Add, intExpr, new ConstExpr(32, ValueKind.I8), ValueKind.I8);
        Assert.False(Il2CppStudio.Core.Lifting.Arm64.Arm64BlockTranslator.TryExtractArrayDataBase(intPlus32, 32, out _));
    }

    [Fact]
    public void TryResolveVirtSlotTailCallArgs_PrefersFixedSlotOverConstantArg0()
    {
        var mod = CreateScratchModule(out _, out _, out _);
        var receiver = new LocalExpr(new CilLocalVariable(mod.CorLibTypeFactory.Object));
        var unrelated = new LocalExpr(new CilLocalVariable(mod.CorLibTypeFactory.Int32));
        var constSlot = new ConstExpr(99, ValueKind.I4);

        // Fixed-slot thunk with constant in RCX (arg0) must use fixedSlot and RDX (arg1).
        Assert.True(CallDispatcher.TryResolveVirtSlotTailCallArgs(7, constSlot, receiver, out var slot, out var recv));
        Assert.Equal(7, slot);
        Assert.Same(receiver, recv);

        // Fixed-slot thunk with unrelated value in RCX (arg0) must use fixedSlot and RDX (arg1).
        Assert.True(CallDispatcher.TryResolveVirtSlotTailCallArgs(12, unrelated, receiver, out slot, out recv));
        Assert.Equal(12, slot);
        Assert.Same(receiver, recv);

        // Slot-arg thunk (fixedSlot == -1) with constant in RCX (arg0) and receiver in RDX (arg1).
        Assert.True(CallDispatcher.TryResolveVirtSlotTailCallArgs(-1, constSlot, receiver, out slot, out recv));
        Assert.Equal(99, slot);
        Assert.Same(receiver, recv);

        // Slot-arg thunk with non-constant arg0 or invalid receiver must fail.
        Assert.False(CallDispatcher.TryResolveVirtSlotTailCallArgs(-1, unrelated, receiver, out _, out _));
        Assert.False(CallDispatcher.TryResolveVirtSlotTailCallArgs(7, unrelated, constSlot, out _, out _));
        Assert.False(CallDispatcher.TryResolveVirtSlotTailCallArgs(7, unrelated, null, out _, out _));
    }

    [Fact]
    public void MemZeroThunk_EmitsInitobjOrZeroesUnboundStack_AndRejectsUnsafeShapes()
    {
        var mod = CreateScratchModule(out _, out var vec3, out _);
        var vec3Sig = vec3.ToTypeSignature(isValueType: true);
        var owner = new TypeDefinition("Ns", "Holder", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public);
        var field = new FieldDefinition("pos", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, vec3Sig);
        owner.Fields.Add(field);
        var methodSig = MethodSignature.CreateInstance(mod.CorLibTypeFactory.Void, [new ByReferenceTypeSignature(vec3Sig)]);
        var method = new MethodDefinition("M", AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes.Public, methodSig);
        owner.Methods.Add(method);
        mod.TopLevelTypes.Add(owner);
        var byRefParam = method.Parameters[0];

        int ValueSize(TypeSignature t) => t.FullName == "UnityEngine.Vector3" ? 12 : 8;

        // 1. Instance struct field -> ldflda + initobj
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, mod, null!);
            var target = new AddressExpr(new FieldExpr(new ArgExpr(method.Parameters.ThisParameter!, owner.ToTypeSignature()), field, vec3Sig));
            Assert.Equal(HelperOutcome.Handled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, target, 12, regs, null, ValueSize));
            Assert.Equal([CilCode.Ldarg, CilCode.Ldflda, CilCode.Initobj], body.Instructions.Select(i => i.OpCode.Code));
        }

        // 2. Static struct field -> ldsflda + initobj
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, mod, null!);
            var target = new AddressExpr(new FieldExpr(null!, field, vec3Sig));
            Assert.Equal(HelperOutcome.Handled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, target, 12, regs, null, ValueSize));
            Assert.Equal([CilCode.Ldsflda, CilCode.Initobj], body.Instructions.Select(i => i.OpCode.Code));
        }

        // 3. Struct array element -> ldelema + initobj
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, mod, null!);
            var arrLocal = new CilLocalVariable(new SzArrayTypeSignature(vec3Sig));
            var target = new AddressExpr(new ArrayElementExpr(new LocalExpr(arrLocal), new ConstExpr(2, ValueKind.I4), vec3Sig));
            Assert.Equal(HelperOutcome.Handled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, target, 12, regs, null, ValueSize));
            Assert.Equal([CilCode.Ldloc, CilCode.Ldc_I4, CilCode.Ldelema, CilCode.Initobj], body.Instructions.Select(i => i.OpCode.Code));
        }

        // 4. Byref struct parameter -> ldarg + initobj
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, mod, null!);
            var target = new ArgExpr(byRefParam, byRefParam.ParameterType);
            Assert.Equal(HelperOutcome.Handled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, target, 12, regs, null, ValueSize));
            Assert.Equal([CilCode.Ldarg, CilCode.Initobj], body.Instructions.Select(i => i.OpCode.Code));
        }

        // 5. Unbound StackAddrPlaceholder (24 bytes, no overlapping StructSlot) -> zeroes 3 x 8-byte slots
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
            var slots = new StructSlotTable(regs);
            var ctx = new EmitContext(body.Instructions, mod, null!);
            regs.SetSlot(0x40, new ConstExpr(99L, ValueKind.I8), 8);
            regs.SetSlot(0x48, new ConstExpr(88L, ValueKind.I8), 8);
            regs.SetSlot(0x50, new ConstExpr(77L, ValueKind.I8), 8);
            var target = new StackAddrPlaceholder(0x40);
            Assert.Equal(HelperOutcome.Handled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, target, 24, regs, slots, ValueSize));
            Assert.Equal(0L, Assert.IsType<ConstExpr>(regs.GetSlot(0x40)).Value);
            Assert.Equal(0L, Assert.IsType<ConstExpr>(regs.GetSlot(0x48)).Value);
            Assert.Equal(0L, Assert.IsType<ConstExpr>(regs.GetSlot(0x50)).Value);
        }

        // 6. Negative: mismatched byte size, > 256 unbound stack, overlapping StructSlot -> NotHandled
        {
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
            var slots = new StructSlotTable(regs);
            var ctx = new EmitContext(body.Instructions, mod, null!);
            var fieldTarget = new AddressExpr(new FieldExpr(new ArgExpr(method.Parameters.ThisParameter!, owner.ToTypeSignature()), field, vec3Sig));
            Assert.Equal(HelperOutcome.NotHandled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, fieldTarget, 16, regs, slots, ValueSize));

            var bigStack = new StackAddrPlaceholder(0x80);
            Assert.Equal(HelperOutcome.NotHandled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, bigStack, 260, regs, slots, ValueSize));

            slots.GetOrCreate(0x48, vec3Sig, 12);
            var overlappingStack = new StackAddrPlaceholder(0x40);
            Assert.Equal(HelperOutcome.NotHandled, RuntimeHelperEmitter.EmitMemZeroThunk(ctx, overlappingStack, 24, regs, slots, ValueSize));
        }
    }

    [Fact]
    public void BlockGraph_InlineWriteBarrier_XmmMovupsGuardStore_AndChainedCachedFlag_ElidesCleanly()
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry = a.CreateLabel();
            var skip = a.CreateLabel();

            a.mov(AssemblerRegisters.ecx, AssemblerRegisters.__dword_ptr[flagVa]);
            a.lea(AssemblerRegisters.r15, AssemblerRegisters.__qword_ptr[tableVa]);
            a.movups(AssemblerRegisters.__xmmword_ptr[AssemblerRegisters.rbp - 0x38], AssemblerRegisters.xmm0);
            a.test(AssemblerRegisters.ecx, AssemblerRegisters.ecx);
            a.je(skip);
            a.lea(AssemblerRegisters.r8, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbp - 0x38]);
            a.shr(AssemblerRegisters.r8, 12);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rax, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.lea(AssemblerRegisters.rdx, AssemblerRegisters.__qword_ptr[AssemblerRegisters.r15 + AssemblerRegisters.rax * 8]);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx + 0x100]);
            a.Label(ref retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx + 0x100]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdx + 0x100], AssemblerRegisters.rcx);
            a.jne(retry);
            a.Label(ref skip);
            a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(1, graph.ElidedGuards);
            Assert.DoesNotContain(2, graph.Elided); // movups store preserved
            Assert.Contains(0, graph.Elided); // dead hoisted flag load elided
            Assert.Contains(1, graph.Elided); // dead hoisted table base load elided
            Assert.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg), graph.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData("match", true)]
    [InlineData("clobbered-before-branch", false)]
    [InlineData("different-offset", false)]
    public void BlockGraph_InlineWriteBarrier_GuardStoreRegisterReload_ElidesOnlyWhenUnmodified(string variant, bool elides)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry = a.CreateLabel();
            var skip = a.CreateLabel();

            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp + 0x60], AssemblerRegisters.rax);
            a.lea(AssemblerRegisters.rdi, AssemblerRegisters.__qword_ptr[tableVa]);
            if (variant == "clobbered-before-branch")
                a.mov(AssemblerRegisters.rax, AssemblerRegisters.rbx);
            a.cmp(AssemblerRegisters.__dword_ptr[flagVa], 0);
            a.je(skip);
            a.lea(AssemblerRegisters.r8, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp + 0x60]);
            a.shr(AssemblerRegisters.r8, 12);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.edx, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rdx, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rdx * 8 + 0x100]);
            a.Label(ref retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rdx * 8 + 0x100]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rdx * 8 + 0x100], AssemblerRegisters.rcx);
            a.jne(retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp + (variant == "different-offset" ? 0x68 : 0x60)]);
            a.Label(ref skip);
            a.mov(AssemblerRegisters.rbx, AssemblerRegisters.rax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            Assert.DoesNotContain(0, graph.Elided); // guard store preserved
            Assert.Equal(elides, graph.Elided.Contains(1)); // dead hoisted lea rdi, [table] swept
            Assert.Equal(elides, graph.Elided.Contains(instructions.FindIndex(ins => ins.Mnemonic == Mnemonic.Cmpxchg)));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_InlineWriteBarrier_ChainedEaxPostReloadBeforeCallObjectNew_ElidesCleanly()
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;
        const ulong objectNewVa = 0x1200;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry1 = a.CreateLabel();
            var skip1 = a.CreateLabel();
            var retry2 = a.CreateLabel();
            var skip2 = a.CreateLabel();

            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            a.lea(AssemblerRegisters.rbx, AssemblerRegisters.__qword_ptr[tableVa]);
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx], AssemblerRegisters.rdx);
            a.mov(AssemblerRegisters.r10, AssemblerRegisters.rcx);
            a.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.je(skip1);
            a.mov(AssemblerRegisters.r11, AssemblerRegisters.rcx);
            a.shr(AssemblerRegisters.r11, 12);
            a.and(AssemblerRegisters.r11d, 0x1FFFFF);
            a.mov(AssemblerRegisters.edx, AssemblerRegisters.r11d);
            a.shr(AssemblerRegisters.rdx, 6);
            a.and(AssemblerRegisters.r11d, 63);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.Label(ref retry1);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r11);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100], AssemblerRegisters.rcx);
            a.jne(retry1);
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            a.Label(ref skip1);
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.r10 + 8], AssemblerRegisters.r8);
            a.test(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.je(skip2);
            a.lea(AssemblerRegisters.r8, AssemblerRegisters.__qword_ptr[AssemblerRegisters.r10 + 8]);
            a.shr(AssemblerRegisters.r8, 12);
            a.and(AssemblerRegisters.r8d, 0x1FFFFF);
            a.mov(AssemblerRegisters.edx, AssemblerRegisters.r8d);
            a.shr(AssemblerRegisters.rdx, 6);
            a.and(AssemblerRegisters.r8d, 63);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.Label(ref retry2);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100]);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.rcx, AssemblerRegisters.r8);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rbx + AssemblerRegisters.rdx * 8 + 0x100], AssemblerRegisters.rcx);
            a.jne(retry2);
            a.mov(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[flagVa]);
            a.Label(ref skip2);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.r10);
            a.call(objectNewVa);
            a.mov(AssemblerRegisters.rcx, AssemblerRegisters.rax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, callReads: _ => [Register.RCX], elideColdGuards: false);
            Assert.Equal(2, graph.ElidedGuards);
            Assert.Contains(0, graph.Elided); // hoisted flag load elided across call clobber
            Assert.Contains(1, graph.Elided); // hoisted table base load elided
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void BlockGraph_InlineWriteBarrier_DeadHoistedGlobals_ElidedOnlyWhenUnreferenced(bool readAfterBarrier)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;

        var instructions = Assemble64(baseVa, a =>
        {
            var retry = a.CreateLabel();
            var skip = a.CreateLabel();

            a.mov(AssemblerRegisters.ecx, AssemblerRegisters.__dword_ptr[flagVa]);
            a.lea(AssemblerRegisters.r15, AssemblerRegisters.__qword_ptr[tableVa]);
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi], AssemblerRegisters.rsi);
            a.test(AssemblerRegisters.ecx, AssemblerRegisters.ecx);
            a.je(skip);
            a.mov(AssemblerRegisters.r11, AssemblerRegisters.rdi);
            a.shr(AssemblerRegisters.r11, 12);
            a.and(AssemblerRegisters.r11d, 0x1FFFFF);
            a.mov(AssemblerRegisters.edx, AssemblerRegisters.r11d);
            a.shr(AssemblerRegisters.rdx, 6);
            a.and(AssemblerRegisters.r11d, 63);
            a.prefetchw(AssemblerRegisters.__qword_ptr[AssemblerRegisters.r15 + AssemblerRegisters.rdx * 8 + 0x100]);
            a.Label(ref retry);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.r15 + AssemblerRegisters.rdx * 8 + 0x100]);
            a.mov(AssemblerRegisters.r8, AssemblerRegisters.rax);
            a.bts(AssemblerRegisters.r8, AssemblerRegisters.r11);
            a.@lock.cmpxchg(AssemblerRegisters.__qword_ptr[AssemblerRegisters.r15 + AssemblerRegisters.rdx * 8 + 0x100], AssemblerRegisters.r8);
            a.jne(retry);
            a.Label(ref skip);
            if (readAfterBarrier)
                a.mov(AssemblerRegisters.eax, AssemblerRegisters.ecx);
            else
                a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.ret();
        });

        using var img = new TestCodeBinaryImage(baseVa, new byte[0x200], withWritableData: true);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(1, graph.ElidedGuards);
            Assert.Contains(1, graph.Elided); // dead lea r15, [table] elided
            Assert.Equal(!readAfterBarrier, graph.Elided.Contains(0)); // mov ecx, [flag] kept if read later
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void SysV_HelperPredicates_MatchPositiveAndRejectNegativeShapes()
    {
        // StaticFieldsLoad
        var sfPos = Assemble64(0x1000, a => { a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + 0xB8]); a.ret(); });
        var sfNeg = Assemble64(0x1000, a => { a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rcx + 0xB8]); a.ret(); });
        Assert.True(RuntimeHelperMap.IsStaticFieldsLoadInstructions(sfPos, 0xB8, NativeAbi.SysV));
        Assert.False(RuntimeHelperMap.IsStaticFieldsLoadInstructions(sfNeg, 0xB8, NativeAbi.SysV));

        // CheckedAdd
        var addPos = Assemble64(0x1000, a => { a.lea(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rsi]); a.ret(); });
        var addComm = Assemble64(0x1000, a => { a.lea(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rsi + AssemblerRegisters.rdi]); a.ret(); });
        var addNeg = Assemble64(0x1000, a => { a.lea(AssemblerRegisters.eax, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rcx + AssemblerRegisters.rdx]); a.ret(); });
        Assert.True(RuntimeHelperMap.IsCheckedAddInstructions(addPos, NativeAbi.SysV));
        Assert.True(RuntimeHelperMap.IsCheckedAddInstructions(addComm, NativeAbi.SysV));
        Assert.False(RuntimeHelperMap.IsCheckedAddInstructions(addNeg, NativeAbi.SysV));

        // NullCheckGate
        var ncPos = Assemble64(0x1000, a =>
        {
            var trap = a.CreateLabel();
            a.test(AssemblerRegisters.rdi, AssemblerRegisters.rdi);
            a.je(trap);
            a.ret();
            a.Label(ref trap);
            a.call(0x1200UL);
            a.int3();
        });
        Assert.True(RuntimeHelperMap.IsNullCheckGateInstructions(ncPos, va => va == 0x1200UL, Register.RDI));
        Assert.False(RuntimeHelperMap.IsNullCheckGateInstructions(ncPos, va => va == 0x1200UL, Register.RCX));

        // FixedSlotTailCall
        var fstPos = Assemble64(0x1000, a =>
        {
            a.mov(AssemblerRegisters.rdi, AssemblerRegisters.rsi);
            a.mov(AssemblerRegisters.rsi, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi]);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi + 0x138 + 3 * 16]);
            a.mov(AssemblerRegisters.rsi, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsi + 0x138 + 3 * 16 + 8]);
            a.jmp(AssemblerRegisters.rax);
        });
        Assert.True(RuntimeHelperMap.IsFixedSlotTailCallInstructions(fstPos, 0x138, NativeAbi.SysV, out var fixedSlot));
        Assert.Equal(3, fixedSlot);
        Assert.False(RuntimeHelperMap.IsFixedSlotTailCallInstructions(fstPos, 0x138, NativeAbi.Win64, out _));

        // ArrayElementStore (SysV: arr=rdi, idx=rsi, val=rdx)
        var aesPos = Assemble64(0x1000, a =>
        {
            var oob = a.CreateLabel();
            a.cmp(AssemblerRegisters.esi, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rdi + 0x18]);
            a.jae(oob);
            a.movsxd(AssemblerRegisters.rax, AssemblerRegisters.esi);
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi + AssemblerRegisters.rax * 8 + 0x20], AssemblerRegisters.rdx);
            a.ret();
            a.Label(ref oob);
            a.call(0x1300UL);
        });
        Assert.True(RuntimeHelperMap.IsArrayElementStoreInstructions(aesPos, 0x18, 0x20, NativeAbi.SysV));
        Assert.False(RuntimeHelperMap.IsArrayElementStoreInstructions(aesPos, 0x18, 0x20, NativeAbi.Win64));

        // SysVIsInst + canary trampoline unwrap
        var canaryTramp = Assemble64(0x1000, a =>
        {
            var fail = a.CreateLabel();
            a.push(AssemblerRegisters.rax);
            a.db(0x64, 0x48, 0x8B, 0x04, 0x25, 0x28, 0x00, 0x00, 0x00); // mov rax, fs:[0x28]
            a.mov(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp], AssemblerRegisters.rax);
            a.xor(AssemblerRegisters.edx, AssemblerRegisters.edx);
            a.call(0x1400UL);
            a.db(0x64, 0x48, 0x8B, 0x0C, 0x25, 0x28, 0x00, 0x00, 0x00); // mov rcx, fs:[0x28]
            a.cmp(AssemblerRegisters.__qword_ptr[AssemblerRegisters.rsp], AssemblerRegisters.rcx);
            a.jne(fail);
            a.pop(AssemblerRegisters.rcx);
            a.ret();
            a.Label(ref fail);
            a.call(0x1500UL);
        });
        Assert.True(RuntimeHelperMap.TryUnwrapSysVCanaryTrampoline(canaryTramp, out var targetVa));
        Assert.Equal(0x1400UL, targetVa);

        var isInstPos = Assemble64(0x1400, a =>
        {
            var isNull = a.CreateLabel();
            a.push(AssemblerRegisters.rbx);
            a.test(AssemblerRegisters.rdi, AssemblerRegisters.rdi);
            a.je(isNull);
            a.mov(AssemblerRegisters.rbx, AssemblerRegisters.rdi);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.__qword_ptr[AssemblerRegisters.rdi]);
            a.mov(AssemblerRegisters.rdi, AssemblerRegisters.rsi);
            a.mov(AssemblerRegisters.rsi, AssemblerRegisters.rax);
            a.call(0x1600UL);
            a.test(AssemblerRegisters.al, AssemblerRegisters.al);
            a.mov(AssemblerRegisters.ecx, 0);
            a.cmovne(AssemblerRegisters.rax, AssemblerRegisters.rbx);
            a.pop(AssemblerRegisters.rbx);
            a.ret();
            a.Label(ref isNull);
            a.xor(AssemblerRegisters.eax, AssemblerRegisters.eax);
            a.pop(AssemblerRegisters.rbx);
            a.ret();
        });
        Assert.True(RuntimeHelperMap.IsSysVIsInstInstructions(isInstPos));
        Assert.False(RuntimeHelperMap.IsSysVIsInstInstructions(addPos));

        // SysVClassInit
        var cinitPos = Assemble64(0x1000, a =>
        {
            var err = a.CreateLabel();
            a.push(AssemblerRegisters.rbx);
            a.mov(AssemblerRegisters.rbx, AssemblerRegisters.rdi);
            a.call(0x1700UL);
            a.mov(AssemblerRegisters.edi, AssemblerRegisters.__dword_ptr[AssemblerRegisters.rbx + 0xD8]);
            a.test(AssemblerRegisters.edi, AssemblerRegisters.edi);
            a.jne(err);
            a.mov(AssemblerRegisters.rax, AssemblerRegisters.rbx);
            a.pop(AssemblerRegisters.rbx);
            a.ret();
            a.Label(ref err);
            a.call(0x1800UL);
        });
        Assert.True(RuntimeHelperMap.IsSysVClassInitInstructions(cinitPos, 0xD8));
        Assert.False(RuntimeHelperMap.IsSysVClassInitInstructions(cinitPos, 0xD0));
    }

    [Fact]
    public void ElfRelocator_PltImportSymbols_ResolvesX64PltFromSyntheticFixture()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.ElfX64, new MetadataVersion(31));
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var elf = ElfBinaryImage.Load(build.BinaryPath, sink);
        var plt = elf.GetSymbols()
            .Where(s => s.Name is "sinf" or "cosf" or "fmodf")
            .OrderBy(s => s.Rva)
            .ToList();
        Assert.Equal(
            [("sinf", 0x1810UL), ("cosf", 0x1820UL), ("fmodf", 0x1830UL)],
            plt.Select(s => (s.Name, s.Rva)));
    }
}
