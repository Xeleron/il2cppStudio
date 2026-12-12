using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class SharedIrPassesTests
{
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
    public void Arm64Fixture_DecompilesVectorAndBranchMethodsCleanly_WhenPresent()
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        if (root is null) Assert.Skip("Repository root not found.");
        var arm64Dir = Path.Combine(root, "testdata", "template il2cpp 6000.3 win arm64");
        if (!Directory.Exists(arm64Dir)) Assert.Skip($"ARM64 fixture not found at '{arm64Dir}'.");

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(arm64Dir, sink, new WorkspaceOptions { SubstituteBcl = true, UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);

        var cameraType = ws.FindTypes("CameraScript").Single();
        var lateUpdate = cameraType.Methods.First(m => m.Name == "LateUpdate");
        var cs = ws.Render(cameraType, lateUpdate, CodeView.CSharp);
        Assert.Contains("LateUpdate", cs);
        Assert.DoesNotContain("Unsupported", cs);
        Assert.False(sink.HasErrors);
    }
}
