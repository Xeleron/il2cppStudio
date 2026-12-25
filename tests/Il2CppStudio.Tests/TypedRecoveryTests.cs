using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Registration;
using BindingFlags = System.Reflection.BindingFlags;
using AsmResolver.DotNet.Signatures;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures for typed-recovery / guard-elision reconstruction rules
/// (docs/reconstruction-rules.md). Generic shapes only: a flag cell at 0x1100, a
/// metadata-usage cell at 0x1110 and an identified metadata-init helper at 0x1200.
/// </summary>
public sealed class TypedRecoveryTests
{
    private sealed class TestCodeBinaryImage(ulong imageBase, byte[] data) : IBinaryImage
    {
        private readonly List<BinarySection> _sections =
        [
            new(".text", 0, (ulong)data.Length, 0, (uint)data.Length, IsExecutable: true, IsWritable: false, IsReadable: true),
        ];
        public string Path => "fixture.dll";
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

    private static BlockGraph GuardGraph(string hex)
    {
        const ulong imageBase = 0x1000;
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        var img = new TestCodeBinaryImage(imageBase, code);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        ((Dictionary<ulong, MetadataUsage>)reg.MetadataUsages)[0x1110] =
            new MetadataUsage(0, MetadataUsageKind.TypeInfo, 0);
        return new BlockGraph(instructions, reg,
            va => va == 0x1200 ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown);
    }

    private static BlockGraph GuardGraphWin64(string hex)
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try { return GuardGraph(hex); }
        finally { ArgumentLocations.Abi = previousAbi; }
    }

    // xor r8d,r8d / cmp byte [flag],r8b / jne end / lea rcx,[usage] / call init /
    // lock or [rsp],r8d / mov byte [flag],1 / end: ret
    private const string RegisterFenceGuard =
        "4531C0443805F60000007518488D0DFD000000E8E8010000F044090424C605DC00000001C3";

    [Fact]
    public void MetadataGuard_RegisterFormFence_Elides()
    {
        var graph = GuardGraphWin64(RegisterFenceGuard);
        Assert.Equal(1, graph.ElidedGuards);
    }

    [Fact]
    public void MetadataGuard_NonLockedOrToStack_Declines()
    {
        // Same shape with the lock prefix replaced by a nop: a plain OR into the
        // stack slot is a real read-modify-write, not the fence idiom.
        var graph = GuardGraphWin64(RegisterFenceGuard.Replace("F044090424", "9044090424"));
        Assert.Equal(0, graph.ElidedGuards);
    }

    [Fact]
    public void MetadataGuard_FenceAtNonZeroStackDisplacement_Declines()
    {
        // lock or [rsp+8],r8d touches a live argument slot, not dead scratch.
        var graph = GuardGraphWin64(
            "4531C0443805F60000007519488D0DFD000000E8E8010000F04409442408C605DB00000001C3");
        Assert.Equal(0, graph.ElidedGuards);
    }

    // cmp byte [flag],0 / movss xmm0,[const] / unpcklps xmm0,xmm0 / jne end /
    // lea rcx,[usage] / call init / mov byte [flag],1 / end: ret
    private const string InterleavedSseGuard =
        "803DF900000000F30F1005110100000F14C07513488D0DF5000000E8E0010000C605D900000001C3";

    [Fact]
    public void MetadataGuard_InterleavedFlagPreservingSse_ElidesAndKeepsSse()
    {
        var graph = GuardGraphWin64(InterleavedSseGuard);
        Assert.Equal(1, graph.ElidedGuards);
        // The interleaved SSE instructions (indices 1 and 2) execute on both
        // paths and must survive the elision.
        Assert.DoesNotContain(1, graph.Elided);
        Assert.DoesNotContain(2, graph.Elided);
    }

    // movzx eax, byte [flag] / test eax,eax / jne end / lea rcx,[usage] /
    // call init / mov rax,[usage] / mov byte [flag],1 / end: ret
    private const string LoadTestGuard =
        "0FB605F900000085C0751A488D0DFE000000E8E9010000488B05F2000000C605DB00000001C3";

    [Fact]
    public void MetadataGuard_LoadTestForm_ElidesAndKeepsUsageLoad()
    {
        var graph = GuardGraphWin64(LoadTestGuard);
        Assert.Equal(1, graph.ElidedGuards);
        // The usage load (index 5) is the value the guarded path produces and
        // must survive; guard, test, branch, init pair and flag store elide.
        Assert.DoesNotContain(5, graph.Elided);
        Assert.Contains(0, graph.Elided);
        Assert.Contains(1, graph.Elided);
        Assert.Contains(6, graph.Elided);
    }

    [Fact]
    public void MetadataGuard_LoadTestRegisterMismatch_Declines()
    {
        // test ebx,ebx does not test the loaded flag value.
        var graph = GuardGraphWin64(LoadTestGuard.Replace("85C0", "85DB"));
        Assert.Equal(0, graph.ElidedGuards);
    }

    [Fact]
    public void MetadataGuard_InterleavedFlagLoad_Declines()
    {
        // movzx eax, byte [flag] between compare and branch observes the flag
        // cell whose store the elision would delete.
        var graph = GuardGraphWin64(
            "803DF9000000000FB605F2000000909090907513488D0DF5000000E8E0010000C605D900000001C3");
        Assert.Equal(0, graph.ElidedGuards);
    }

    private static (NewObjExpr Pending, LocalExpr Receiver, MarkerExpr Method) DelegateFixture()
    {
        var module = new ModuleDefinition("Fixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var multicast = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System", "MulticastDelegate");
        var delegateDef = new TypeDefinition("Fixture", "WidgetHandler", TypeAttributes.Public, multicast);
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var pending = new NewObjExpr(delegateDef.ToTypeSignature(false), delegateDef, regs);
        var receiver = new LocalExpr(new CilLocalVariable(module.CorLibTypeFactory.Object));
        var method = new MarkerExpr(MarkerKind.MethodInfo, 3, "method",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, 3));
        return (pending, receiver, method);
    }

    [Fact]
    public void DelegateCtorShape_FoldedCandidatesWithPendingAllocation_Proven()
    {
        var (pending, receiver, method) = DelegateFixture();
        Assert.True(CallDispatcher.DelegateCtorShapeProven(
            pending, receiver, method, new ConstExpr(0, ValueKind.I4),
            candidatesAllDelegateCtors: true, methodIsStatic: false));
        Assert.True(CallDispatcher.DelegateCtorShapeProven(
            pending, new ConstExpr(0, ValueKind.I8), method, new ConstExpr(0, ValueKind.I4),
            candidatesAllDelegateCtors: true, methodIsStatic: true));
    }

    [Theory]
    [InlineData("candidate-not-delegate-ctor")]
    [InlineData("nonzero-fourth")]
    [InlineData("static-with-receiver")]
    [InlineData("instance-with-null-receiver")]
    [InlineData("native-receiver")]
    [InlineData("wrong-marker-kind")]
    public void DelegateCtorShape_ObligationViolated_Declines(string variant)
    {
        var (pending, receiver, method) = DelegateFixture();
        var proven = variant switch
        {
            "candidate-not-delegate-ctor" => CallDispatcher.DelegateCtorShapeProven(
                pending, receiver, method, new ConstExpr(0, ValueKind.I4), false, false),
            "nonzero-fourth" => CallDispatcher.DelegateCtorShapeProven(
                pending, receiver, method, new ConstExpr(1, ValueKind.I4), true, false),
            "static-with-receiver" => CallDispatcher.DelegateCtorShapeProven(
                pending, receiver, method, new ConstExpr(0, ValueKind.I4), true, true),
            "instance-with-null-receiver" => CallDispatcher.DelegateCtorShapeProven(
                pending, new ConstExpr(0, ValueKind.I8), method, new ConstExpr(0, ValueKind.I4), true, false),
            "native-receiver" => CallDispatcher.DelegateCtorShapeProven(
                pending, new NativeExpr("rbx"), method, new ConstExpr(0, ValueKind.I4), true, false),
            _ => CallDispatcher.DelegateCtorShapeProven(
                pending, receiver,
                new MarkerExpr(MarkerKind.TypeInfo, 3, "type",
                    usage: new MetadataUsage(0, MetadataUsageKind.TypeInfo, 3)),
                new ConstExpr(0, ValueKind.I4), true, false),
        };
        Assert.False(proven);
    }

    [Fact]
    public void ByvalArgKlass_ExactDescriptorOffset_Proven()
    {
        var klass = new MarkerExpr(MarkerKind.Klass, 5, "klass");
        var arg = new BinaryExpr(CilOpCodes.Add, klass, new ConstExpr(32, ValueKind.I8), ValueKind.I8);
        Assert.Same(klass, RuntimeHelperEmitter.ByvalArgKlass(arg, pointerSize: 8));
        var arg32 = new BinaryExpr(CilOpCodes.Add, klass, new ConstExpr(16, ValueKind.I4), ValueKind.I4);
        Assert.Same(klass, RuntimeHelperEmitter.ByvalArgKlass(arg32, pointerSize: 4));
    }

    [Theory]
    [InlineData(0)]
    [InlineData(8)]
    [InlineData(40)]
    public void ByvalArgKlass_WrongOffset_Declines(long offset)
    {
        var klass = new MarkerExpr(MarkerKind.Klass, 5, "klass");
        var arg = new BinaryExpr(CilOpCodes.Add, klass, new ConstExpr(offset, ValueKind.I8), ValueKind.I8);
        Assert.Null(RuntimeHelperEmitter.ByvalArgKlass(arg, pointerSize: 8));
    }

    [Fact]
    public void ByvalArgKlass_UnprovenBase_Declines()
    {
        var native = new BinaryExpr(CilOpCodes.Add, new NativeExpr("rax"),
            new ConstExpr(32, ValueKind.I8), ValueKind.I8);
        Assert.Null(RuntimeHelperEmitter.ByvalArgKlass(native, pointerSize: 8));
        Assert.Null(RuntimeHelperEmitter.ByvalArgKlass(new NativeExpr("rax"), pointerSize: 8));
        Assert.Null(RuntimeHelperEmitter.ByvalArgKlass(null, pointerSize: 8));
    }

    [Theory]
    [InlineData(true, true, true)]    // proven stelem over a reference array: elides
    [InlineData(false, true, true)]   // no stelem proof but proven array type: emits isinst of the element type
    [InlineData(true, false, false)]  // base is not an array: declines even when claimed proven
    public void IsInstElementClass_OnlyElidesWithStelemProof(bool stelemProven, bool arrayBase, bool handled)
    {
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);
        const ulong helper = 0x1000;
        var map = new RuntimeHelperMap();
        typeof(RuntimeHelperMap).GetMethod("Add", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(map, [helper, RuntimeHelperKind.IsInst, "fixture", 2]);
        var emitter = new RuntimeHelperEmitter(map, null!, module, regs, null!);
        var value = new LocalExpr(regs.NewLocal(corlib.Object));
        var array = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(corlib.Object)));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            regs.Set(Register.RCX, value);
            regs.Set(Register.RDX, new MarkerExpr(MarkerKind.ElementClass, 0, "element_class",
                arrayBase ? array : value));
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var outcome = emitter.Emit(ctx, helper, resultNullTested: true, stelemProven: stelemProven);
            Assert.Equal(handled ? HelperOutcome.Handled : HelperOutcome.NotHandled, outcome);
            if (handled && stelemProven)
            {
                Assert.Same(value, regs.Get(Register.RAX));
                Assert.Empty(body.Instructions);
            }
            if (handled && !stelemProven)
            {
                // Not elided: a real isinst of the proven element type is emitted.
                Assert.Contains(body.Instructions, i => i.OpCode.Code == CilCode.Isinst);
            }
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    // Value dereferenced before the check (proven non-null), bounds guard, then
    // the precomputed byte-offset store mov [off+arr],value with off=(idx+4)*8.
    [InlineData("deref-offset-store", true)]
    // Same shape without the dereference: the null case is unaccounted, declines.
    [InlineData("no-nonnull-proof", false)]
    // Offset chain proves (idx+5)*8, not the element address: declines.
    [InlineData("wrong-offset", false)]
    // Value null-tested to a throwing path before the check, direct element store.
    [InlineData("null-test-throw", true)]
    public void IsInstStelemProof_NonNullValueAndOffsetStore(string variant, bool proven)
    {
        const ulong imageBase = 0x1000;
        var code = Convert.FromHexString(variant == "null-test-throw"
            // test r14,r14; je throw; mov rdx,[rbx]; mov rcx,r14; mov rdx,[rdx+40h];
            // call isinst; test rax,rax; je throw; mov [rbx+rbp*8+20h],r14; ret; throw: int3
            ? "4D85F6741A" + "488B13" + "4C89F1" + "488B5240" + "E8EC0F0000"
                + "4885C07406" + "4C8974EB20" + "C3" + "E8DC1F0000CC"
            // mov [r14+14h],eax (or nop); test rbx,rbx; je throw; mov rdx,[rbx];
            // mov rcx,r14; mov rdx,[rdx+40h]; call isinst; test rax,rax; je throw;
            // cmp ebp,[rbx+18h]; jae throw; movsxd r15,ebp; add r15,4 (or 5);
            // shl r15,3; mov [r15+rbx],r14; ret; throw: int3
            : (variant == "no-nonnull-proof" ? "0F1F4000" : "41894614")
                + "4885DB7429" + "488B13" + "4C89F1" + "488B5240" + "E8E80F0000"
                + "4885C07415" + "3B6B18" + "7310" + "4C63FD"
                + (variant == "wrong-offset" ? "4983C705" : "4983C704")
                + "49C1E703" + "4D89341F" + "C3" + "E8AB1F0000CC");
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var img = new TestCodeBinaryImage(imageBase, code);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);
        var value = new LocalExpr(regs.NewLocal(corlib.Object));
        var array = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(corlib.Object)));
        regs.Set(Register.RCX, value);
        regs.Set(Register.RDX, new MarkerExpr(MarkerKind.ElementClass, 0, "element_class", array));
        regs.Set(Register.RBX, array);
        regs.Set(Register.R14, value);
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, registration);
            var lifter = new BlockLifter(graph, regs, null!, null!, null!, null!, _ => false,
                helperKind: va => va == 0x2000 ? RuntimeHelperKind.IsInst : va == 0x3000 ? RuntimeHelperKind.ThrowHelper : RuntimeHelperKind.Unknown);
            var callIndex = instructions.FindIndex(ins => ins.FlowControl == FlowControl.Call);
            var block = graph.Blocks.Single(b => callIndex >= b.Start && callIndex < b.End);
            Assert.Equal(proven, lifter.IsInstStelemProven(block, callIndex, instructions[callIndex]));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void StringCharLoad_RecoversIndexer_AndDeclinesWrongShapes()
    {
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib);
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var str = new LocalExpr(regs.NewLocal(corlib.String));
        var index = new LocalExpr(regs.NewLocal(corlib.Int32));

        // movzx eax, word [str + index*2 + 0x14] is string[index].
        var recovered = Assert.IsType<StringCharExpr>(mem.Load(str, index, scale: 2, disp: 0x14, size: 2));
        Assert.Same(str, recovered.String);
        Assert.Same(index, recovered.Index);
        // Constant index folds into the displacement: [str + 0x1A] is string[3].
        var constant = Assert.IsType<StringCharExpr>(mem.Load(str, null, scale: 1, disp: 0x1A, size: 2));
        Assert.Equal(3, Assert.IsType<ConstExpr>(constant.Index).Value);
        // Wrong scale, wrong displacement, wrong size, and a non-string base decline.
        Assert.Null(mem.Load(str, index, scale: 4, disp: 0x14, size: 2));
        Assert.Null(mem.Load(str, index, scale: 2, disp: 0x10, size: 2));
        Assert.Null(mem.Load(str, index, scale: 2, disp: 0x14, size: 4));
        var obj = new LocalExpr(regs.NewLocal(corlib.Object));
        Assert.Null(mem.Load(obj, index, scale: 2, disp: 0x14, size: 2));
    }

    [Fact]
    public void MetadataGuard_InterleavedFlagModifyingInstruction_Declines()
    {
        // add eax,1 between compare and branch destroys the compare result.
        var graph = GuardGraphWin64(
            "803DF90000000083C00190909090909090907513488D0DF5000000E8E0010000C605D900000001C3");
        Assert.Equal(0, graph.ElidedGuards);
    }
}
