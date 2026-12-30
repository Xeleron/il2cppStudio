using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class Wave2StackAndStoreTests
{
    private const ulong BaseVa32 = 0x10001000UL;
    private const ulong BaseVa64 = 0x140001000UL;

    private static IReadOnlyList<Instruction> Assemble(int bitness, Action<Assembler> build)
    {
        var baseVa = bitness == 32 ? BaseVa32 : BaseVa64;
        var asm = new Assembler(bitness);
        build(asm);
        using var ms = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(ms), baseVa);
        var bytes = ms.ToArray();
        var decoder = Iced.Intel.Decoder.Create(bitness, bytes, baseVa);
        var list = new List<Instruction>();
        while (decoder.IP < baseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static BlockGraph MakeGraph(int bitness, IReadOnlyList<Instruction> ins)
    {
        using var image = new EmptyImage(bitness == 32);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        return new BlockGraph(ins, reg, returnReg: Register.RAX);
    }

    // ------------------------------------------------------------ StackSplitting

    [Fact]
    public void StackSplitting_Win64_SplitsDisjointReusedLocalFrameSlot()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var ins = Assemble(64, a =>
            {
                a.sub(rsp, 0x38);
                // Web 1: scalar int at [rsp+0x20] (canonical key = -0x18)
                a.mov(__dword_ptr[rsp + 0x20], eax);
                a.mov(ecx, __dword_ptr[rsp + 0x20]);
                // Web 2: disjoint Vector3/16B store at [rsp+0x20] after Web 1 is dead
                a.movups(__[rsp + 0x20], xmm0);
                a.movups(xmm1, __[rsp + 0x20]);
                a.add(rsp, 0x38);
                a.ret();
            });
            var graph = MakeGraph(64, ins);
            var map = StackSlotWebMap.Analyze(graph, pointerSize: 8);

            Assert.True(map.HasSplits);
            Assert.Equal(1, map.SplitWebCount);
            var keyWeb1Write = map.RemapKey(1, -0x18);
            var keyWeb1Read = map.RemapKey(2, -0x18);
            var keyWeb2Write = map.RemapKey(3, -0x18);
            var keyWeb2Read = map.RemapKey(4, -0x18);
            Assert.Equal(keyWeb1Write, keyWeb1Read);
            Assert.Equal(keyWeb2Write, keyWeb2Read);
            Assert.NotEqual(keyWeb1Write, keyWeb2Write);
            Assert.True(StackSlotWebMap.IsSplitSlotKey(keyWeb2Write));
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void StackSplitting_Win32_SplitsDisjointLocalSlots_AndPreservesIncomingParams()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            var ins = Assemble(32, a =>
            {
                a.sub(esp, 0x20);
                // Incoming param at [esp+0x24] (key = +4 >= 0) — MUST NOT split!
                a.mov(eax, __dword_ptr[esp + 0x24]);
                // Web 1 at [esp+0x08] (key = -0x18)
                a.mov(__dword_ptr[esp + 0x08], eax);
                a.mov(edx, __dword_ptr[esp + 0x08]);
                // Web 2 at [esp+0x08] (key = -0x18)
                a.mov(__dword_ptr[esp + 0x08], ecx);
                a.mov(eax, __dword_ptr[esp + 0x08]);
                a.add(esp, 0x20);
                a.ret();
            });
            var graph = MakeGraph(32, ins);
            var map = StackSlotWebMap.Analyze(graph, pointerSize: 4);

            Assert.True(map.HasSplits);
            Assert.Equal(4, map.RemapKey(1, 4));
            Assert.NotEqual(map.RemapKey(2, -0x18), map.RemapKey(4, -0x18));
            Assert.Equal(map.RemapKey(2, -0x18), map.RemapKey(3, -0x18));
            Assert.Equal(map.RemapKey(4, -0x18), map.RemapKey(5, -0x18));
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void StackSplitting_AbstractArm64_KeepsStructFieldsMerged_AndSplitsDisjointWebs()
    {
        // Simulates ARM64 frame accesses:
        //   Web 1: Vector3 at [-32..-20) written field-by-field and read as 12 bytes
        //   Web 2: Quaternion at [-32..-16) written after Web 1 is killed and read as 16 bytes
        SlotAccess[] accesses =
        [
            new(0, 10, -32, 4, IsWrite: true, IsAddressTaken: false),
            new(0, 11, -28, 4, IsWrite: true, IsAddressTaken: false),
            new(0, 12, -24, 4, IsWrite: true, IsAddressTaken: false),
            new(0, 13, -32, 12, IsWrite: false, IsAddressTaken: false),
            new(0, 14, -32, 16, IsWrite: true, IsAddressTaken: false),
            new(0, 15, -32, 16, IsWrite: false, IsAddressTaken: false),
        ];
        var map = StackSlotWebMap.AnalyzeAbstract(accesses, []);

        Assert.True(map.HasSplits);
        var w1x = map.RemapKey(10, -32);
        var w1y = map.RemapKey(11, -28);
        var w1z = map.RemapKey(12, -24);
        var w1r = map.RemapKey(13, -32);
        var w2w = map.RemapKey(14, -32);
        var w2r = map.RemapKey(15, -32);
        // Web 1's Vector3 fields stay contiguous relative to each other.
        Assert.Equal(w1x, w1r);
        Assert.Equal(w1x + 4, w1y);
        Assert.Equal(w1x + 8, w1z);
        // Web 2 is strictly disjoint from Web 1.
        Assert.NotEqual(w1x, w2w);
        Assert.Equal(w2w, w2r);
    }

    [Fact]
    public void StackSplitting_NegativeControls_AddressTaken_DiamondOverlap_AndIndexedFrame()
    {
        // 1. Address-taken slot (lea) must NOT split.
        var addrTaken = Assemble(64, a =>
        {
            a.sub(rsp, 0x38);
            a.lea(rcx, __[rsp + 0x20]);
            a.mov(__dword_ptr[rsp + 0x20], eax);
            a.mov(edx, __dword_ptr[rsp + 0x20]);
            a.mov(__dword_ptr[rsp + 0x20], ecx);
            a.mov(eax, __dword_ptr[rsp + 0x20]);
            a.add(rsp, 0x38);
            a.ret();
        });
        Assert.False(StackSlotWebMap.Analyze(MakeGraph(64, addrTaken), 8).HasSplits);

        // 2. Diamond join where both writes reach the same read must NOT split.
        SlotAccess[] diamond =
        [
            new(0, 1, -16, 4, IsWrite: true, IsAddressTaken: false),
            new(1, 2, -16, 4, IsWrite: true, IsAddressTaken: false),
            new(2, 3, -16, 4, IsWrite: false, IsAddressTaken: false),
        ];
        (int, int)[] edges = [(0, 2), (1, 2)];
        Assert.False(StackSlotWebMap.AnalyzeAbstract(diamond, edges).HasSplits);

        // 3. Indexed RSP access bails out conservatively.
        var indexed = Assemble(64, a =>
        {
            a.sub(rsp, 0x38);
            a.mov(__dword_ptr[rsp + rax * 4 + 0x10], ecx);
            a.mov(__dword_ptr[rsp + 0x20], eax);
            a.mov(edx, __dword_ptr[rsp + 0x20]);
            a.mov(__dword_ptr[rsp + 0x20], ecx);
            a.mov(eax, __dword_ptr[rsp + 0x20]);
            a.add(rsp, 0x38);
            a.ret();
        });
        Assert.False(StackSlotWebMap.Analyze(MakeGraph(64, indexed), 8).HasSplits);
    }

    // ------------------------------------------------------------ OverwrittenBytes

    [Fact]
    public void OverwrittenBytes_Slices16ByteStoreTo12ByteVector3_And8ByteStoreTo4ByteLeadOrTrail()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // 16-byte movups [rcx+0x10], xmm0 followed immediately by mov [rcx+0x1C], eax -> 12 surviving bytes [0..12)
            var ins16 = Assemble(64, a =>
            {
                a.movups(__[rcx + 0x10], xmm0);
                a.mov(__dword_ptr[rcx + 0x1C], eax);
                a.ret();
            });
            var g16 = MakeGraph(64, ins16);
            var slice16 = OverwrittenBytesAnalyzer.AnalyzeStore(g16, g16.Blocks[0], 0);
            Assert.NotNull(slice16);
            Assert.Equal(new SurvivingSlice(0, 12, FullyOverwritten: false), slice16!.Value);

            var f = new ModuleDefinition("W2", KnownCorLibs.SystemRuntime_v8_0_0_0).CorLibTypeFactory;
            var pf4 = new PackedFloat4Expr(new FloatExpr(1f, true), new FloatExpr(2f, true), new FloatExpr(3f, true), new FloatExpr(4f, true), f.Single);
            Assert.True(OverwrittenBytesAnalyzer.TryExtractThreeFloats(pf4, slice16.Value.ByteOffset, out var x, out var y, out var z));
            Assert.Equal(1f, Assert.IsType<FloatExpr>(x).Value);
            Assert.Equal(2f, Assert.IsType<FloatExpr>(y).Value);
            Assert.Equal(3f, Assert.IsType<FloatExpr>(z).Value);

            // 8-byte store with leading 4 bytes overwritten -> surviving [4..8)
            var ins8Lead = Assemble(64, a =>
            {
                a.mov(__qword_ptr[rcx + 0x10], rax);
                a.mov(__dword_ptr[rcx + 0x10], edx);
                a.ret();
            });
            var g8Lead = MakeGraph(64, ins8Lead);
            var sliceLead = OverwrittenBytesAnalyzer.AnalyzeStore(g8Lead, g8Lead.Blocks[0], 0);
            Assert.Equal(new SurvivingSlice(4, 4, FullyOverwritten: false), sliceLead);

            var pi = new PackedIntsExpr(new ConstExpr(10, ValueKind.I4), new ConstExpr(20, ValueKind.I4));
            Assert.True(OverwrittenBytesAnalyzer.TrySliceValue(pi, 8, 4, 4, out var hi));
            Assert.Equal(20, Assert.IsType<ConstExpr>(hi).Value);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void OverwrittenBytes_AbstractArm64_StpTailOverwrite_ComputesExactSurvivingMask()
    {
        // ARM64 `stp s0, s1, [x0, #0x10]` (8 bytes) followed by `str w1, [x0, #0x14]` (trailing 4 bytes overwritten)
        ReadOnlySpan<MemEvent> events = [new MemEvent(4, 4, IsWrite: true, SameBase: true, IsBarrier: false)];
        Assert.Equal((ushort)0x000F, OverwrittenBytesAnalyzer.ComputeSurvivingMask(0, 8, events));

        // Leading 4 bytes read before overwrite -> all 8 bytes still live!
        ReadOnlySpan<MemEvent> readBeforeOverwrite =
        [
            new MemEvent(4, 4, IsWrite: false, SameBase: true, IsBarrier: false),
            new MemEvent(4, 4, IsWrite: true, SameBase: true, IsBarrier: false),
        ];
        Assert.Equal((ushort)0x00FF, OverwrittenBytesAnalyzer.ComputeSurvivingMask(0, 8, readBeforeOverwrite));
    }

    [Fact]
    public void OverwrittenBytes_NegativeControls_ReadBeforeOverwrite_Call_Alias_AndBaseClobber()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // Intervening read of trailing bytes prevents trimming.
            var withRead = Assemble(64, a =>
            {
                a.movups(__[rcx + 0x10], xmm0);
                a.mov(edx, __dword_ptr[rcx + 0x1C]);
                a.mov(__dword_ptr[rcx + 0x1C], eax);
                a.ret();
            });
            var gRead = MakeGraph(64, withRead);
            Assert.Null(OverwrittenBytesAnalyzer.AnalyzeStore(gRead, gRead.Blocks[0], 0));

            // Intervening call acts as barrier.
            var withCall = Assemble(64, a =>
            {
                a.movups(__[rcx + 0x10], xmm0);
                a.call(BaseVa64 + 0x100);
                a.mov(__dword_ptr[rcx + 0x1C], eax);
                a.ret();
            });
            var gCall = MakeGraph(64, withCall);
            Assert.Null(OverwrittenBytesAnalyzer.AnalyzeStore(gCall, gCall.Blocks[0], 0));

            // Potential aliasing load through different base stops scan.
            var withAlias = Assemble(64, a =>
            {
                a.movups(__[rcx + 0x10], xmm0);
                a.mov(edx, __dword_ptr[rsi + 0x1C]);
                a.mov(__dword_ptr[rcx + 0x1C], eax);
                a.ret();
            });
            var gAlias = MakeGraph(64, withAlias);
            Assert.Null(OverwrittenBytesAnalyzer.AnalyzeStore(gAlias, gAlias.Blocks[0], 0));

            // Base register clobbered before overwrite stops scan.
            var withClobber = Assemble(64, a =>
            {
                a.movups(__[rcx + 0x10], xmm0);
                a.mov(rcx, rdx);
                a.mov(__dword_ptr[rcx + 0x1C], eax);
                a.ret();
            });
            var gClobber = MakeGraph(64, withClobber);
            Assert.Null(OverwrittenBytesAnalyzer.AnalyzeStore(gClobber, gClobber.Blocks[0], 0));
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void StackSplitting_Win32_EbpRelativeFrame_AndOverwrittenSubLane_WorkCleanly()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win32;
        try
        {
            // EBP-relative Win32 frame with two disjoint lifetimes at [ebp-0x10].
            var ins = Assemble(32, a =>
            {
                a.push(ebp);
                a.mov(ebp, esp);
                a.sub(esp, 0x20);
                a.mov(__dword_ptr[ebp - 0x10], eax);
                a.mov(ecx, __dword_ptr[ebp - 0x10]);
                a.mov(__dword_ptr[ebp - 0x10], edx);
                a.mov(eax, __dword_ptr[ebp - 0x10]);
                a.add(esp, 0x20);
                a.pop(ebp);
                a.ret();
            });
            var graph = MakeGraph(32, ins);
            var map = StackSlotWebMap.Analyze(graph, pointerSize: 4);
            Assert.True(map.HasSplits);
            // Canonical key of [ebp-0x10] when ebp == esp+0x20 (after push ebp, rspDelta=4, fpDelta=4): -0x14.
            var k1 = map.RemapKey(3, -0x14);
            var k2 = map.RemapKey(5, -0x14);
            Assert.NotEqual(k1, k2);
            Assert.Equal(k1, map.RemapKey(4, -0x14));
            Assert.Equal(k2, map.RemapKey(6, -0x14));

            // Decomposed 16B PackedFloat4Expr store whose trailing 4B lane [12..16) is immediately overwritten:
            // OperandWriter must suppress the NativeIntrinsics.Stmt fallback for lane 3!
            var storeIns = Assemble(32, a =>
            {
                a.movups(__[ecx + 0x10], xmm0);
                a.mov(__dword_ptr[ecx + 0x1C], eax);
                a.ret();
            });
            var storeGraph = MakeGraph(32, storeIns);
            var module = new ModuleDefinition("W2SubLane", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var f = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, f);
            var slots = new StructSlotTable(regs);
            using var image = new EmptyImage(is32: true);
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var writer = new OperandWriter(regs, slots, mem) { StoreContext = (storeGraph, storeGraph.Blocks[0], 0) };
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var pf4 = new PackedFloat4Expr(
                new FloatExpr(1f, true), new FloatExpr(2f, true),
                new FloatExpr(3f, true), new FloatExpr(4f, true), f.Single);
            regs.Set(Register.ECX, new NativeExpr("obj", ValueKind.Ref));
            writer.Write(ctx, storeIns[0], pf4);
            // Only lanes 0..2 fail (no metadata for `obj`), NOT lane 3 (bytes 12..16 are overwritten)!
            Assert.Equal(3, writer.Fallbacks);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void StackSplitting_LeaAtStructBase_PoisonsTrailingStructFields()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // lea rdx, [rsp+0x70] takes the address of a struct base (e.g. Vector3/Matrix4x4):
            // trailing fields at [rsp+0x78] and [rsp+0x80] (outside pointerSize=8!) must NOT split.
            var ins = Assemble(64, a =>
            {
                a.sub(rsp, 0xA0);
                a.lea(rdx, __[rsp + 0x70]);
                a.mov(__dword_ptr[rsp + 0x78], eax);
                a.mov(ecx, __dword_ptr[rsp + 0x78]);
                a.mov(__dword_ptr[rsp + 0x78], edx);
                a.mov(eax, __dword_ptr[rsp + 0x78]);
                a.mov(__dword_ptr[rsp + 0x80], eax);
                a.mov(ecx, __dword_ptr[rsp + 0x80]);
                a.mov(__dword_ptr[rsp + 0x80], edx);
                a.mov(eax, __dword_ptr[rsp + 0x80]);
                a.add(rsp, 0xA0);
                a.ret();
            });
            Assert.False(StackSlotWebMap.Analyze(MakeGraph(64, ins), 8).HasSplits);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void StackSplitting_OutgoingCallArgs_AndWriteOnlyWebs_NeverSplit()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var outgoing = Assemble(64, a =>
            {
                a.sub(rsp, 0x80);
                a.mov(__dword_ptr[rsp + 0x20], eax);
                a.call(BaseVa64 + 0x200);
                a.mov(__dword_ptr[rsp + 0x20], ecx);
                a.call(BaseVa64 + 0x200);
                a.add(rsp, 0x80);
                a.ret();
            });
            Assert.False(StackSlotWebMap.Analyze(MakeGraph(64, outgoing), 8).HasSplits);

            // Abstract: write-only second web (no read) must NOT split from a def-use web.
            SlotAccess[] writeOnly =
            [
                new(0, 1, -16, 4, IsWrite: true, IsAddressTaken: false),
                new(0, 2, -16, 4, IsWrite: false, IsAddressTaken: false),
                new(0, 3, -16, 4, IsWrite: true, IsAddressTaken: false),
            ];
            Assert.False(StackSlotWebMap.AnalyzeAbstract(writeOnly, []).HasSplits);
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void StackSplitting_MultiByteWrite_RemapsAllSubLaneOffsets()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // Web 1: 16B write/read at [rsp+0x70].
            // Web 2: 16B write at [rsp+0x70], followed by 4B sub-lane reads at +4, +8, +12.
            var ins = Assemble(64, a =>
            {
                a.sub(rsp, 0xA0);
                a.movups(__[rsp + 0x70], xmm0);
                a.movups(xmm1, __[rsp + 0x70]);
                a.movups(__[rsp + 0x70], xmm2);
                a.movss(xmm3, __dword_ptr[rsp + 0x74]);
                a.movss(xmm4, __dword_ptr[rsp + 0x78]);
                a.movss(xmm5, __dword_ptr[rsp + 0x7C]);
                a.add(rsp, 0xA0);
                a.ret();
            });
            var graph = MakeGraph(64, ins);
            var map = StackSlotWebMap.Analyze(graph, pointerSize: 8);
            Assert.True(map.HasSplits);

            // Key of [rsp+0x70] at rspDelta=0xA0 is -0x30.
            var w1Base = map.RemapKey(1, -0x30);
            var w2Base = map.RemapKey(3, -0x30);
            Assert.NotEqual(w1Base, w2Base);
            // Every sub-lane offset of the 16B write (idx=3) must remap identically to the 4B reads (idx=4,5,6).
            Assert.Equal(w2Base + 4, map.RemapKey(3, -0x2C));
            Assert.Equal(w2Base + 8, map.RemapKey(3, -0x28));
            Assert.Equal(w2Base + 12, map.RemapKey(3, -0x24));
            Assert.Equal(w2Base + 4, map.RemapKey(4, -0x2C));
            Assert.Equal(w2Base + 8, map.RemapKey(5, -0x28));
            Assert.Equal(w2Base + 12, map.RemapKey(6, -0x24));
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    [Fact]
    public void OperandAccess_CmpReadAndRmw_KeepWebsMerged_AndBlockTrimming()
    {
        var prev = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // cmp reads through operand 0: the second write must not
            // split away from the value cmp observed.
            var cmpIns = Assemble(64, a =>
            {
                a.sub(rsp, 0x38);
                a.mov(__dword_ptr[rsp + 0x20], eax);
                a.cmp(__dword_ptr[rsp + 0x20], 0);
                a.mov(__dword_ptr[rsp + 0x20], ecx);
                a.mov(eax, __dword_ptr[rsp + 0x20]);
                a.add(rsp, 0x38);
                a.ret();
            });
            var cmpMap = StackSlotWebMap.Analyze(MakeGraph(64, cmpIns), 8);
            // cmp (idx 2) reads web 1: same key as first write (idx 1),
            // different from the second lifetime (idx 3/4).
            Assert.Equal(cmpMap.RemapKey(1, -0x18), cmpMap.RemapKey(2, -0x18));
            Assert.NotEqual(cmpMap.RemapKey(2, -0x18), cmpMap.RemapKey(3, -0x18));

            // Read-modify-write reads the old web before writing.
            var rmwIns = Assemble(64, a =>
            {
                a.sub(rsp, 0x38);
                a.mov(__dword_ptr[rsp + 0x20], eax);
                a.add(__dword_ptr[rsp + 0x20], 1);
                a.mov(ecx, __dword_ptr[rsp + 0x20]);
                a.add(rsp, 0x38);
                a.ret();
            });
            Assert.False(StackSlotWebMap.Analyze(MakeGraph(64, rmwIns), 8).HasSplits);

            // cmp between store and overwrite observes trailing bytes.
            var cmpStore = Assemble(64, a =>
            {
                a.movups(__[rcx + 0x10], xmm0);
                a.cmp(__dword_ptr[rcx + 0x1C], 0);
                a.mov(__dword_ptr[rcx + 0x1C], eax);
                a.ret();
            });
            var gCmp = MakeGraph(64, cmpStore);
            Assert.Null(OverwrittenBytesAnalyzer.AnalyzeStore(gCmp, gCmp.Blocks[0], 0));

            // RMW candidate is not a pure store.
            var rmwStore = Assemble(64, a =>
            {
                a.add(__qword_ptr[rcx + 0x10], rax);
                a.mov(__dword_ptr[rcx + 0x14], edx);
                a.ret();
            });
            var gRmw = MakeGraph(64, rmwStore);
            Assert.Null(OverwrittenBytesAnalyzer.AnalyzeStore(gRmw, gRmw.Blocks[0], 0));
        }
        finally { ArgumentLocations.Abi = prev; }
    }

    private sealed class EmptyImage(bool is32) : IBinaryImage
    {
        public string Path => is32 ? "empty32.dll" : "empty64.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => is32 ? CpuArchitecture.X86 : CpuArchitecture.X64;
        public bool Is64Bit => !is32;
        public ulong ImageBase => is32 ? 0x10000000UL : 0x140000000UL;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
