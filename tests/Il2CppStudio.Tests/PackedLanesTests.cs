using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Xunit;

namespace Il2CppStudio.Tests;

public sealed class PackedLanesTests
{
    private static (ModuleDefinition Module, CilMethodBody Body, RegisterTracker Regs, StructSlotTable Slots,
        OperandReader Reader, OperandWriter Writer, ScalarIdioms Idioms, EmitContext Ctx) NewFixture()
    {
        var module = new ModuleDefinition("PackedLanes", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, corlib) { RspDelta = 64 };
        var slots = new StructSlotTable(regs);
        var reader = new OperandReader(regs, slots, null!, null!, corlib);
        var writer = new OperandWriter(regs, slots, null!);
        var idioms = new ScalarIdioms(regs, reader, writer, corlib, null!, null!);
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        return (module, body, regs, slots, reader, writer, idioms, ctx);
    }

    private static Instruction Decode(params byte[] code)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        decoder.Decode(out var ins);
        return ins;
    }

    private static NativeBlock NewBlock(ulong va = 0x1000) => new() { Start = 0, End = 1, Va = va };

    [Fact]
    public void ReadStack_SixteenBytePointerAndLength_PreservesAllLanes()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, _, reader, _, _, _) = NewFixture();
            var ptrLocal = regs.NewLocal(new PointerTypeSignature(module.CorLibTypeFactory.Byte));
            var ptr = new LocalExpr(ptrLocal);
            var len = new ConstExpr(12, ValueKind.I4);
            var pad = new ConstExpr(0, ValueKind.I4);
            var key = regs.SlotKey(0x20);

            regs.SetSlot(key, ptr, 8);
            regs.SetSlot(key + 8, len, 4);
            regs.SetSlot(key + 12, pad, 4);

            var read = Assert.IsType<PackedLanesExpr>(reader.ReadStack(key, 16));
            Assert.Equal(16, read.TotalSize);
            Assert.Equal(3, read.Parts.Count);
            Assert.Equal(new PackedLane(0, 8, ptr), read.Parts[0]);
            Assert.Equal(new PackedLane(8, 4, len), read.Parts[1]);
            Assert.Equal(new PackedLane(12, 4, pad), read.Parts[2]);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void ReadStack_SixteenByteAddressExpr_PreservesPointerLaneWithoutGuessingLength()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, _, reader, _, _, _) = NewFixture();
            var local = regs.NewLocal(module.CorLibTypeFactory.Int32);
            var addr = new AddressExpr(new LocalExpr(local));
            var key = regs.SlotKey(0x20);
            regs.SetSlot(key, addr, 8);

            var read = Assert.IsType<PackedLanesExpr>(reader.ReadStack(key, 16));
            Assert.Single(read.Parts);
            Assert.Equal(0, read.Parts[0].Offset);
            Assert.Equal(8, read.Parts[0].Width);
            Assert.Same(addr, read.Parts[0].Value);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void ReadStack_SixteenByteWithOverlappingInteriorSlot_DeclinesInsteadOfGuessing()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, _, regs, _, reader, _, _, _) = NewFixture();
            var key = regs.SlotKey(0x20);
            regs.SetSlot(key, new ConstExpr(0x1000, ValueKind.I8), 8);
            regs.SetSlot(key + 4, new ConstExpr(7, ValueKind.I4), 4);
            regs.SetSlot(key + 8, new ConstExpr(12, ValueKind.I4), 4);

            var read = reader.ReadStack(key, 16);
            Assert.IsNotType<PackedLanesExpr>(read);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void Write_PackedLanesSelfAndCrossCopy_PreservesWidthsAndClearsStaleBytes()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, _, reader, writer, _, ctx) = NewFixture();
            var ptr = new LocalExpr(regs.NewLocal(new PointerTypeSignature(module.CorLibTypeFactory.Byte)));
            var len = new ConstExpr(42, ValueKind.I4);
            var srcKey = regs.SlotKey(0x20);
            var dstKey = regs.SlotKey(0x30);

            regs.SetSlot(srcKey, ptr, 8);
            regs.SetSlot(srcKey + 8, len, 4);
            regs.SetSlot(dstKey + 12, new ConstExpr(99, ValueKind.I4), 4);

            var loaded = Assert.IsType<PackedLanesExpr>(reader.ReadStack(srcKey, 16));
            // movdqa [rsp+30h], xmm0
            var storeDst = Decode(0x66, 0x0F, 0x7F, 0x44, 0x24, 0x30);
            writer.Write(ctx, storeDst, loaded);

            Assert.Same(ptr, regs.GetSlot(dstKey));
            Assert.Equal(8, regs.GetSlotWidth(dstKey));
            Assert.Same(len, regs.GetSlot(dstKey + 8));
            Assert.Equal(4, regs.GetSlotWidth(dstKey + 8));
            Assert.Null(regs.GetSlot(dstKey + 12));

            // Self copy: movdqa [rsp+20h], xmm0
            var storeSelf = Decode(0x66, 0x0F, 0x7F, 0x44, 0x24, 0x20);
            writer.Write(ctx, storeSelf, loaded);

            Assert.Same(ptr, regs.GetSlot(srcKey));
            Assert.Equal(8, regs.GetSlotWidth(srcKey));
            Assert.Same(len, regs.GetSlot(srcKey + 8));
            Assert.Equal(4, regs.GetSlotWidth(srcKey + 8));
            Assert.Null(regs.GetSlot(srcKey + 12));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void Write_PackedLanesWithMismatchedSize_OnlyExtractsExactLane0()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, _, regs, _, _, writer, _, ctx) = NewFixture();
            var ptr = new ConstExpr(0x2000, ValueKind.I8);
            var len = new ConstExpr(9, ValueKind.I4);
            var packed = new PackedLanesExpr([new(0, 8, ptr), new(8, 4, len)], 16);

            // movq [rsp+20h], xmm0 (8 bytes: exact lane 0)
            writer.Write(ctx, Decode(0x66, 0x0F, 0xD6, 0x44, 0x24, 0x20), packed);
            Assert.Same(ptr, regs.GetSlot(regs.SlotKey(0x20)));
            Assert.Equal(8, regs.GetSlotWidth(regs.SlotKey(0x20)));

            // movd [rsp+28h], xmm0 (4 bytes: width mismatch against 8-byte lane 0)
            writer.Write(ctx, Decode(0x66, 0x0F, 0x7E, 0x44, 0x24, 0x28), packed);
            Assert.IsType<NativeExpr>(regs.GetSlot(regs.SlotKey(0x28)));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void Write_InteriorStackOverwrite_InvalidatesEarlierScalar()
    {
        var (_, _, regs, _, _, writer, _, ctx) = NewFixture();
        var key = regs.SlotKey(0x20);
        regs.SetSlot(key, new ConstExpr(0x1122334455667788, ValueKind.I8), 8);
        var updated = new ConstExpr(17, ValueKind.I4);

        writer.Write(ctx, Decode(0x89, 0x44, 0x24, 0x24), updated);

        Assert.Null(regs.GetSlot(key));
        Assert.Equal(0, regs.GetSlotWidth(key));
        Assert.Same(updated, regs.GetSlot(key + 4));
    }

    [Fact]
    public void Write_OverlappingAlignedStructChunksFromSameLocal_PreservesBothChunks()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, slots, _, _, _, ctx) = NewFixture();
            var valueTypeRef = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "ValueType");
            var structDef = new TypeDefinition("Sample", "Keyframe28",
                AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.SequentialLayout,
                valueTypeRef);
            module.TopLevelTypes.Add(structDef);
            var structSig = structDef.ToTypeSignature(true);
            var localA = regs.NewLocal(structSig);
            var localB = regs.NewLocal(structSig);
            // pointerSize=28 keeps ValueSize(structSig) > 16 without needing full metadata registration.
            var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 28);
            var writer = new OperandWriter(regs, slots, mem);

            var key20 = regs.SlotKey(0x20);
            var chunk0 = new StructChunkExpr(new LocalExpr(localA), 0, 16);
            var chunk12 = new StructChunkExpr(new LocalExpr(localA), 12, 16);

            // Forward order: movaps [rsp+20h], xmm0 ; movups [rsp+2Ch], xmm1
            writer.Write(ctx, Decode(0x0F, 0x29, 0x44, 0x24, 0x20), chunk0);
            writer.Write(ctx, Decode(0x0F, 0x11, 0x4C, 0x24, 0x2C), chunk12);
            Assert.Same(chunk0, regs.GetSlot(key20));
            Assert.Same(chunk12, regs.GetSlot(key20 + 12));

            // Reverse order: movups [rsp+4Ch], xmm1 ; movaps [rsp+40h], xmm0
            var key40 = regs.SlotKey(0x40);
            var revChunk12 = new StructChunkExpr(new LocalExpr(localA), 12, 16);
            var revChunk0 = new StructChunkExpr(new LocalExpr(localA), 0, 16);
            writer.Write(ctx, Decode(0x0F, 0x11, 0x4C, 0x24, 0x4C), revChunk12);
            writer.Write(ctx, Decode(0x0F, 0x29, 0x44, 0x24, 0x40), revChunk0);
            Assert.Same(revChunk0, regs.GetSlot(key40));
            Assert.Same(revChunk12, regs.GetSlot(key40 + 12));

            // Misaligned chunk offset (8 instead of 12 at +0xC) still invalidates [rsp+20h].
            writer.Write(ctx, Decode(0x0F, 0x29, 0x44, 0x24, 0x20), chunk0);
            writer.Write(ctx, Decode(0x0F, 0x11, 0x4C, 0x24, 0x2C), new StructChunkExpr(new LocalExpr(localA), 8, 16));
            Assert.Null(regs.GetSlot(key20));

            // Chunk from a different local still invalidates [rsp+20h].
            writer.Write(ctx, Decode(0x0F, 0x29, 0x44, 0x24, 0x20), chunk0);
            writer.Write(ctx, Decode(0x0F, 0x11, 0x4C, 0x24, 0x2C), new StructChunkExpr(new LocalExpr(localB), 12, 16));
            Assert.Null(regs.GetSlot(key20));

            // Scalar overwrite inside [rsp+20h..2Fh] still invalidates [rsp+20h].
            writer.Write(ctx, Decode(0x0F, 0x29, 0x44, 0x24, 0x20), chunk0);
            writer.Write(ctx, Decode(0x89, 0x44, 0x24, 0x2C), new ConstExpr(123, ValueKind.I4));
            Assert.Null(regs.GetSlot(key20));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(0, 8)]
    [InlineData(4, 8)]
    public void Write_PartiallyKnownNonStackStore_RemainsOpaque(int offset, int width)
    {
        var (_, _, _, _, _, writer, _, ctx) = NewFixture();
        var packed = new PackedLanesExpr([new(offset, width, new ConstExpr(42, ValueKind.I8))], 16);

        writer.Write(ctx, Decode(0x0F, 0x11, 0x01), packed);

        Assert.Equal(1, writer.Fallbacks);
        Assert.Equal(CilCode.Ldstr, ctx.IL[0].OpCode.Code);
        Assert.Contains(packed.Describe(), Assert.IsType<string>(ctx.IL[0].Operand));
        Assert.Equal(CilCode.Call, ctx.IL[1].OpCode.Code);
        Assert.Same(ctx.Intrinsics.Stmt, ctx.IL[1].Operand);
        Assert.Equal(2, ctx.IL.Count);
    }

    [Fact]
    public void Emit_WholePackedValue_IsNotLaneZero()
    {
        var (module, _, regs, _, _, _, _, ctx) = NewFixture();
        var pointer = new LocalExpr(regs.NewLocal(new PointerTypeSignature(module.CorLibTypeFactory.Byte)));
        var packed = new PackedLanesExpr([new(0, 8, pointer), new(8, 8, new ConstExpr(42, ValueKind.I8))], 16);

        packed.Emit(ctx);

        Assert.Null(packed.Type);
        Assert.Equal(CilCode.Ldstr, ctx.IL[0].OpCode.Code);
        Assert.Same(ctx.Intrinsics.Asm, ctx.IL[1].Operand);
        Assert.Same(pointer, packed.TryReadLane0(8, module.CorLibTypeFactory));
    }

    [Fact]
    public void Psrldq_AndMovd_OnPackedLanes_AndZeroXmm()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, _, reader, writer, idioms, ctx) = NewFixture();
            var ptr = new ConstExpr(0x3000, ValueKind.I8);
            var len = new ConstExpr(17, ValueKind.I4);
            regs.Set(Register.XMM0, new PackedLanesExpr([new(0, 8, ptr), new(8, 4, len)], 16));

            // psrldq xmm0, 4 straddles the 8-byte pointer lane: must decline.
            Assert.False(idioms.TryTranslate(ctx, Decode(0x66, 0x0F, 0x73, 0xD8, 0x04)));
            Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));

            // psrldq xmm0, 8 exposes the length lane at offset 0.
            Assert.True(idioms.TryTranslate(ctx, Decode(0x66, 0x0F, 0x73, 0xD8, 0x08)));
            var shifted = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));
            Assert.Equal(new PackedLane(0, 4, len), Assert.Single(shifted.Parts));

            // movd eax, xmm0 reads the shifted 4-byte length lane.
            var movd = Decode(0x66, 0x0F, 0x7E, 0xC0);
            Assert.Same(len, reader.Read(movd, 1));

            // movq rax, xmm0 asks for 8 bytes when only 4 are proven: must decline.
            var movq = Decode(0x66, 0x48, 0x0F, 0x7E, 0xC0);
            Assert.IsType<NativeExpr>(reader.Read(movq, 1));

            // psrldq xmm1, 8 on xorps zero stays zero.
            var translator = new InstructionTranslators(regs, reader, writer, module.CorLibTypeFactory, idioms);
            Assert.True(translator.Translate(ctx, Decode(0x0F, 0x57, 0xC9)));
            Assert.True(idioms.TryTranslate(ctx, Decode(0x66, 0x0F, 0x73, 0xD9, 0x08)));
            var zeroFloat = Assert.IsType<FloatExpr>(regs.Get(Register.XMM1));
            Assert.Equal(0, BitConverter.DoubleToInt64Bits(zeroFloat.Value));
            Assert.True(zeroFloat.FullXmmZero);

            Assert.True(translator.Translate(ctx, Decode(0xF3, 0x0F, 0x10, 0xD9)));
            Assert.False(Assert.IsType<FloatExpr>(regs.Get(Register.XMM3)).FullXmmZero);
            Assert.False(idioms.TryTranslate(ctx, Decode(0x66, 0x0F, 0x73, 0xDB, 0x08)));

            regs.Set(Register.XMM2, new Const128Expr(0, 0));
            Assert.True(idioms.TryTranslate(ctx, Decode(0x66, 0x0F, 0x73, 0xDA, 0x08)));
            var zero128 = Assert.IsType<Const128Expr>(regs.Get(Register.XMM2));
            Assert.Equal(0UL, zero128.Lo);
            Assert.Equal(0UL, zero128.Hi);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void RegisterTracker_PackedLanesJoin_PreservesRematerializableAndSpillsDifferingLanes()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, _, reader, _, _, ctx) = NewFixture();
            var local = regs.NewLocal(module.CorLibTypeFactory.Int32);
            var addr = new AddressExpr(new LocalExpr(local));
            var lenA = new ConstExpr(5, ValueKind.I4);
            var lenB = new ConstExpr(7, ValueKind.I4);

            var predA = NewBlock(0x1000);
            var predB = NewBlock(0x1010);
            var join = NewBlock(0x1020);
            predA.LiveOut.Add(Register.XMM0);
            predB.LiveOut.Add(Register.XMM0);
            join.LiveIn.Add(Register.XMM0);
            predA.Successors.Add(join);
            predB.Successors.Add(join);
            join.Predecessors.AddRange([predA, predB]);

            regs.Set(Register.XMM0, new PackedLanesExpr([new(0, 8, addr), new(8, 4, lenA)], 16));
            regs.SpillLiveOut(ctx, predA);

            regs.EnterBlock(predB, isEntry: false);
            regs.Set(Register.XMM0, new PackedLanesExpr([new(0, 8, addr), new(8, 4, lenB)], 16));
            regs.SpillLiveOut(ctx, predB);

            regs.EnterBlock(join, isEntry: false);
            var joined = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));
            Assert.Same(addr, joined.Parts[0].Value);
            var joinedLength = Assert.IsType<LocalExpr>(joined.Parts[1].Value).Local;
            Assert.Equal(2, ctx.IL.Count(instruction => instruction.OpCode.Code == CilCode.Stloc
                && ReferenceEquals(instruction.Operand, joinedLength)));

            // Second pass: slot widths survive agreeing joins and drop on width disagreement.
            var slotKey = regs.SlotKey(0x20);
            regs.SetSlot(slotKey, new ConstExpr(1, ValueKind.I4), 4);
            regs.SetSlot(slotKey + 8, new ConstExpr(2, ValueKind.I8), 8);
            var predC = NewBlock(0x2000);
            var predD = NewBlock(0x2010);
            var join2 = NewBlock(0x2020);
            predC.Successors.Add(join2);
            predD.Successors.Add(join2);
            join2.Predecessors.AddRange([predC, predD]);
            regs.SpillLiveOut(ctx, predC);

            regs.SetSlot(slotKey, new ConstExpr(1, ValueKind.I4), 4);
            regs.SetSlot(slotKey + 8, new ConstExpr(2, ValueKind.I8), 4);
            regs.SpillLiveOut(ctx, predD);

            regs.EnterBlock(join2, isEntry: false);
            Assert.Equal(4, regs.GetSlotWidth(slotKey));
            Assert.Equal(0, regs.GetSlotWidth(slotKey + 8));
            Assert.IsNotType<PackedLanesExpr>(reader.ReadStack(slotKey, 16));
            regs.ClearSlot(slotKey);
            Assert.Equal(0, regs.GetSlotWidth(slotKey));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void ReadStack_SixteenBytes_RequiresAllIncomingWidths(bool allDone)
    {
        var (_, _, regs, _, reader, _, _, ctx) = NewFixture();
        var head = NewBlock(0x4100);
        var other = NewBlock(0x4110);
        var join = NewBlock(0x4120);
        join.Predecessors.AddRange([head, other]);
        head.Successors.Add(join);
        other.Successors.Add(join);
        var key = regs.SlotKey(0x20);
        var low = new ConstExpr(17, ValueKind.I8);
        var high = new ConstExpr(29, ValueKind.I4);
        regs.SetSlot(key, low, 8);
        regs.SetSlot(key + 8, high, 4);
        regs.SpillLiveOut(ctx, head);
        if (allDone)
            regs.SpillLiveOut(ctx, other);

        regs.EnterBlock(join, isEntry: false);

        Assert.Equal(allDone ? 8 : 0, regs.GetSlotWidth(key));
        Assert.Equal(allDone, reader.ReadStack(key, 16) is PackedLanesExpr);
    }

    [Theory]
    [InlineData(true, false)]
    [InlineData(true, true)]
    [InlineData(false, false)]
    public void RegisterTracker_PackedLanesJoin_ValidatesBackEdge(bool matchingLayout, bool extraTail)
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (module, _, regs, _, _, _, _, ctx) = NewFixture();
            regs.AllowDeferredJoins = true;
            var lenLocal = regs.NewLocal(module.CorLibTypeFactory.Int32);
            var ptr = new ConstExpr(0x4000, ValueKind.I8);

            var entry = NewBlock(0x3000);
            var header = NewBlock(0x3010);
            var backedge = NewBlock(0x3020);
            entry.LiveOut.Add(Register.XMM0);
            header.LiveIn.Add(Register.XMM0);
            backedge.LiveOut.Add(Register.XMM0);
            entry.Successors.Add(header);
            header.Successors.Add(backedge);
            backedge.Successors.Add(header);
            header.Predecessors.AddRange([entry, backedge]);
            backedge.Predecessors.Add(header);

            regs.Set(Register.XMM0, new PackedLanesExpr([new(0, 8, ptr), new(8, 4, new LocalExpr(lenLocal))], 16));
            regs.SpillLiveOut(ctx, entry);

            regs.EnterBlock(header, isEntry: false);
            var headerLanes = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));
            var entryLenLocal = Assert.IsType<LocalExpr>(headerLanes.Parts[1].Value).Local;

            regs.EnterBlock(backedge, isEntry: false);
            var backedgeLength = matchingLayout ? new PackedLane(8, 4, new ConstExpr(0, ValueKind.I4))
                : new PackedLane(8, 8, new ConstExpr(0, ValueKind.I8));
            List<PackedLane> backedgeParts = [new(0, 8, ptr), backedgeLength];
            if (extraTail) backedgeParts.Add(new(12, 4, new ConstExpr(0, ValueKind.I4)));
            regs.Set(Register.XMM0, new PackedLanesExpr(backedgeParts, 16));
            var before = ctx.IL.Count;
            regs.SpillLiveOut(ctx, backedge);

            Assert.Equal(matchingLayout, ctx.IL.Skip(before).Any(instruction => instruction.OpCode.Code == CilCode.Stloc
                && ReferenceEquals(instruction.Operand, entryLenLocal)));
            Assert.Equal(matchingLayout, regs.ValidateDeferredJoins());
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void RegisterTracker_PackedLanesJoin_ProjectsOnlyProvenVectorZero(bool fullXmmZero)
    {
        var (module, _, regs, _, reader, writer, idioms, ctx) = NewFixture();
        regs.AllowDeferredJoins = true;
        var populated = NewBlock(0x3100);
        var join = NewBlock(0x3110);
        var zero = NewBlock(0x3120);
        populated.LiveOut.Add(Register.XMM0);
        populated.Successors.Add(join);
        zero.LiveOut.Add(Register.XMM0);
        zero.Successors.Add(join);
        join.Predecessors.AddRange([populated, zero]);
        join.LiveIn.Add(Register.XMM0);

        regs.Set(Register.XMM0, new PackedLanesExpr([
            new(0, 8, new ConstExpr(0x1000, ValueKind.I8)),
            new(8, 4, new ConstExpr(9, ValueKind.I4)),
        ], 16));
        regs.SpillLiveOut(ctx, populated);
        regs.EnterBlock(join, isEntry: false);
        var joined = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));

        regs.EnterBlock(zero, isEntry: false);
        if (fullXmmZero)
        {
            var translator = new InstructionTranslators(regs, reader, writer, module.CorLibTypeFactory, idioms);
            Assert.True(translator.Translate(ctx, Decode(0x0F, 0x57, 0xC0)));
        }
        else
        {
            regs.Set(Register.XMM0, new FloatExpr(0, single: true));
        }
        var before = ctx.IL.Count;
        regs.SpillLiveOut(ctx, zero);

        foreach (var part in joined.Parts)
        {
            var local = Assert.IsType<LocalExpr>(part.Value).Local;
            Assert.Equal(fullXmmZero, ctx.IL.Skip(before).Any(instruction => instruction.OpCode.Code == CilCode.Stloc
                && ReferenceEquals(instruction.Operand, local)));
        }
        Assert.Equal(fullXmmZero, regs.ValidateDeferredJoins());
    }

    [Theory]
    [InlineData(true, true)]
    [InlineData(false, true)]
    [InlineData(true, false)]
    public void RegisterTracker_PackedLanesJoin_DoesNotRequireUnobservedTail(bool fullFirst, bool bothKnown)
    {
        var (module, _, regs, _, _, _, _, ctx) = NewFixture();
        var first = NewBlock(0x4100);
        var second = NewBlock(0x4110);
        var join = NewBlock(0x4120);
        foreach (var predecessor in new[] { first, second })
        {
            predecessor.LiveOut.Add(Register.XMM0);
            predecessor.Successors.Add(join);
            join.Predecessors.Add(predecessor);
        }
        join.LiveIn.Add(Register.XMM0);

        regs.Set(Register.XMM0, Carrier(fullFirst, 1));
        regs.SpillLiveOut(ctx, first);
        var firstLanes = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));

        regs.EnterBlock(second, isEntry: false);
        if (bothKnown) regs.Set(Register.XMM0, Carrier(!fullFirst, 2));
        regs.SpillLiveOut(ctx, second);

        regs.EnterBlock(join, isEntry: false);
        if (bothKnown)
        {
            var joined = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));
            Assert.Equal(16, joined.TotalSize);
            Assert.Collection(joined.Parts,
                part => AssertLane(part, firstLanes.Parts[0]),
                part => AssertLane(part, firstLanes.Parts[1]));
            Assert.False(joined.CoversWholeValue());
            Assert.Same(joined.Parts[0].Value, joined.TryReadLane0(8, module.CorLibTypeFactory));
            Assert.Same(joined.Parts[1].Value, joined.ShiftRight(8)?.TryReadLane0(4, module.CorLibTypeFactory));
            Assert.Null(joined.ShiftRight(12));
        }
        else Assert.False(regs.TryGet(Register.XMM0, out _));

        static void AssertLane(PackedLane actual, PackedLane expected)
        {
            Assert.Equal(expected.Offset, actual.Offset);
            Assert.Equal(expected.Width, actual.Width);
            Assert.Same(Assert.IsType<LocalExpr>(expected.Value).Local, Assert.IsType<LocalExpr>(actual.Value).Local);
        }

        static PackedLanesExpr Carrier(bool full, int seed)
        {
            List<PackedLane> parts = [new(0, 8, new ConstExpr(seed, ValueKind.I8)), new(8, 4, new ConstExpr(seed, ValueKind.I4))];
            if (full) parts.Add(new(12, 4, new ConstExpr(0, ValueKind.I4)));
            return new PackedLanesExpr(parts, 16);
        }
    }

    [Fact]
    public void RegisterTracker_PackedLanesJoin_DeclinesOnMismatchedLayout()
    {
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (_, _, regs, _, _, _, _, ctx) = NewFixture();
            var predA = NewBlock(0x4000);
            var predB = NewBlock(0x4010);
            var join = NewBlock(0x4020);
            predA.LiveOut.Add(Register.XMM0);
            predB.LiveOut.Add(Register.XMM0);
            join.LiveIn.Add(Register.XMM0);
            predA.Successors.Add(join);
            predB.Successors.Add(join);
            join.Predecessors.AddRange([predA, predB]);

            regs.Set(Register.XMM0, new PackedLanesExpr([new(0, 8, new ConstExpr(1, ValueKind.I8)), new(8, 4, new ConstExpr(2, ValueKind.I4))], 16));
            regs.SpillLiveOut(ctx, predA);

            regs.EnterBlock(predB, isEntry: false);
            regs.Set(Register.XMM0, new PackedLanesExpr([new(0, 8, new ConstExpr(1, ValueKind.I8)), new(8, 8, new ConstExpr(2, ValueKind.I8))], 16));
            regs.SpillLiveOut(ctx, predB);

            regs.EnterBlock(join, isEntry: false);
            Assert.False(regs.TryGet(Register.XMM0, out _));
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void LoadMaterializer_MaterializesOnlyMemoryReadingStorableLanes()
    {
        var (module, _, regs, _, _, _, _, ctx) = NewFixture();
        var corlib = module.CorLibTypeFactory;
        var objType = new TypeDefinition("Sample", "Holder", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public, corlib.Object.Type);
        var field = new FieldDefinition("Count", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, corlib.Int32);
        objType.Fields.Add(field);
        module.TopLevelTypes.Add(objType);

        var holder = regs.NewLocal(objType.ToTypeSignature());
        var addr = new AddressExpr(new LocalExpr(holder));
        var fieldRead = new FieldExpr(new LocalExpr(holder), field, corlib.Int32);
        var lanes = new PackedLanesExpr([new(0, 8, addr), new(8, 4, fieldRead)], 16);

        Assert.True(LoadMaterializer.ReadsMemory(lanes));

        var ins = Decode(0x90, 0xC3); // nop; ret
        var decoder = Decoder.Create(64, new ByteArrayCodeReader([0x90, 0xC3]), 0x1000);
        var instrs = new List<Instruction>();
        while (decoder.IP < 0x1002)
        {
            decoder.Decode(out var i);
            instrs.Add(i);
        }
        var registration = Il2CppStudio.Core.Registration.Il2CppRegistration.CreateEmptyForTest(
            new Il2CppStudio.Core.Binary.VirtualReader(new EmptyImage()));
        var graph = new BlockGraph(instrs, registration);
        var block = graph.Blocks[0];
        block.LiveOut.Add(Register.XMM0);
        regs.Set(Register.XMM0, lanes);

        var mat = new LoadMaterializer(graph, regs);
        mat.BeforeMemoryWrite(ctx, block, 0);

        var updated = Assert.IsType<PackedLanesExpr>(regs.Get(Register.XMM0));
        Assert.Same(addr, updated.Parts[0].Value);
        Assert.IsType<LocalExpr>(updated.Parts[1].Value);
        Assert.Equal(1, mat.Materialized);
    }

    private static BinaryExpr PackedWordPair(Expr instance, IFieldDescriptor lowRef, IFieldDescriptor highRef, CorLibTypeFactory corlib)
    {
        var upper = new BinaryExpr(CilOpCodes.Shl, new FieldExpr(instance, highRef, corlib.UInt16),
            new ConstExpr(16, ValueKind.I4), ValueKind.I4);
        return new BinaryExpr(CilOpCodes.Or, new FieldExpr(instance, lowRef, corlib.UInt16), upper, ValueKind.I4);
    }

    [Fact]
    public void RegisterTracker_SixteenBitRead_OfPackedWordPair_YieldsLowLaneOnly()
    {
        var (module, _, regs, _, _, _, _, _) = NewFixture();
        var corlib = module.CorLibTypeFactory;
        var owner = new TypeDefinition("Sample", "Chunk", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public, corlib.Object.Type);
        var lowField = new FieldDefinition("Lo", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, corlib.UInt16);
        var highField = new FieldDefinition("Hi", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, corlib.UInt16);
        owner.Fields.Add(lowField);
        owner.Fields.Add(highField);
        module.TopLevelTypes.Add(owner);

        var holder = new LocalExpr(regs.NewLocal(owner.ToTypeSignature()));
        var pair = PackedWordPair(holder, lowField, highField, corlib);

        regs.Set(Register.EAX, pair);
        Assert.Same(pair, regs.Get(Register.EAX));
        Assert.Same(pair, regs.Get(Register.RAX));
        Assert.Same(pair.Left, regs.Get(Register.AX));
        Assert.Equal(lowField, Assert.IsType<FieldExpr>(regs.Get(Register.AX)).Field);
    }

    [Fact]
    public void RegisterTracker_SixteenBitRead_OfNonPackedPair_KeepsCurrentBehavior()
    {
        var (module, _, regs, _, _, _, _, _) = NewFixture();
        var corlib = module.CorLibTypeFactory;
        var owner = new TypeDefinition("Sample", "Chunk", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Public, corlib.Object.Type);
        var lowField = new FieldDefinition("Lo", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, corlib.UInt16);
        var highField = new FieldDefinition("Hi", AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes.Public, corlib.UInt16);
        owner.Fields.Add(lowField);
        owner.Fields.Add(highField);
        module.TopLevelTypes.Add(owner);

        var holder = new LocalExpr(regs.NewLocal(owner.ToTypeSignature()));
        var other = new LocalExpr(regs.NewLocal(owner.ToTypeSignature()));
        // High lane from a different instance: not a proven packed pair read.
        var upper = new BinaryExpr(CilOpCodes.Shl, new FieldExpr(other, highField, corlib.UInt16),
            new ConstExpr(16, ValueKind.I4), ValueKind.I4);
        var pair = new BinaryExpr(CilOpCodes.Or, new FieldExpr(holder, lowField, corlib.UInt16), upper, ValueKind.I4);

        regs.Set(Register.EAX, pair);
        Assert.Same(pair, regs.Get(Register.AX));

        // And a plain I4 value is untouched by a 16-bit read.
        var scalar = new ConstExpr(7, ValueKind.I4);
        regs.Set(Register.EAX, scalar);
        Assert.Same(scalar, regs.Get(Register.AX));
    }

    // A lane-0 merge into a pair whose upper lanes are provably zero
    // keeps all four lanes, so a later rotate names lane 1 and the
    // zero lane 2 instead of residue. A scalar held value proves no
    // upper lane and the merge declines.
    [Fact]
    public void MovssMerge_UpperZeroPair_RotateNamesLanes()
    {
        var (module, _, regs, _, _, _, idioms, ctx) = NewFixture();
        var single = module.CorLibTypeFactory.Single;
        var lane0 = new LocalExpr(regs.NewLocal(single));
        var lane1 = new LocalExpr(regs.NewLocal(single));
        var replacement = new LocalExpr(regs.NewLocal(single));
        regs.Set(Register.XMM0, new PackedFloatsExpr(lane0, lane1, single) { UpperZero = true });
        regs.Set(Register.XMM1, replacement);

        // movss xmm0, xmm1
        Assert.True(idioms.TryTranslate(ctx, Decode(0xF3, 0x0F, 0x10, 0xC1)));
        var merged = Assert.IsType<PackedFloat4Expr>(regs.Get(Register.XMM0));
        Assert.Same(replacement, merged.Lane0);
        Assert.Same(lane1, merged.Lane1);
        Assert.Equal(0f, Assert.IsType<FloatExpr>(merged.Lane2).Value);
        Assert.Equal(0f, Assert.IsType<FloatExpr>(merged.Lane3).Value);

        // shufps xmm0, xmm0, 0x39 (rotate lanes 1,2,3,0)
        Assert.True(idioms.TryTranslate(ctx, Decode(0x0F, 0xC6, 0xC0, 0x39)));
        var rotated = Assert.IsType<PackedFloat4Expr>(regs.Get(Register.XMM0));
        Assert.Same(lane1, rotated.Lane0);
        Assert.Equal(0f, Assert.IsType<FloatExpr>(rotated.Lane1).Value);
    }

    [Fact]
    public void MovssMerge_ScalarHeld_Declines()
    {
        var (module, _, regs, _, _, _, idioms, ctx) = NewFixture();
        var single = module.CorLibTypeFactory.Single;
        regs.Set(Register.XMM0, new LocalExpr(regs.NewLocal(single)));
        regs.Set(Register.XMM1, new LocalExpr(regs.NewLocal(single)));

        // movss xmm0, xmm1: upper lanes of a scalar are unproven.
        Assert.False(idioms.TryTranslate(ctx, Decode(0xF3, 0x0F, 0x10, 0xC1)));
    }

    // Interleaving low lanes preserves the destination's upper lanes
    // when they are proven; without that proof only the low pair is
    // claimed.
    [Fact]
    public void Unpcklps_PreservesProvenUpperLanes()
    {
        var (module, _, regs, _, _, _, idioms, ctx) = NewFixture();
        var single = module.CorLibTypeFactory.Single;
        var lanes = Enumerable.Range(0, 5)
            .Select(_ => new LocalExpr(regs.NewLocal(single))).ToArray();
        regs.Set(Register.XMM0, new PackedFloat4Expr(lanes[0], lanes[1], lanes[2], lanes[3], single));
        regs.Set(Register.XMM1, lanes[4]);

        // unpcklps xmm0, xmm1
        Assert.True(idioms.TryTranslate(ctx, Decode(0x0F, 0x14, 0xC1)));
        var merged = Assert.IsType<PackedFloat4Expr>(regs.Get(Register.XMM0));
        Assert.Same(lanes[0], merged.Lane0);
        Assert.Same(lanes[4], merged.Lane1);
        Assert.Same(lanes[2], merged.Lane2);
        Assert.Same(lanes[3], merged.Lane3);
    }

    private sealed class EmptyImage : Il2CppStudio.Core.Binary.IBinaryImage
    {
        public string Path => "empty.dll";
        public Il2CppStudio.Core.Binary.BinaryFormat Format => Il2CppStudio.Core.Binary.BinaryFormat.PE;
        public Il2CppStudio.Core.Binary.CpuArchitecture Architecture => Il2CppStudio.Core.Binary.CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => 0x1000;
        public IReadOnlyList<Il2CppStudio.Core.Binary.BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
