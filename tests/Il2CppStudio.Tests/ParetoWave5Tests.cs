using System.Buffers.Binary;
using System.Reflection;
using System.Text;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Serilog;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Pure-synthetic unit tests for Wave 5 correctness fixes (zero external fixtures, zero skips).
/// </summary>
[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class ParetoWave5TestsCollection
{
    public const string Name = nameof(ParetoWave5Tests);
}

// These tests pin the process-global ABI; parallel tests mutating it
// would flip the proofs under test.
[Collection(ParetoWave5TestsCollection.Name)]
public sealed class ParetoWave5Tests
{
    private const ulong BaseVa = 0x180001000;
    private const ulong InitFlag1Va = 0x180100100;
    private const ulong InitFlag2Va = 0x180100101;
    private const ulong Usage1Va = 0x180100200;
    private const ulong Usage2Va = 0x180100208;
    private const ulong MetadataInitVa = 0x180002000;

    private static IReadOnlyList<Instruction> Assemble64(Action<Assembler> build, ulong baseVa = BaseVa)
    {
        var asm = new Assembler(64);
        build(asm);
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), baseVa);
        var bytes = stream.ToArray();
        var decoder = Iced.Intel.Decoder.Create(64, bytes, baseVa);
        var list = new List<Instruction>();
        while (decoder.IP < baseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private sealed record SyntheticEnv(
        GlobalMetadata Metadata,
        StubAssemblyBuilder Stubs,
        ModuleDefinition Module,
        CorLibTypeFactory Corlib,
        NativeIntrinsics Intrinsics,
        MemoryResolver Mem,
        TypeSignature Vec3Sig,
        TypeSignature PairSig,
        TypeSignature QuadSig,
        IDisposable ImageOwner) : IDisposable
    {
        public void Dispose()
        {
            Metadata.Dispose();
            ImageOwner.Dispose();
        }
    }

    /// <summary>
    /// Builds a minimal in-memory v31 metadata bundle defining three synthetic value types:
    /// <c>Vec3</c> (3 floats, 12 bytes), <c>Pair</c> (2 nested <c>Vec3</c> fields, 24 bytes),
    /// and <c>Quad</c> (4 floats, 16 bytes). No Unity type names or external fixtures are used.
    /// </summary>
    private static SyntheticEnv CreateSyntheticStructs()
    {
        var strMs = new MemoryStream();
        int AddStr(string s)
        {
            var off = (int)strMs.Position;
            strMs.Write(Encoding.UTF8.GetBytes(s));
            strMs.WriteByte(0);
            return off;
        }

        AddStr("");
        var imgNameIdx = AddStr("SynWave5.dll");
        var asmNameIdx = AddStr("SynWave5");
        var nsIdx = AddStr("Syn");
        var vec3NameIdx = AddStr("Vec3");
        var pairNameIdx = AddStr("Pair");
        var quadNameIdx = AddStr("Quad");
        var aIdx = AddStr("a");
        var bIdx = AddStr("b");
        var cIdx = AddStr("c");
        var dIdx = AddStr("d");
        var firstIdx = AddStr("first");
        var secondIdx = AddStr("second");
        var strBytes = strMs.ToArray();

        // Type index map: 0 = Single, 1 = Vec3, 2 = Pair, 3 = Quad
        var fieldDefs = new (int NameIdx, int TypeIdx, uint Token)[]
        {
            // Vec3 (0..2)
            (aIdx, 0, 0x04000001u), (bIdx, 0, 0x04000002u), (cIdx, 0, 0x04000003u),
            // Pair (3..4)
            (firstIdx, 1, 0x04000004u), (secondIdx, 1, 0x04000005u),
            // Quad (5..8)
            (aIdx, 0, 0x04000006u), (bIdx, 0, 0x04000007u), (cIdx, 0, 0x04000008u), (dIdx, 0, 0x04000009u),
        };
        var fieldBytes = new byte[fieldDefs.Length * 12];
        for (var i = 0; i < fieldDefs.Length; i++)
        {
            BinaryPrimitives.WriteInt32LittleEndian(fieldBytes.AsSpan(i * 12, 4), fieldDefs[i].NameIdx);
            BinaryPrimitives.WriteInt32LittleEndian(fieldBytes.AsSpan(i * 12 + 4, 4), fieldDefs[i].TypeIdx);
            BinaryPrimitives.WriteUInt32LittleEndian(fieldBytes.AsSpan(i * 12 + 8, 4), fieldDefs[i].Token);
        }

        // v31 Il2CppTypeDefinition is 88 bytes.
        var tdBytes = new byte[3 * 88];
        void WriteTd(int index, int nameIdx, int byvalTypeIdx, int fieldStart, ushort fieldCount)
        {
            var s = tdBytes.AsSpan(index * 88, 88);
            BinaryPrimitives.WriteInt32LittleEndian(s[0..], nameIdx);
            BinaryPrimitives.WriteInt32LittleEndian(s[4..], nsIdx);
            BinaryPrimitives.WriteInt32LittleEndian(s[8..], byvalTypeIdx);
            BinaryPrimitives.WriteInt32LittleEndian(s[12..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[16..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[20..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[24..], -1);
            BinaryPrimitives.WriteUInt32LittleEndian(s[28..], 0x00100101u);
            BinaryPrimitives.WriteInt32LittleEndian(s[32..], fieldStart);
            BinaryPrimitives.WriteInt32LittleEndian(s[36..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[40..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[44..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[48..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[52..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[56..], -1);
            BinaryPrimitives.WriteInt32LittleEndian(s[60..], -1);
            BinaryPrimitives.WriteUInt16LittleEndian(s[68..], fieldCount);
            BinaryPrimitives.WriteUInt32LittleEndian(s[80..], 1u); // IsValueType
        }
        WriteTd(0, vec3NameIdx, 1, 0, 3);
        WriteTd(1, pairNameIdx, 2, 3, 2);
        WriteTd(2, quadNameIdx, 3, 5, 4);

        var imgBytes = new byte[40];
        BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(0, 4), imgNameIdx);
        BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(4, 4), 0);
        BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(8, 4), 0);
        BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(12, 4), 3);
        BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(24, 4), 1u);

        var asmBytes = new byte[64];
        BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(0, 4), 0);
        BinaryPrimitives.WriteUInt32LittleEndian(asmBytes.AsSpan(4, 4), 0x20000001u);
        BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(16, 4), asmNameIdx);

        var hdr = new byte[256];
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.AsSpan(0, 4), 0xFAB11BAFu);
        BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(4, 4), 31);
        var pos = hdr.Length;
        void SetSec(int hdrOff, byte[] data)
        {
            BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff, 4), pos);
            BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff + 4, 4), data.Length);
            pos += data.Length;
        }
        SetSec(24, strBytes);
        SetSec(96, fieldBytes);
        SetSec(160, tdBytes);
        SetSec(168, imgBytes);
        SetSec(176, asmBytes);

        var mdBytes = new byte[pos];
        hdr.CopyTo(mdBytes, 0);
        var w = hdr.Length;
        strBytes.CopyTo(mdBytes, w); w += strBytes.Length;
        fieldBytes.CopyTo(mdBytes, w); w += fieldBytes.Length;
        tdBytes.CopyTo(mdBytes, w); w += tdBytes.Length;
        imgBytes.CopyTo(mdBytes, w); w += imgBytes.Length;
        asmBytes.CopyTo(mdBytes, w);

        // 64-bit synthetic image holding 4 Il2CppType records (16 bytes each), field offset arrays, and type sizes.
        // Header size on 64-bit is 16 bytes (0x10).
        var imgData = new byte[0x100];
        void WriteType(int off, ulong dataVal, uint typeEnum)
        {
            BinaryPrimitives.WriteUInt64LittleEndian(imgData.AsSpan(off, 8), dataVal);
            BinaryPrimitives.WriteUInt32LittleEndian(imgData.AsSpan(off + 8, 4), typeEnum << 16);
        }
        WriteType(0x00, 0, 0x0C); // Single (R4)
        WriteType(0x10, 0, 0x11); // Vec3 (ValueType, td=0)
        WriteType(0x20, 1, 0x11); // Pair (ValueType, td=1)
        WriteType(0x30, 2, 0x11); // Quad (ValueType, td=2)

        // Vec3 field offsets at 0x40: [16, 20, 24]
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x40, 4), 16);
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x44, 4), 20);
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x48, 4), 24);
        // Pair field offsets at 0x50: [16, 28]
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x50, 4), 16);
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x54, 4), 28);
        // Quad field offsets at 0x60: [16, 20, 24, 28]
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x60, 4), 16);
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x64, 4), 20);
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x68, 4), 24);
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x6C, 4), 28);

        // Il2CppTypeDefinitionSizes (20 bytes each? ReadU32(va) is instance_size):
        // Place at 0x80, 0x94, 0xA8 (use stride 0x10 or 0x14 — TypeSizeTableVas stores direct pointer per typeDef!)
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x80, 4), 16 + 12); // Vec3
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0x98, 4), 16 + 24); // Pair
        BinaryPrimitives.WriteInt32LittleEndian(imgData.AsSpan(0xB0, 4), 16 + 16); // Quad

        var sink = new DiagnosticCollector(new LoggerConfiguration().CreateLogger());
        var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
        var model = MetadataModel.Build(md, sink);
        var image = new TestImage64(imgData);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        typeof(Il2CppRegistration).GetField("_md", BindingFlags.Instance | BindingFlags.NonPublic)!.SetValue(reg, md);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[BaseVa + 0x00, BaseVa + 0x10, BaseVa + 0x20, BaseVa + 0x30]);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.FieldOffsetTableVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[BaseVa + 0x40, BaseVa + 0x50, BaseVa + 0x60]);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeSizeTableVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[BaseVa + 0x80, BaseVa + 0x98, BaseVa + 0xB0]);

        var names = new TypeNameService(md, model, reg);
        var stubs = new StubAssemblyBuilder(md, model, reg, names, sink);
        var stubMod = stubs.GetModule(0);
        var module = stubMod.Module;
        var corlib = module.CorLibTypeFactory;
        var vec3Sig = stubs.GetTypeDef(0)!.ToTypeSignature(isValueType: true);
        var pairSig = stubs.GetTypeDef(1)!.ToTypeSignature(isValueType: true);
        var quadSig = stubs.GetTypeDef(2)!.ToTypeSignature(isValueType: true);
        var mem = new MemoryResolver(md, model, reg, names, stubs, module, MemoryResolver.BuildTypeIndex(model), pointerSize: 8);
        return new SyntheticEnv(md, stubs, module, corlib, stubMod.Intrinsics, mem, vec3Sig, pairSig, quadSig, image);
    }

    private static NativeBlock MakeBlock(ulong va, int start = 0, int end = 1) =>
        new() { Start = start, End = end, Va = va, IsEntryReachable = true };

    [Fact]
    public void StructBinder_NestedStructSplitLaneCopy_MaterializesAllLeafFields()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var env = CreateSyntheticStructs();
            Assert.Equal(12, env.Mem.ValueSize(env.Vec3Sig));
            Assert.Equal(24, env.Mem.ValueSize(env.PairSig));

            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem };
            var slots = new StructSlotTable(regs);
            var binder = new StructBinder(regs, slots, env.Mem);
            var ctx = new EmitContext(body.Instructions, env.Module, env.Intrinsics);

            var srcLocal = new LocalExpr(regs.NewLocal(env.PairSig));
            var firstFields = env.Mem.FieldsOf(0, env.Vec3Sig);
            var pairFields = env.Mem.FieldsOf(1, env.PairSig);
            var firstRef = env.Mem.FieldRef(pairFields[0], env.PairSig)!;
            var secondRef = env.Mem.FieldRef(pairFields[1], env.PairSig)!;
            var f0 = new FieldExpr(srcLocal, firstRef, env.Vec3Sig);
            var f1 = new FieldExpr(srcLocal, secondRef, env.Vec3Sig);

            // Simulate a 16B + 8B split-lane copy decomposed into 6 scalar float FieldExpr slots.
            const long key = 0x20;
            regs.SetSlot(key + 0, new FieldExpr(f0, env.Mem.FieldRef(firstFields[0], env.Vec3Sig)!, env.Corlib.Single), 4);
            regs.SetSlot(key + 4, new FieldExpr(f0, env.Mem.FieldRef(firstFields[1], env.Vec3Sig)!, env.Corlib.Single), 4);
            regs.SetSlot(key + 8, new FieldExpr(f0, env.Mem.FieldRef(firstFields[2], env.Vec3Sig)!, env.Corlib.Single), 4);
            regs.SetSlot(key + 12, new FieldExpr(f1, env.Mem.FieldRef(firstFields[0], env.Vec3Sig)!, env.Corlib.Single), 4);
            regs.SetSlot(key + 16, new FieldExpr(f1, env.Mem.FieldRef(firstFields[1], env.Vec3Sig)!, env.Corlib.Single), 4);
            regs.SetSlot(key + 20, new FieldExpr(f1, env.Mem.FieldRef(firstFields[2], env.Vec3Sig)!, env.Corlib.Single), 4);

            var dstLocal = binder.Materialize(ctx, key, env.PairSig, isMutableLvalue: true);
            Assert.Equal(env.PairSig, dstLocal.VariableType);
            // Recursive nested-struct materialization copies both nested Vec3 fields (all 6 leaf floats) with zero calls.
            var storedFields = body.Instructions
                .Where(i => i.OpCode == CilOpCodes.Stfld && i.Operand is IFieldDescriptor)
                .Select(i => ((IFieldDescriptor)i.Operand!).Name?.Value)
                .ToList();
            Assert.Contains("first", storedFields);
            Assert.Contains("second", storedFields);
            Assert.DoesNotContain(body.Instructions, i => i.OpCode == CilOpCodes.Call);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void OperandReader_IndexedFloatVectorLoad_PrefersPackedFloatPair()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var env = CreateSyntheticStructs();
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem };
            var slots = new StructSlotTable(regs);
            var reader = new OperandReader(regs, slots, env.Mem, null!, env.Corlib);

            var arrType = new SzArrayTypeSignature(env.QuadSig);
            var arrLocal = new LocalExpr(regs.NewLocal(arrType));
            regs.Set(Register.RAX, arrLocal);
            regs.Set(Register.RCX, new ConstExpr(0, ValueKind.I8));

            // movsd xmm0, [rax + rcx + 0x20] — 0x20 is array data start (offset 0 of element 0, Quad of 4 floats).
            var ins = Assemble64(a => a.movsd(xmm0, __qword_ptr[rax + rcx + 0x20]))[0];
            var loaded = reader.Read(ins, 1);
            var packed = Assert.IsType<PackedFloatsExpr>(loaded);
            Assert.True(packed.UpperZero);
            Assert.Equal(ValueKind.R4, packed.Lane0.Kind);
            Assert.Equal(ValueKind.R4, packed.Lane1.Kind);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void OperandWriter_WidePackedStoreOverNarrowerStruct_UnbindsOverlappingSlot()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var env = CreateSyntheticStructs();
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem };
            var slots = new StructSlotTable(regs);
            var writer = new OperandWriter(regs, slots, env.Mem);
            var ctx = new EmitContext(body.Instructions, env.Module, env.Intrinsics);

            const long key = 0x30;
            var narrowLocal = slots.GetOrCreate(key, env.Vec3Sig, 12, isMutableLvalue: true);
            Assert.True(slots.TryGetExact(key, out var before, out var beforeSize, out _));
            Assert.Same(narrowLocal, before);
            Assert.Equal(12, beforeSize);

            // 16-byte packed float4 store reusing the 12-byte Vec3 slot must unbind the narrower struct local.
            var ins = Assemble64(a => a.movaps(__xmmword_ptr[rsp + 0x30], xmm0))[0];
            var pf4 = new PackedFloat4Expr(
                new FloatExpr(1f, true), new FloatExpr(2f, true),
                new FloatExpr(3f, true), new FloatExpr(4f, true), env.Corlib.Single);
            writer.Write(ctx, ins, pf4);

            Assert.False(slots.Overlaps(key, 16));
            Assert.IsType<FloatExpr>(regs.GetSlot(key + 0));
            Assert.IsType<FloatExpr>(regs.GetSlot(key + 4));
            Assert.IsType<FloatExpr>(regs.GetSlot(key + 8));
            Assert.IsType<FloatExpr>(regs.GetSlot(key + 12));
            Assert.Equal(4f, ((FloatExpr)regs.GetSlot(key + 12)!).Value);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void RegisterTracker_EnterBlock_ExcludesInlinedPredecessor()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var env = CreateSyntheticStructs();
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem, AllowDeferredJoins = true };
            var ctx = new EmitContext(body.Instructions, env.Module, env.Intrinsics);

            var inlinedPred = MakeBlock(BaseVa + 0x00, 0, 1);
            var realPred = MakeBlock(BaseVa + 0x10, 1, 2);
            var join = MakeBlock(BaseVa + 0x20, 2, 3);
            inlinedPred.Successors.Add(join);
            realPred.Successors.Add(join);
            join.Predecessors.AddRange([inlinedPred, realPred]);
            join.LiveIn.Add(Register.RAX);
            inlinedPred.LiveOut.Add(Register.RAX);
            realPred.LiveOut.Add(Register.RAX);

            var deadLocal = new LocalExpr(regs.NewLocal(env.Vec3Sig));
            var liveLocal = new LocalExpr(regs.NewLocal(env.Vec3Sig));

            // Predecessor 1 holds a dead address and inlines join (never jumps to join.Label).
            regs.EnterBlock(inlinedPred, isEntry: true);
            regs.Set(Register.RAX, new AddressExpr(deadLocal));
            regs.NoteInlineEdge(inlinedPred, join);
            regs.SpillLiveOut(ctx, inlinedPred);

            // Predecessor 2 flows normally into join.Label.
            regs.EnterBlock(realPred, isEntry: false);
            regs.Set(Register.RAX, new AddressExpr(liveLocal));
            regs.SpillLiveOut(ctx, realPred);

            regs.EnterBlock(join, isEntry: false);
            var merged = Assert.IsType<AddressExpr>(regs.Get(Register.RAX));
            var mergedLocal = Assert.IsType<LocalExpr>(merged.Target);
            Assert.Same(liveLocal.Local, mergedLocal.Local);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void RegisterTracker_TryJoinStructAddresses_JoinsTwoDistinctStructLocals()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var env = CreateSyntheticStructs();
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem };
            var slots = new StructSlotTable(regs);
            regs.Slots = slots;

            var predA = MakeBlock(BaseVa + 0x00, 0, 1);
            var predB = MakeBlock(BaseVa + 0x10, 1, 2);
            var join = MakeBlock(BaseVa + 0x20, 2, 3);
            predA.Successors.Add(join);
            predB.Successors.Add(join);
            join.Predecessors.AddRange([predA, predB]);
            predA.LiveOut.Add(Register.RAX);
            predB.LiveOut.Add(Register.RAX);
            join.LiveIn.Add(Register.RAX);

            var localA = regs.NewLocal(env.Vec3Sig);
            var localB = regs.NewLocal(env.Vec3Sig);

            var bodyA = new CilMethodBody();
            var ctxA = new EmitContext(bodyA.Instructions, env.Module, env.Intrinsics);
            bodyA.Instructions.Add(CilOpCodes.Nop);
            regs.EnterBlock(predA, isEntry: true);
            regs.Set(Register.RAX, new AddressExpr(new LocalExpr(localA)));
            regs.SpillLiveOut(ctxA, predA);

            var bodyB = new CilMethodBody();
            var ctxB = new EmitContext(bodyB.Instructions, env.Module, env.Intrinsics);
            bodyB.Instructions.Add(CilOpCodes.Nop);
            regs.EnterBlock(predB, isEntry: false);
            regs.Set(Register.RAX, new AddressExpr(new LocalExpr(localB)));
            regs.SpillLiveOut(ctxB, predB);

            regs.EnterBlock(join, isEntry: false);
            var joinedAddr = Assert.IsType<AddressExpr>(regs.Get(Register.RAX));
            var phi = Assert.IsType<LocalExpr>(joinedAddr.Target).Local;
            Assert.NotSame(localA, phi);
            Assert.NotSame(localB, phi);
            Assert.Equal(env.Vec3Sig, phi.VariableType);

            Assert.Contains(bodyA.Instructions, i => i.OpCode == CilOpCodes.Ldloc && ReferenceEquals(i.Operand, localA));
            Assert.Contains(bodyA.Instructions, i => i.OpCode == CilOpCodes.Stloc && ReferenceEquals(i.Operand, phi));
            Assert.Contains(bodyB.Instructions, i => i.OpCode == CilOpCodes.Ldloc && ReferenceEquals(i.Operand, localB));
            Assert.Contains(bodyB.Instructions, i => i.OpCode == CilOpCodes.Stloc && ReferenceEquals(i.Operand, phi));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void CrtMathDiscovery_IsXmm1LiveIn_FollowsDispatcherAndDistinguishesUnaryFromBinary()
    {
        const ulong avxVa = BaseVa + 0x100;
        const ulong sseVa = BaseVa + 0x200;

        var dispatcher = Assemble64(a =>
        {
            a.and(eax, 3);
            a.cmp(al, 3);
            a.je(avxVa);
            a.jmp(sseVa);
        });
        var avxBody = Assemble64(a =>
        {
            a.vxorps(xmm1, xmm3, xmm3);
            a.vmovaps(xmm0, xmm0);
            a.ret();
        }, avxVa);
        var sseUnaryBody = Assemble64(a =>
        {
            a.movaps(xmm2, xmm0);
            a.movaps(xmm1, xmm2);
            a.ret();
        }, sseVa);
        var sseBinaryBody = Assemble64(a =>
        {
            a.movaps(xmm2, xmm1);
            a.addss(xmm0, xmm2);
            a.ret();
        }, sseVa);

        Assert.False(CrtMathDiscovery.IsXmm1LiveIn(dispatcher, va => va == avxVa ? avxBody : va == sseVa ? sseUnaryBody : []));
        Assert.True(CrtMathDiscovery.IsXmm1LiveIn(dispatcher, va => va == avxVa ? avxBody : va == sseVa ? sseBinaryBody : []));
    }

    [Fact]
    public void RegisterTracker_SpillLiveOut_OrdersReadersBeforeWritersAndSnapshotsCycles()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var env = CreateSyntheticStructs();

            // Part 1: Acyclic RAW hazard (x = x - d; diff = max - (x - d)) must spill diff before x without snapshots.
            {
                var body = new CilMethodBody();
                var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem };
                var ctx = new EmitContext(body.Instructions, env.Module, env.Intrinsics);
                var b0 = MakeBlock(BaseVa, 0, 1);
                var b1 = MakeBlock(BaseVa + 0x10, 1, 2);
                b0.Successors.Add(b1);
                b1.Predecessors.Add(b0);
                b0.LiveOut.Add(Register.XMM0);
                b0.LiveOut.Add(Register.XMM1);

                var xLocal = regs.NewLocal(env.Corlib.Single);
                var diffLocal = regs.NewLocal(env.Corlib.Single);
                var dLocal = regs.NewLocal(env.Corlib.Single);
                var maxLocal = regs.NewLocal(env.Corlib.Single);
                // Force entry locals on b1 so SpillLiveOut writes into xLocal and diffLocal directly.
                regs.EnterBlock(b1, isEntry: false);
                var entryLocalsField = typeof(RegisterTracker).GetField("_entryLocals", BindingFlags.Instance | BindingFlags.NonPublic)!;
                var entryLocals = (Dictionary<NativeBlock, Dictionary<Register, CilLocalVariable>>)entryLocalsField.GetValue(regs)!;
                entryLocals[b1] = new() { [Register.XMM0] = xLocal, [Register.XMM1] = diffLocal };

                regs.EnterBlock(b0, isEntry: true);
                var xMinusD = new BinaryExpr(CilOpCodes.Sub, new LocalExpr(xLocal), new LocalExpr(dLocal), ValueKind.R4);
                var diffExpr = new BinaryExpr(CilOpCodes.Sub, new LocalExpr(maxLocal), xMinusD, ValueKind.R4);
                regs.Set(Register.XMM0, xMinusD);
                regs.Set(Register.XMM1, diffExpr);
                regs.SpillLiveOut(ctx, b0);

                var stDiffIdx = -1;
                var stXIdx = -1;
                for (var i = 0; i < body.Instructions.Count; i++)
                {
                    if (body.Instructions[i].OpCode == CilOpCodes.Stloc)
                    {
                        if (ReferenceEquals(body.Instructions[i].Operand, diffLocal)) stDiffIdx = i;
                        if (ReferenceEquals(body.Instructions[i].Operand, xLocal)) stXIdx = i;
                    }
                }
                Assert.True(stDiffIdx >= 0 && stXIdx >= 0 && stDiffIdx < stXIdx,
                    $"Expected diff store ({stDiffIdx}) before x store ({stXIdx}).");
                Assert.Equal(2, body.Instructions.Count(i => i.OpCode == CilOpCodes.Stloc));
            }

            // Part 2: Cyclic swap (a = b; b = a) must snapshot before overwriting either local.
            {
                var body = new CilMethodBody();
                var regs = new RegisterTracker(body, env.Corlib) { Mem = env.Mem };
                var ctx = new EmitContext(body.Instructions, env.Module, env.Intrinsics);
                var b0 = MakeBlock(BaseVa, 0, 1);
                var b1 = MakeBlock(BaseVa + 0x10, 1, 2);
                b0.Successors.Add(b1);
                b1.Predecessors.Add(b0);
                b0.LiveOut.Add(Register.XMM0);
                b0.LiveOut.Add(Register.XMM1);

                var aLocal = regs.NewLocal(env.Corlib.Single);
                var bLocal = regs.NewLocal(env.Corlib.Single);
                var entryLocalsField = typeof(RegisterTracker).GetField("_entryLocals", BindingFlags.Instance | BindingFlags.NonPublic)!;
                var entryLocals = (Dictionary<NativeBlock, Dictionary<Register, CilLocalVariable>>)entryLocalsField.GetValue(regs)!;
                entryLocals[b1] = new() { [Register.XMM0] = aLocal, [Register.XMM1] = bLocal };

                regs.EnterBlock(b0, isEntry: true);
                regs.Set(Register.XMM0, new LocalExpr(bLocal));
                regs.Set(Register.XMM1, new LocalExpr(aLocal));
                regs.SpillLiveOut(ctx, b0);

                // Must emit snapshot stloc(s) before writing to aLocal or bLocal.
                var firstTargetStore = body.Instructions
                    .Select((ins, idx) => (ins, idx))
                    .First(t => t.ins.OpCode == CilOpCodes.Stloc && (ReferenceEquals(t.ins.Operand, aLocal) || ReferenceEquals(t.ins.Operand, bLocal)))
                    .idx;
                Assert.True(firstTargetStore > 1, "Expected at least one snapshot store before the first cyclic overwrite.");
                Assert.Contains(body.Instructions.Take(firstTargetStore), i => i.OpCode == CilOpCodes.Stloc);
            }
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void OperandReader_ReadStack_PacksFourContiguousBytesIntoInt32()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            var module = new ModuleDefinition("Pack4", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var reader = new OperandReader(regs, slots, null!, null!, corlib);

            var r = new LocalExpr(regs.NewLocal(corlib.Int32));
            var g = new LocalExpr(regs.NewLocal(corlib.Int32));
            var b = new LocalExpr(regs.NewLocal(corlib.Int32));
            const long key = 0x40;
            regs.SetSlot(key + 0, r, 1);
            regs.SetSlot(key + 1, g, 1);
            regs.SetSlot(key + 2, b, 1);
            regs.SetSlot(key + 3, new ConstExpr(-1, ValueKind.I4), 1);

            var packed = Assert.IsType<BinaryExpr>(reader.ReadStack(key, 4));
            Assert.Equal(CilCode.Or, packed.Op.Code);

            // Emit to IL and check that we got 0xFF masks, shifts 8 & 16, and folded alpha 0xFF000000 (-16777216).
            var il = new CilInstructionCollection(body);
            var ctx = new EmitContext(il, module, null!);
            packed.Emit(ctx);
            Assert.Equal(3, il.Count(i => i.OpCode == CilOpCodes.Ldc_I4 && i.Operand is 0xFF));
            Assert.Contains(il, i => i.OpCode == CilOpCodes.Ldc_I4 && i.Operand is 8);
            Assert.Contains(il, i => i.OpCode == CilOpCodes.Ldc_I4 && i.Operand is 16);
            Assert.Contains(il, i => i.OpCode == CilOpCodes.Ldc_I4 && i.Operand is -16777216);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void InstructionTranslators_MovzxAndMovsx_NarrowByteAndWordSources()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            var module = new ModuleDefinition("MovzxMovsx", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
            var ops = new OperandReader(regs, slots, mem, null!, corlib);
            var writer = new OperandWriter(regs, slots, mem);
            var xlate = new InstructionTranslators(regs, ops, writer, corlib);
            var ctx = new EmitContext(body.Instructions, module, null!);

            var intLocal = new LocalExpr(regs.NewLocal(corlib.Int32));
            var byteLocal = new LocalExpr(regs.NewLocal(corlib.Byte));
            var boolLocal = new LocalExpr(regs.NewLocal(corlib.Boolean));

            var movzxIns = Assemble64(a => a.movzx(eax, dl))[0];
            var movsxIns = Assemble64(a => a.movsx(eax, dl))[0];

            // movzx eax, dl over arbitrary Int32 must mask with 0xFF (identity outer ConvExpr to Int32 is unwrapped by regs.Set).
            regs.Set(Register.RDX, intLocal);
            xlate.Translate(ctx, movzxIns);
            var eaxMasked = regs.Get(Register.EAX);
            var andExpr = Assert.IsType<BinaryExpr>(eaxMasked is ConvExpr mc ? mc.Operand : eaxMasked);
            Assert.Equal(CilCode.And, andExpr.Op.Code);
            Assert.Equal(0xFFL, Assert.IsType<ConstExpr>(andExpr.Right).Value);

            // movzx eax, dl over Byte or Boolean skips redundant & 0xFF mask.
            regs.Set(Register.RDX, byteLocal);
            xlate.Translate(ctx, movzxIns);
            var eaxByte = regs.Get(Register.EAX);
            Assert.Same(byteLocal, eaxByte is ConvExpr bc ? bc.Operand : eaxByte);

            regs.Set(Register.RDX, boolLocal);
            xlate.Translate(ctx, movzxIns);
            var eaxBool = regs.Get(Register.EAX);
            Assert.Same(boolLocal, eaxBool is ConvExpr blc ? blc.Operand : eaxBool);

            // movsx eax, dl over arbitrary Int32 emits Conv_I1.
            regs.Set(Register.RDX, intLocal);
            xlate.Translate(ctx, movsxIns);
            var eaxSx = regs.Get(Register.EAX);
            var unary = Assert.IsType<UnaryExpr>(eaxSx is ConvExpr sc ? sc.Operand : eaxSx);
            Assert.Equal(CilCode.Conv_I1, unary.Op.Code);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void BlockGraph_InitFlagGuards_ElidesInterleavedXorpsAndTwoPassAdjacentGuards()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;

            // Case 1: cmpb [flag], al + xorps + 18 zero-inits + jne + lea/call/mov [flag], 1
            var interleaved = Assemble64(a =>
            {
                var skip = a.CreateLabel();
                a.xorps(xmm0, xmm0);
                a.xor(eax, eax);
                a.AddInstruction(Instruction.Create(Code.Cmp_rm8_r8, new MemoryOperand(Register.RIP, (long)InitFlag1Va), Register.AL));
                a.xorps(xmm1, xmm1);
                for (var i = 0; i < 18; i++)
                    a.movups(__xmmword_ptr[rbx + (i * 16)], xmm0);
                a.jne(skip);
                a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)Usage1Va)));
                a.call(MetadataInitVa);
                a.AddInstruction(Instruction.Create(Code.Mov_rm8_imm8, new MemoryOperand(Register.RIP, (long)InitFlag1Va), 1));
                a.Label(ref skip);
                a.ret();
            });

            // Case 2: movzx r8d, [flag1]; test r8b, r8b; jne skip1; lea/call/mov r8b,1/mov [flag1],r8b;
            //         cmpb [flag2], 0; jne skip2; lea/call/mov [flag2], 1; movzx r8d, [flag1]; ret
            var adjacent = Assemble64(a =>
            {
                var skip1 = a.CreateLabel();
                var skip2 = a.CreateLabel();
                a.AddInstruction(Instruction.Create(Code.Movzx_r32_rm8, Register.R8D, new MemoryOperand(Register.RIP, (long)InitFlag1Va)));
                a.test(r8b, r8b);
                a.jne(skip1);
                a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)Usage1Va)));
                a.call(MetadataInitVa);
                a.mov(r8b, 1);
                a.AddInstruction(Instruction.Create(Code.Mov_rm8_r8, new MemoryOperand(Register.RIP, (long)InitFlag1Va), Register.R8L));
                a.Label(ref skip1);
                a.AddInstruction(Instruction.Create(Code.Cmp_rm8_imm8, new MemoryOperand(Register.RIP, (long)InitFlag2Va), 0));
                a.jne(skip2);
                a.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RCX, new MemoryOperand(Register.RIP, (long)Usage2Va)));
                a.call(MetadataInitVa);
                a.AddInstruction(Instruction.Create(Code.Mov_rm8_imm8, new MemoryOperand(Register.RIP, (long)InitFlag2Va), 1));
                a.Label(ref skip2);
                a.AddInstruction(Instruction.Create(Code.Movzx_r32_rm8, Register.R8D, new MemoryOperand(Register.RIP, (long)InitFlag1Va)));
                a.ret();
            });

            using var image = new TestImage64();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var usages = (Dictionary<ulong, MetadataUsage>)reg.MetadataUsages;
            usages[Usage1Va] = new MetadataUsage(Usage1Va, MetadataUsageKind.TypeInfo, 1);
            usages[Usage2Va] = new MetadataUsage(Usage2Va, MetadataUsageKind.TypeInfo, 2);
            MetadataUsage? TryUsage(ulong va) => usages.GetValueOrDefault(va);
            RuntimeHelperKind HelperKind(ulong va) =>
                va == MetadataInitVa ? RuntimeHelperKind.MetadataInit : RuntimeHelperKind.Unknown;

            var g1 = new BlockGraph(interleaved, reg, helperKind: HelperKind, tryGetUsage: TryUsage);
            Assert.Equal(1, g1.ElidedGuards);
            var storeIdx1 = Enumerable.Range(0, interleaved.Count)
                .First(i => interleaved[i].Mnemonic == Mnemonic.Mov && interleaved[i].IsIPRelativeMemoryOperand
                    && interleaved[i].IPRelativeMemoryAddress == InitFlag1Va);
            Assert.Contains(storeIdx1, g1.Elided);

            var g2 = new BlockGraph(adjacent, reg, helperKind: HelperKind, tryGetUsage: TryUsage);
            Assert.Equal(2, g2.ElidedGuards);
            var flag1Store = Enumerable.Range(0, adjacent.Count)
                .First(i => adjacent[i].Mnemonic == Mnemonic.Mov && adjacent[i].Op0Kind == OpKind.Memory
                    && adjacent[i].IPRelativeMemoryAddress == InitFlag1Va);
            var flag2Store = Enumerable.Range(0, adjacent.Count)
                .First(i => adjacent[i].Mnemonic == Mnemonic.Mov && adjacent[i].Op0Kind == OpKind.Memory
                    && adjacent[i].IPRelativeMemoryAddress == InitFlag2Va);
            Assert.Contains(flag1Store, g2.Elided);
            Assert.Contains(flag2Store, g2.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    private sealed class TestImage64(byte[]? data = null) : IBinaryImage
    {
        private readonly byte[] _data = data ?? [];
        public string Path => "empty64.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => 0x180000000;
        public IReadOnlyList<BinarySection> Sections => _data.Length == 0
            ? []
            : [new BinarySection(".rdata", 0x1000, (ulong)_data.Length, 0, _data.Length,
                IsExecutable: false, IsWritable: false, IsReadable: true)];
        public ReadOnlyMemory<byte> Data => _data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset)
        {
            if (_data.Length > 0 && rva >= 0x1000 && rva - 0x1000 < (ulong)_data.Length)
            {
                fileOffset = (long)(rva - 0x1000);
                return true;
            }
            fileOffset = 0;
            return false;
        }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
