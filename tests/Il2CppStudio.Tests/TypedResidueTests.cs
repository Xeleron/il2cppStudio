using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: in-method typed recovery. A recovered
/// inlined type test elides its whole hierarchy core when the scratch
/// registers are dead at both successors (otherwise the core stays visible),
/// and a struct chunk whose bytes are exactly covered by proven scalar fields
/// emits field-wise packed bits at a numeric consumer, while an uncovered
/// chunk or a reference lane stays native residue. Generic shapes only.
/// </summary>
public sealed class TypedResidueTests
{
    private const ulong BaseVa = 0x180001000;
    private const ulong TypeInfoVa = 0x180100000;

    private static (EmitContext Ctx, CilInstructionCollection Il, ModuleDefinition Module) NewEmitContext()
    {
        var module = new ModuleDefinition("TypedResidue", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var intrinsicsType = new TypeDefinition("NativeIntrinsics", "Il2CppStudio.Native",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed, corlib.Object.Type);
        MethodDefinition Dummy(string name, MethodSignature sig)
        {
            var m = new MethodDefinition(name, MethodAttributes.Public | MethodAttributes.Static, sig);
            intrinsicsType.Methods.Add(m);
            return m;
        }
        var reinterpret = Dummy("Reinterpret",
            MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [corlib.Object]));
        reinterpret.GenericParameters.Add(new GenericParameter("T"));
        var intrinsics = new NativeIntrinsics
        {
            Type = intrinsicsType,
            Asm = Dummy("Asm", MethodSignature.CreateStatic(corlib.Int64, 0, [corlib.String])),
            Stmt = Dummy("Stmt", MethodSignature.CreateStatic(corlib.Void, 0, [corlib.String])),
            CallNative = Dummy("CallNative", MethodSignature.CreateStatic(corlib.Int64, 0,
                [corlib.String, corlib.Int64, corlib.Int64, corlib.Int64, corlib.Int64])),
            Reinterpret = reinterpret,
            AsRef = Dummy("AsRef",
                MethodSignature.CreateStatic(new GenericParameterSignature(GenericParameterType.Method, 0), 1, [corlib.Object])),
        };
        module.TopLevelTypes.Add(intrinsicsType);
        var il = new CilInstructionCollection(new CilMethodBody());
        return (new EmitContext(il, module, intrinsics), il, module);
    }

    private static bool EmitsNative(CilInstructionCollection il) =>
        il.Any(i => i.OpCode.Code == CilCode.Call
            && i.Operand is MethodDefinition { Name.Value: "Asm" or "Stmt" or "CallNative" });

    [Fact]
    public void PackedChunk_TwoIntFields_EmitsMaskedShiftedBits()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var lo = new LocalExpr(new CilLocalVariable(corlib.Int32));
        var hi = new LocalExpr(new CilLocalVariable(corlib.Int32));
        var packed = new PackedChunkExpr(
            [new PackedLane(0, 4, lo), new PackedLane(4, 4, hi)], totalSize: 8);

        packed.Emit(ctx);

        Assert.False(EmitsNative(il));
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Shl);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Or);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.And);
    }

    [Fact]
    public void PackedChunk_ByteAndFloatLanes_EmitsBitsWithoutNative()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var flag = new LocalExpr(new CilLocalVariable(corlib.Boolean));
        var value = new LocalExpr(new CilLocalVariable(corlib.Single));
        var packed = new PackedChunkExpr(
            [new PackedLane(0, 1, flag), new PackedLane(4, 4, value)], totalSize: 8);

        packed.Emit(ctx);

        Assert.False(EmitsNative(il));
        // The float lane moves as raw bits through BitConverter, never a
        // numeric conversion and never a native intrinsic.
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call
            && i.Operand is MemberReference { Name.Value: "SingleToInt32Bits" });
    }

    [Fact]
    public void StructChunk_WithPackedValue_NumericConsumerEmitsPackedBits()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var structType = new TypeReference(module, corlib.CorLibScope, "System", "DateTime")
            .ToTypeSignature(isValueType: true);
        var local = new LocalExpr(new CilLocalVariable(structType));
        var field = new LocalExpr(new CilLocalVariable(corlib.Int32));
        var chunk = new StructChunkExpr(local, 0, 8)
        {
            Coverage = "fields",
            PackedValue = new PackedChunkExpr(
                [new PackedLane(0, 4, field), new PackedLane(4, 4, field)], totalSize: 8),
        };

        Expr.EmitAs(ctx, chunk, corlib.Int64);

        Assert.False(EmitsNative(il));
    }

    [Fact]
    public void StructChunk_WithoutPackedValue_StaysNativeResidue()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var structType = new TypeReference(module, corlib.CorLibScope, "System", "DateTime")
            .ToTypeSignature(isValueType: true);
        var local = new LocalExpr(new CilLocalVariable(structType));
        // A gap or reference lane declined the packed proof at creation; the
        // numeric consumer must not invent the uncovered bytes.
        var chunk = new StructChunkExpr(local, 0, 8) { Coverage = "partial" };

        Expr.EmitAs(ctx, chunk, corlib.Int64);

        Assert.True(EmitsNative(il));
    }

    [Fact]
    public void PackedLanes_WholeScalarValue_EmitsPackedBits()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var lo = new LocalExpr(new CilLocalVariable(corlib.Int32));
        var hi = new LocalExpr(new CilLocalVariable(corlib.Int32));
        var lanes = new PackedLanesExpr(
            [new PackedLane(0, 4, lo), new PackedLane(4, 4, hi)], totalSize: 8);

        lanes.Emit(ctx);

        Assert.False(EmitsNative(il));
    }

    [Fact]
    public void PackedLanes_ReferenceLane_StaysNativeResidue()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var reference = new LocalExpr(new CilLocalVariable(corlib.Object));
        var lanes = new PackedLanesExpr([new PackedLane(0, 8, reference)], totalSize: 8);

        lanes.Emit(ctx);

        Assert.True(EmitsNative(il));
    }

    private static IReadOnlyList<Instruction> Assemble(Action<Assembler> build)
    {
        var asm = new Assembler(64);
        build(asm);
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var bytes = stream.ToArray();
        var decoder = Decoder.Create(64, bytes, BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static BlockGraph MakeGraph(IReadOnlyList<Instruction> ins)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var image = new TestImage();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(ins, reg, tryGetUsage: va =>
                va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 42) : null);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    private static void TypeTestCore(Assembler a, Label fail)
    {
        a.mov(r9, __qword_ptr[rcx]);
        a.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.R8,
            new MemoryOperand(Register.RIP, (long)TypeInfoVa)));
        a.movzx(eax, __byte_ptr[r8 + 0x130]);
        a.cmp(__byte_ptr[r9 + 0x130], al);
        a.jb(fail);
        a.movzx(edx, al);
        a.mov(rax, __qword_ptr[r9 + 0xC8]);
        a.cmp(__qword_ptr[rax + rdx * 8 - 8], r8);
        a.jne(fail);
    }

    [Fact]
    public void TypeTest_DeadScratch_ElidesWholeCore()
    {
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var done = a.CreateLabel();
            TypeTestCore(a, fail);
            a.mov(eax, 1);
            a.jmp(done);
            a.Label(ref fail);
            a.xor(eax, eax);
            a.Label(ref done);
            a.ret();
        });

        var graph = MakeGraph(ins);

        Assert.Single(graph.TypeTestBranches);
        // Depth load/compare, index widening and hierarchy load/compare are
        // plumbing once the branch is recovered and scratch is dead.
        for (var i = 2; i <= 7; i++)
            Assert.Contains(i, graph.Elided);
    }

    [Fact]
    public void TypeTest_LiveScratch_KeepsCoreVisible()
    {
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var done = a.CreateLabel();
            TypeTestCore(a, fail);
            a.mov(eax, edx);
            a.jmp(done);
            a.Label(ref fail);
            a.xor(eax, eax);
            a.Label(ref done);
            a.ret();
        });

        var graph = MakeGraph(ins);

        Assert.Single(graph.TypeTestBranches);
        // The index register is read on the success path, so the core that
        // produced it must stay; only the depth branch is elided.
        Assert.DoesNotContain(2, graph.Elided);
        Assert.DoesNotContain(6, graph.Elided);
    }

    private sealed class BarrierImage(ulong imageBase, byte[] data) : IBinaryImage
    {
        private readonly List<BinarySection> _sections =
        [
            new(".text", 0, (ulong)data.Length, 0, (uint)data.Length, IsExecutable: true, IsWritable: false, IsReadable: true),
            new(".data", 0x100, 0x50000, 0, 0, IsExecutable: false, IsWritable: true, IsReadable: true),
        ];
        public string Path => "synthetic.dll";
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
    [InlineData(0x20, true)]
    [InlineData(0x28, false)]
    public void WriteBarrier_GenericAffineAddress_RequiresExactStoreForm(int displacement, bool elides)
    {
        const ulong baseVa = 0x1000;
        const ulong flagVa = 0x2000;
        const ulong tableVa = 0x3000;
        var asm = new Assembler(64);
        var retry = asm.CreateLabel();
        var join = asm.CreateLabel();
        asm.mov(eax, __dword_ptr[flagVa]);
        asm.lea(rbx, __qword_ptr[tableVa]);
        asm.mov(__qword_ptr[rdi + rsi * 8 + 0x20], rcx);
        asm.test(eax, eax);
        asm.je(join);
        // Generic affine sequence no named variant matches: widen, scale,
        // add the base, add the header displacement, then shift.
        asm.movsxd(r8, esi);
        asm.shl(r8, 3);
        asm.add(r8, rdi);
        asm.add(r8, displacement);
        asm.shr(r8, 12);
        asm.and(r8d, 0x1FFFFF);
        asm.mov(eax, r8d);
        asm.shr(rax, 6);
        asm.lea(rdx, __qword_ptr[rax * 8]);
        asm.add(rdx, rbx);
        asm.and(r8d, 63);
        var card = __qword_ptr[rdx + 0x100];
        asm.prefetchw(card);
        asm.nop();
        asm.Label(ref retry);
        asm.mov(rax, card);
        asm.mov(rcx, rax);
        asm.bts(rcx, r8);
        asm.@lock.cmpxchg(card, rcx);
        asm.jne(retry);
        asm.Label(ref join);
        asm.xor(eax, eax);
        asm.ret();
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), baseVa);
        var bytes = stream.ToArray();
        var decoder = Decoder.Create(64, bytes, baseVa);
        var instructions = new List<Instruction>();
        while (decoder.IP < baseVa + (ulong)bytes.Length)
        {
            var ins = decoder.Decode();
            if ((ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                && ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None
                && ins.MemoryDisplacement64 >= 0x2000)
            {
                ins.MemoryBase = Register.RIP;
                ins.MemoryDisplSize = 8;
            }
            instructions.Add(ins);
        }

        using var img = new BarrierImage(baseVa, new byte[0x100]);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(img));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var graph = new BlockGraph(instructions, reg, elideColdGuards: false);
            Assert.Equal(elides ? 1 : 0, graph.ElidedGuards);
            // The reference store itself is never elided.
            Assert.DoesNotContain(
                instructions.FindIndex(ins => ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Memory }),
                graph.Elided);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Fact]
    public void DelegateForward_ScalarKindMustMatchExactly()
    {
        var module = new ModuleDefinition("TypedResidueDelegate", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var text = new LocalExpr(new CilLocalVariable(corlib.String));
        var length = new StringLengthExpr(text);

        Assert.True(CallDispatcher.CanForwardDelegateArgument(length, corlib.Int32, null!));
        Assert.False(CallDispatcher.CanForwardDelegateArgument(length, corlib.Int64, null!));
        Assert.False(CallDispatcher.CanForwardDelegateArgument(length, corlib.String, null!));
    }

    [Fact]
    public void ExactBox_TypedValueToObject_BoxesSourceTypeOnly()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var flag = new LocalExpr(new CilLocalVariable(corlib.Boolean));

        Expr.EmitAs(ctx, flag, corlib.Object);

        // The boxed type is the source type (bool), not the stack kind's
        // default (int), and no reinterpretation follows the box.
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Box
            && i.Operand is ITypeDefOrRef { FullName: "System.Boolean" });
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void ExactBox_StructToProvenInterface_BoxesAndCasts()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var iface = new TypeDefinition("Synthetic", "ISynthetic",
            TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract, null);
        var valueType = new TypeReference(module, corlib.CorLibScope, "System", "ValueType");
        var structType = new TypeDefinition("Synthetic", "SyntheticValue",
            TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        structType.Interfaces.Add(new InterfaceImplementation(iface));
        module.TopLevelTypes.Add(iface);
        module.TopLevelTypes.Add(structType);
        var value = new LocalExpr(new CilLocalVariable(structType.ToTypeSignature(true)));

        Expr.EmitAs(ctx, value, iface.ToTypeSignature(false));

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Box);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Castclass);
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void ExactBox_StructToExternalGenericInterface_BoxesAndCasts()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var valueType = new TypeReference(module, corlib.CorLibScope, "System", "ValueType");
        var structType = new TypeDefinition("Synthetic", "SyntheticValue",
            TypeAttributes.Public | TypeAttributes.Sealed, valueType);
        var equatable = new TypeReference(module, corlib.CorLibScope, "System", "IEquatable`1");
        var target = new GenericInstanceTypeSignature(equatable, false,
            [structType.ToTypeSignature(true)]);
        // The implemented interface is a type specification naming the
        // external generic interface with exact arguments; the source
        // definition's interface list is the proof, no target definition
        // needs to resolve in-module.
        structType.Interfaces.Add(new InterfaceImplementation(
            new TypeSpecification(target)));
        module.TopLevelTypes.Add(structType);
        var value = new LocalExpr(new CilLocalVariable(structType.ToTypeSignature(true)));

        Expr.EmitAs(ctx, value, target);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Box);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Castclass);
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void ExactBox_UnprovenTargets_DeclineToReinterpret()
    {
        var corlibModule = NewEmitContext();
        var corlib = corlibModule.Module.CorLibTypeFactory;

        // A struct flowing into a string slot is not a boxing conversion.
        var structType = new TypeReference(corlibModule.Module, corlib.CorLibScope, "System", "DateTime")
            .ToTypeSignature(isValueType: true);
        Expr.EmitAs(corlibModule.Ctx, new LocalExpr(new CilLocalVariable(structType)), corlib.String);
        Assert.Contains(corlibModule.Il, i => i.OpCode.Code == CilCode.Call);

        // Untyped 64-bit bits into an object slot may be a pointer; boxing
        // them as a long would invent the value's type.
        var untyped = NewEmitContext();
        Expr.EmitAs(untyped.Ctx, new ConstExpr(0x1234, ValueKind.I8),
            untyped.Module.CorLibTypeFactory.Object);
        Assert.Contains(untyped.Il, i => i.OpCode.Code == CilCode.Call);

        // A long value truncated to the 32-bit stack kind cannot box as a
        // long from the narrower stack slot.
        var mismatch = NewEmitContext();
        Expr.Convert(mismatch.Ctx, ValueKind.I4, ValueKind.Ref,
            mismatch.Module.CorLibTypeFactory.Object,
            mismatch.Module.CorLibTypeFactory.Int64);
        Assert.Contains(mismatch.Il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void MulHi_EmitsBigMulWithOutLow()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        ctx.NewLocal = t => new CilLocalVariable(t);
        var a = new LocalExpr(new CilLocalVariable(corlib.Int64));
        var b = new LocalExpr(new CilLocalVariable(corlib.Int64));

        new MulHiExpr(a, b, signed: true, corlib.Int64).Emit(ctx);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call
            && i.Operand is MemberReference { Name.Value: "BigMul" });
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Ldloca);
    }

    [Fact]
    public void ExactBox_PrimitiveToKnownInterface_BoxesAndCasts()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        var comparable = new TypeReference(module, corlib.CorLibScope, "System", "IComparable`1");
        var target = new GenericInstanceTypeSignature(comparable, false, [corlib.Int32]);
        var value = new LocalExpr(new CilLocalVariable(corlib.Int32));

        Expr.EmitAs(ctx, value, target);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Box);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Castclass);
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Call);

        // An interface the primitive does not implement still declines.
        var other = NewEmitContext();
        var disposable = new TypeReference(other.Module,
            other.Module.CorLibTypeFactory.CorLibScope, "System", "IDisposable")
            .ToTypeSignature(false);
        Expr.EmitAs(other.Ctx,
            new LocalExpr(new CilLocalVariable(other.Module.CorLibTypeFactory.Int32)), disposable);
        Assert.Contains(other.Il, i => i.OpCode.Code == CilCode.Call);
    }

    [Fact]
    public void ExactBox_ExternalStructWithRegisteredInterfaces_BoxesAndCasts()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        // The source definition lives in another image: only a bare type
        // reference reaches the consumer, and the metadata interface list
        // arrives through the registry with the definition's type parameter
        // as a placeholder.
        var sourceRef = new TypeReference(module, corlib.CorLibScope, "Synthetic", "RegisteredValue`1");
        var source = new GenericInstanceTypeSignature(sourceRef, true, [corlib.Int32]);
        var equatable = new TypeReference(module, corlib.CorLibScope, "System", "IEquatable`1");
        var template = new GenericInstanceTypeSignature(equatable, false,
            [new GenericInstanceTypeSignature(sourceRef, true,
                [new GenericParameterSignature(GenericParameterType.Type, 0)])]);
        InterfaceRegistry.Register("Synthetic.RegisteredValue`1", [template]);
        try
        {
            var target = new GenericInstanceTypeSignature(equatable, false, [source]);
            Expr.EmitAs(ctx, new LocalExpr(new CilLocalVariable(source)), target);
            Assert.Contains(il, i => i.OpCode.Code == CilCode.Box);
            Assert.Contains(il, i => i.OpCode.Code == CilCode.Castclass);
            Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Call);

            // A different generic argument is not the registered interface.
            var other = NewEmitContext();
            var wrong = new GenericInstanceTypeSignature(equatable, false,
                [other.Module.CorLibTypeFactory.Int64]);
            Expr.EmitAs(other.Ctx, new LocalExpr(new CilLocalVariable(source)), wrong);
            Assert.Contains(other.Il, i => i.OpCode.Code == CilCode.Call);
        }
        finally
        {
            InterfaceRegistry.Reset();
        }
    }

    [Fact]
    public void ExactBox_NestedStructRegisteredInModelNameForm_BoxesAndCasts()
    {
        var (ctx, il, module) = NewEmitContext();
        var corlib = module.CorLibTypeFactory;
        // A nested struct definition in another image: registration
        // arrives in metadata model form (nested types joined with
        // '+') while the consumer's signature full name joins them
        // with '/'. The interface list must still prove the box, with
        // the outer type argument substituted into the template.
        var outerRef = new TypeReference(module, corlib.CorLibScope, "Synthetic", "Container`1");
        var nestedRef = new TypeReference(module, outerRef, null, "Cursor");
        var source = new GenericInstanceTypeSignature(nestedRef, true, [corlib.Int32]);
        var equatable = new TypeReference(module, corlib.CorLibScope, "System", "IEquatable`1");
        var template = new GenericInstanceTypeSignature(equatable, false,
            [new GenericParameterSignature(GenericParameterType.Type, 0)]);
        InterfaceRegistry.Register("Synthetic.Container`1+Cursor", [template]);
        try
        {
            var target = new GenericInstanceTypeSignature(equatable, false, [corlib.Int32]);
            Expr.EmitAs(ctx, new LocalExpr(new CilLocalVariable(source)), target);
            Assert.Contains(il, i => i.OpCode.Code == CilCode.Box);
            Assert.Contains(il, i => i.OpCode.Code == CilCode.Castclass);
            Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Call);

            // A different generic argument is not the registered interface.
            var other = NewEmitContext();
            var wrong = new GenericInstanceTypeSignature(equatable, false,
                [other.Module.CorLibTypeFactory.Int64]);
            Expr.EmitAs(other.Ctx, new LocalExpr(new CilLocalVariable(source)), wrong);
            Assert.Contains(other.Il, i => i.OpCode.Code == CilCode.Call);

            // A conflicting registration under the other name form is
            // ambiguous: neither list may prove a box afterwards.
            var disposable = new TypeReference(module, corlib.CorLibScope, "System", "IDisposable")
                .ToTypeSignature(false);
            InterfaceRegistry.Register("Synthetic.Container`1/Cursor", [disposable]);
            var ambiguous = NewEmitContext();
            Expr.EmitAs(ambiguous.Ctx, new LocalExpr(new CilLocalVariable(source)), target);
            Assert.Contains(ambiguous.Il, i => i.OpCode.Code == CilCode.Call);
        }
        finally
        {
            InterfaceRegistry.Reset();
        }
    }

    private sealed class TestImage : IBinaryImage
    {
        public string Path => "empty.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => BaseVa;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
