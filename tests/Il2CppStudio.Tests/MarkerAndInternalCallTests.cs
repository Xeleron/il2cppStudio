using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Tests;

/// <summary>Synthetic shapes for the F1 marker/layout paths and F2 internal-call scan guards and fallbacks.</summary>
public sealed class F1F2SyntheticTests
{
    [Fact]
    public void ObjectAllocationKeepsExternalCompilerGeneratedNestedTypeOpaque()
    {
        var caller = new ModuleDefinition("Caller");
        var dependency = new ModuleDefinition("Dependency");
        var owner = new TypeDefinition("Sample", "Factory", TypeAttributes.Public);
        var hidden = new TypeDefinition(null, "<Iterate>d__0", TypeAttributes.NestedPrivate);
        var visible = new TypeDefinition(null, "NamedIterator", TypeAttributes.NestedPublic);
        dependency.TopLevelTypes.Add(owner);
        owner.NestedTypes.Add(hidden);
        owner.NestedTypes.Add(visible);

        Assert.False(RuntimeHelperEmitter.CanNameAllocation(hidden, caller));
        Assert.True(RuntimeHelperEmitter.CanNameAllocation(hidden, dependency));
        Assert.True(RuntimeHelperEmitter.CanNameAllocation(visible, caller));
    }

    private sealed class TestImage(ulong imageBase, byte[] data) : IBinaryImage
    {
        private readonly List<BinarySection> _sections = [new(".text", 0, (ulong)data.Length, 0, (uint)data.Length, IsExecutable: true, IsWritable: false, IsReadable: true)];
        public string Path => "synthetic.bin";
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

    private const ulong BaseVa = 0x1000_0000UL;
    private const ulong SignatureVa = BaseVa + 0x100;
    private const ulong CacheVa = BaseVa + 0x200;
    private const ulong ResolverVa = BaseVa + 0x400;

    private static List<Instruction> Decode(byte[] code)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return list;
    }

    private static byte[] IcallSequence(bool withCacheTest = true, bool withNullTrap = true, int? foreignEntryOffset = null)
    {
        var buf = new byte[0x500];
        // mov rax, [rip+CacheVa]; test rax,rax; jne ready; lea rcx,[rip+SignatureVa]; call ResolverVa;
        // test rax,rax; je trap; mov [rip+CacheVa], rax; ready: call rax; trap: ret
        var code = new List<byte> {
            0x48, 0x8B, 0x05, 0xF9, 0x01, 0x00, 0x00,
            withCacheTest ? (byte)0x48 : (byte)0x90, withCacheTest ? (byte)0x85 : (byte)0x90, withCacheTest ? (byte)0xC0 : (byte)0x90,
            0x75, 0x1C,
            0x48, 0x8D, 0x0D, 0xED, 0x00, 0x00, 0x00,
            0xE8, 0xE8, 0x03, 0x00, 0x00,
            0x48, 0x85, 0xC0,
            withNullTrap ? (byte)0x0F : (byte)0x90, withNullTrap ? (byte)0x84 : (byte)0x90, withNullTrap ? (byte)0x09 : (byte)0x90,
            withNullTrap ? (byte)0x00 : (byte)0x90, withNullTrap ? (byte)0x00 : (byte)0x90, withNullTrap ? (byte)0x00 : (byte)0x90,
            0x48, 0x89, 0x05, 0xD8, 0x01, 0x00, 0x00,
            0xFF, 0xD0,
            0xC3,
        };
        if (foreignEntryOffset is int offset) code.AddRange([0xEB, unchecked((byte)(offset - code.Count - 2))]);
        code.CopyTo(buf, 0);
        System.Text.Encoding.ASCII.GetBytes("Demo.Clock::GetScale()\0").CopyTo(buf, 0x100);
        return buf;
    }

    [Fact]
    public void InternalCallScan_ResolvesCacheAndElidesWin64ColdGuard()
    {
        using var img = new TestImage(BaseVa, IcallSequence());
        var reader = new VirtualReader(img);
        var instructions = Decode(IcallSequence());
        var scan = InternalCallScan.Scan(instructions, reader,
            va => va == ResolverVa ? RuntimeHelperKind.ResolveInternalCall : RuntimeHelperKind.Unknown,
            signature => signature == "Demo.Clock::GetScale()" ? 42 : -1, 8);

        Assert.Equal(42, scan.CacheGlobals[CacheVa]);
        Assert.Equal(42, scan.CacheCalls[BaseVa + 0x28]);
        Assert.Equal(1, scan.ElidedGuards);
        // branch through the cache store is the cold range (indices 2..7)
        Assert.All(Enumerable.Range(2, 6), i => Assert.Contains(i, scan.PreElided));
        Assert.DoesNotContain(1, scan.PreElided);
        Assert.DoesNotContain(8, scan.PreElided);
    }

    [Theory]
    [InlineData(0x0C)]
    [InlineData(0x28)]
    public void InternalCallScan_DoesNotNarrowCallOrElideGuardWithForeignEntry(int offset)
    {
        var code = IcallSequence(foreignEntryOffset: offset);
        using var img = new TestImage(BaseVa, code);
        var scan = InternalCallScan.Scan(Decode(code), new VirtualReader(img),
            va => va == ResolverVa ? RuntimeHelperKind.ResolveInternalCall : RuntimeHelperKind.Unknown,
            _ => 42, 8);

        Assert.Empty(scan.CacheCalls);
        Assert.Empty(scan.PreElided);
        Assert.Equal(0, scan.ElidedGuards);
    }

    [Fact]
    public void RgctxMethodOrigin_RequiresSameMethodAndClassAndInflatesMethodParameters()
    {
        var module = new ModuleDefinition("GenericOrigin", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var owner = new Il2CppGenericContainer(7, 1, 1, 0);
        var target = new Il2CppMethodSpecRecord(7, 0, 1);
        var origin = new Il2CppMethodSpecRecord(7, 0, 2);
        GenericInstanceMethodSignature? Read(int index) => index switch
        {
            0 => new GenericInstanceMethodSignature([module.CorLibTypeFactory.Int32]),
            1 => new GenericInstanceMethodSignature([new GenericParameterSignature(GenericParameterType.Method, 0)]),
            2 => new GenericInstanceMethodSignature([module.CorLibTypeFactory.String]),
            _ => null,
        };

        Assert.True(MemoryResolver.CanUseMethodOrigin(target, origin, owner, Read));
        Assert.False(MemoryResolver.CanUseMethodOrigin(target, origin with { MethodInstIndex = -1 }, owner, Read));
        Assert.False(MemoryResolver.CanUseMethodOrigin(target, origin with { MethodDefinitionIndex = 8 }, owner, Read));
        Assert.False(MemoryResolver.CanUseMethodOrigin(target, origin with { ClassInstIndex = 2 }, owner, Read));
        Assert.False(MemoryResolver.CanUseMethodOrigin(target with { MethodInstIndex = 0 }, origin, owner, Read));
    }

    [Fact]
    public void RgctxSlotArguments_AreClosedInTheOriginsTwoSeparateScopes()
    {
        var module = new ModuleDefinition("GenericOrigin", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var classArg = new GenericParameterSignature(GenericParameterType.Type, 0);
        var methodArg = new GenericParameterSignature(GenericParameterType.Method, 1);
        TypeSignature[] slot = [methodArg, classArg.MakeSzArrayType(), corlib.Boolean];
        var classContext = new GenericInstanceMethodSignature([corlib.String]);
        var methodContext = new GenericInstanceMethodSignature([corlib.Int32, corlib.Int64]);
        var closed = Assert.IsType<TypeSignature[]>(MemoryResolver.CloseRgctxArguments(slot, classContext, methodContext));
        Assert.True(closed.SequenceEqual([corlib.Int64, corlib.String.MakeSzArrayType(), corlib.Boolean], SignatureComparer.Default));
        Assert.Null(MemoryResolver.CloseRgctxArguments(slot, null, methodContext));
        Assert.Null(MemoryResolver.CloseRgctxArguments(slot, classContext, new GenericInstanceMethodSignature([corlib.Int32])));
        Assert.Null(MemoryResolver.CloseRgctxArguments(slot, new GenericInstanceMethodSignature([corlib.Object]), methodContext));
        Assert.Null(MemoryResolver.CloseRgctxArguments([methodArg, corlib.Object], classContext, methodContext));
        Assert.Null(MemoryResolver.CloseRgctxArguments(slot, classContext, new GenericInstanceMethodSignature([corlib.Int32, methodArg])));
    }

    [Fact]
    public void NestedRgctxSlotArguments_UseCallerClassParametersWithoutReinterpretingTheirIndices()
    {
        var module = new ModuleDefinition("GenericOrigin", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var callerType = new GenericParameterSignature(GenericParameterType.Type, 0);
        var callerVector = callerType.MakeSzArrayType();
        var helperType = new GenericParameterSignature(GenericParameterType.Type, 0);
        var helperMethod = new GenericParameterSignature(GenericParameterType.Method, 1);
        var classContext = new GenericInstanceMethodSignature([callerVector]);
        var methodContext = new GenericInstanceMethodSignature([module.CorLibTypeFactory.Int64, callerType]);

        var closed = Assert.IsType<TypeSignature[]>(MemoryResolver.CloseRgctxArguments([helperMethod, helperType],
            classContext, methodContext, allowCallerParameters: true));
        Assert.True(closed.SequenceEqual([callerType, callerVector], SignatureComparer.Default));
        Assert.Null(MemoryResolver.CloseRgctxArguments([helperMethod, helperType], classContext, null, allowCallerParameters: true));
        Assert.Null(MemoryResolver.CloseRgctxArguments([helperType],
            new GenericInstanceMethodSignature([module.CorLibTypeFactory.Object.MakeSzArrayType()]), null, allowCallerParameters: true));
    }

    [Fact]
    public void RgctxClassScope_RequiresTheActualEntryMethodInfoAndExactCallerType()
    {
        var entry = new MarkerExpr(MarkerKind.MethodInfo, 4, "method") { IsEntryMethodInfo = true };
        var observed = new MarkerExpr(MarkerKind.MethodInfo, 4, "method");
        var scope = new MarkerExpr(MarkerKind.RgctxData, 3, "scope") { Origin = entry };
        Assert.True(MemoryResolver.IsEntryClassRgctx(scope, 3));
        Assert.False(MemoryResolver.IsEntryClassRgctx(scope, 2));
        Assert.False(MemoryResolver.IsEntryClassRgctx(new MarkerExpr(MarkerKind.RgctxData, 3, "scope") { Origin = observed }, 3));
    }

    [Fact]
    public void RgctxClassScope_UsesRegisteredClassOwnerButNotMethodArguments()
    {
        var module = new ModuleDefinition("GenericOrigin", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var spec = new Il2CppMethodSpecRecord(0, 7, 9);
        Il2CppMethodDefinition[] methods = [new Il2CppMethodDefinition { DeclaringType = 3 }];
        var usage = new MetadataUsage(BaseVa, MetadataUsageKind.MethodRef, 0);
        var origin = new MarkerExpr(MarkerKind.MethodInfo, 0, "method", usage: usage);
        var scope = new MarkerExpr(MarkerKind.RgctxData, 3, "scope") { Origin = origin };

        Assert.Equal((3, spec), MemoryResolver.ReadRegisteredClassRgctxOrigin(scope, [spec], methods));
        Assert.Null(MemoryResolver.ReadRegisteredClassRgctxOrigin(scope, [spec with { ClassInstIndex = -1 }], methods));
        Assert.Null(MemoryResolver.ReadRegisteredClassRgctxOrigin(scope, [spec with { MethodDefinitionIndex = 1 }], methods));
        Assert.Null(MemoryResolver.ReadRegisteredClassRgctxOrigin(scope, [spec], [methods[0] with { DeclaringType = 2 }]));
        var derived = new MarkerExpr(MarkerKind.MethodInfo, 0, "derived", usage: usage with { Va = 0 });
        Assert.Null(MemoryResolver.ReadRegisteredClassRgctxOrigin(
            new MarkerExpr(MarkerKind.RgctxData, 3, "scope") { Origin = derived }, [spec], methods));
        Assert.Null(MemoryResolver.ReadRegisteredClassRgctxOrigin(
            new MarkerExpr(MarkerKind.RgctxData, 3, "scope", baseExpr: origin) { Origin = origin }, [spec], methods));

        var classArg = new GenericParameterSignature(GenericParameterType.Type, 0);
        var methodArg = new GenericParameterSignature(GenericParameterType.Method, 0);
        var classContext = new GenericInstanceMethodSignature([corlib.String]);
        Assert.Equal([corlib.String], MemoryResolver.CloseRgctxArguments([classArg], classContext, null));
        Assert.Null(MemoryResolver.CloseRgctxArguments([methodArg], classContext, null));
    }

    [Fact]
    public void RelatedMethodSpec_RequiresWrapperAndUniqueClosedSpec()
    {
        var module = new ModuleDefinition("RelatedSpec", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var typeArg = new GenericParameterSignature(GenericParameterType.Type, 0);
        Il2CppTypeDefinition[] types =
        [
            new() { GenericContainerIndex = 0 },
            new() { GenericContainerIndex = 1 },
        ];
        Il2CppGenericContainer[] containers =
        [
            new(0, 1, 0, 0),
            new(1, 1, 0, 0),
        ];
        Il2CppMethodDefinition[] methods =
        [
            new() { NameIndex = 0, DeclaringType = 0, ParameterCount = 1 },
            new() { NameIndex = 0, DeclaringType = 1, ParameterCount = 1 },
        ];
        // 0: open template, 1: concrete origin wrapper argument, 2: concrete candidate, 3: other argument.
        GenericInstanceMethodSignature? Read(int index) => index switch
        {
            0 => new GenericInstanceMethodSignature([typeArg]),
            1 or 2 => new GenericInstanceMethodSignature([corlib.String]),
            3 => new GenericInstanceMethodSignature([corlib.Int32]),
            _ => null,
        };
        static string Name(int _) => "Run";
        var template = new Il2CppMethodSpecRecord(0, 0, -1);
        var origin = new Il2CppMethodSpecRecord(1, 1, -1);
        var candidate = new Il2CppMethodSpecRecord(0, 2, -1);
        var other = new Il2CppMethodSpecRecord(0, 3, -1);
        bool wraps(int originType, int targetType, TypeSignature[] args) =>
            originType == 1 && targetType == 0 && args.Length == 1 && args[0] is not GenericParameterSignature;

        Assert.Equal(2, MemoryResolver.CloseRelatedMethodSpec(
            [template, origin, candidate, other], methods, types, containers, Name, Read, wraps, 0, 1));
        // Missing wrapper: origin does not expose the target declaring type with its class arguments.
        Assert.Equal(-1, MemoryResolver.CloseRelatedMethodSpec(
            [template, origin, candidate], methods, types, containers, Name, Read, (_, _, _) => false, 0, 1));
        // No closed spec in the registration table.
        Assert.Equal(-1, MemoryResolver.CloseRelatedMethodSpec(
            [template, origin, other], methods, types, containers, Name, Read, wraps, 0, 1));
        // Ambiguous: two distinct specs match the same closed instantiation.
        Assert.Equal(-1, MemoryResolver.CloseRelatedMethodSpec(
            [template, origin, candidate, candidate], methods, types, containers, Name, Read, wraps, 0, 1));
        // Template must actually be open; a concrete template is not a shared-body template.
        var concreteTemplate = new Il2CppMethodSpecRecord(0, 2, -1);
        Assert.Equal(-1, MemoryResolver.CloseRelatedMethodSpec(
            [concreteTemplate, origin, candidate], methods, types, containers, Name, Read, wraps, 0, 1));
    }

    [Fact]
    public void InternalCallScan_UnresolvedSignatureKeepsResolverAndElisionInactive()
    {
        var buf = IcallSequence();
        using var img = new TestImage(BaseVa, buf);
        var reader = new VirtualReader(img);
        var instructions = Decode(buf);
        var scan = InternalCallScan.Scan(instructions, reader,
            va => va == ResolverVa ? RuntimeHelperKind.ResolveInternalCall : RuntimeHelperKind.Unknown,
            _ => -1, 8);

        Assert.Empty(scan.CacheGlobals);
        Assert.Empty(scan.PreElided);
        Assert.Equal(0, scan.ElidedGuards);
    }

    [Fact]
    public void InternalCallScan_RecordsCacheButSkipsElisionWhenGuardShapeIsIncomplete()
    {
        foreach (var buf in new[] { IcallSequence(withCacheTest: false), IcallSequence(withNullTrap: false) })
        {
            using var img = new TestImage(BaseVa, buf);
            var reader = new VirtualReader(img);
            var instructions = Decode(buf);
            var scan = InternalCallScan.Scan(instructions, reader,
                va => va == ResolverVa ? RuntimeHelperKind.ResolveInternalCall : RuntimeHelperKind.Unknown,
                _ => 42, 8);

            Assert.Equal(42, scan.CacheGlobals[CacheVa]);
            Assert.Empty(scan.PreElided);
            Assert.Equal(0, scan.ElidedGuards);
        }
    }

    [Fact]
    public void CachedInternalCallMarker_RejectsCurrentMethodWrongShapeAndOutOfRange()
    {
        var marker = new MarkerExpr(MarkerKind.MethodPointer, 7, "icall_7",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, 7));
        var methods = new Il2CppMethodDefinition[10];
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(marker, methods, 1, out _));
        methods[7] = methods[7] with { IFlags = 0x1000, GenericContainerIndex = -1 };
        Assert.True(CallDispatcher.TryReadCachedInternalCallMarker(marker, methods, 1, out var method));
        Assert.Equal(7, method);
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(marker, methods, 7, out _));
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(marker, methods.AsSpan(0, 7), 1, out _));
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(new ConstExpr(7, ValueKind.I8), methods, 1, out _));
        var metadata = new MarkerExpr(MarkerKind.MethodInfo, marker.Index, "info", usage: marker.Usage);
        var metadataPointer = new MarkerExpr(MarkerKind.MethodPointer, marker.Index, "pointer", metadata, metadata.Usage);
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(metadataPointer, methods, 1, out _));
        var methodRef = new MarkerExpr(MarkerKind.MethodPointer, 1, "icall_spec",
            usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 1));
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(methodRef, methods, -1, out _));
        Assert.False(CallDispatcher.TryReadCachedInternalCallMarker(null, methods, -1, out _));
    }

    [Fact]
    public void LabeledMarker_FindsParameterMarkerAndInterfaceTailOriginLayout()
    {
        var mod = new ModuleDefinition("F1Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, mod.CorLibTypeFactory);
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            regs.Set(Register.RDX, new MarkerExpr(MarkerKind.MethodInfo, 3, "method",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodRef, 3)));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.Unknown,
                out var usage, out var markerPos, out var iface, out var tailLayout));
            Assert.Equal(MetadataUsageKind.MethodRef, usage.Kind);
            Assert.Equal(3, usage.Index);
            Assert.Equal(1, markerPos);
            Assert.Null(iface);
            Assert.False(tailLayout);

            var methodMarker = new MarkerExpr(MarkerKind.MethodInfo, 5, "method",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, 5));
            var ifaceMarker = new MarkerExpr(MarkerKind.TypeInfo, 2, "iface") { Origin = methodMarker };
            regs.Set(Register.RDX, ifaceMarker);
            regs.Set(Register.R8, new MarkerExpr(MarkerKind.TypeInfo, 9, "receiver_type"));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.IfaceSlotTailCall,
                out usage, out markerPos, out iface, out tailLayout));
            Assert.Equal(5, usage.Index);
            Assert.Equal(0, markerPos);
            Assert.Same(ifaceMarker, iface);
            Assert.True(tailLayout);

            var rcxMarker = new MarkerExpr(MarkerKind.MethodInfo, 6, "method",
                usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, 6));
            regs.Set(Register.RCX, rcxMarker);
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.IfaceSlotTailCall,
                out usage, out markerPos, out iface, out tailLayout));
            Assert.Equal(6, usage.Index);
            Assert.Equal(0, markerPos);
            Assert.Same(ifaceMarker, iface);
            Assert.True(tailLayout);

            regs.Set(Register.R8, new ConstExpr(0, ValueKind.I8));
            Assert.True(CallDispatcher.TryFindLabeledMarker(regs, RuntimeHelperKind.IfaceSlotTailCall,
                out _, out _, out _, out tailLayout));
            Assert.False(tailLayout);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }


    [Theory]
    [InlineData(true, false, true)]
    [InlineData(false, false, false)]
    [InlineData(true, true, false)]
    public void LabeledFieldReceiver_PreservesLoadedGenericReferenceForInterfaceDispatch(
        bool interfaceDispatchLayout, bool isValueType, bool expectFieldLoad)
    {
        var module = new ModuleDefinition("Synthetic");
        var corlib = module.CorLibTypeFactory;
        var genericType = new TypeDefinition("Demo", "Receiver`1", TypeAttributes.Public);
        var fieldType = new GenericInstanceTypeSignature(genericType, isValueType, [corlib.Int32]);
        var dispatchType = new GenericInstanceTypeSignature(genericType, false, [corlib.Int64]);
        var body = new CilMethodBody();
        var local = new CilLocalVariable(corlib.Object);
        body.LocalVariables.Add(local);
        var field = new FieldDefinition("Receiver", FieldAttributes.Public, new FieldSignature(fieldType));
        var load = new FieldExpr(new LocalExpr(local), field, fieldType);
        var receiver = CallDispatcher.DeriveLabeledFieldReceiver(load, interfaceDispatchLayout);
        var context = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

        if (expectFieldLoad)
        {
            Assert.Same(load, receiver);
            new InterfaceCastExpr(receiver, dispatchType).Emit(context);
            Assert.Equal(new[] { CilOpCodes.Ldloc, CilOpCodes.Ldfld, CilOpCodes.Castclass },
                body.Instructions.Select(instruction => instruction.OpCode));
            Assert.Same(field, body.Instructions[1].Operand);
        }
        else
        {
            Assert.Same(load, Assert.IsType<AddressExpr>(receiver).Target);
            receiver.Emit(context);
            Assert.Equal(CilOpCodes.Ldflda, body.Instructions[^1].OpCode);
        }
    }

    [Theory]
    [InlineData(true, true)]
    [InlineData(false, false)]
    public void LabeledFieldReceiver_PreservesLoadedPlainReferenceForInterfaceDispatch(
        bool interfaceDispatchLayout, bool expectFieldLoad)
    {
        var module = new ModuleDefinition("Synthetic");
        var corlib = module.CorLibTypeFactory;
        var fieldType = corlib.Object;
        var dispatchType = new GenericInstanceTypeSignature(
            new TypeDefinition("Demo", "Receiver`1", TypeAttributes.Public), false, [corlib.Int64]);
        var body = new CilMethodBody();
        var local = new CilLocalVariable(corlib.Object);
        body.LocalVariables.Add(local);
        var field = new FieldDefinition("Receiver", FieldAttributes.Public, new FieldSignature(fieldType));
        var load = new FieldExpr(new LocalExpr(local), field, fieldType);
        var receiver = CallDispatcher.DeriveLabeledFieldReceiver(load, interfaceDispatchLayout);
        var context = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

        if (expectFieldLoad)
        {
            Assert.Same(load, receiver);
            new InterfaceCastExpr(receiver, dispatchType).Emit(context);
            Assert.Equal(new[] { CilOpCodes.Ldloc, CilOpCodes.Ldfld, CilOpCodes.Castclass },
                body.Instructions.Select(instruction => instruction.OpCode));
            Assert.Same(field, body.Instructions[1].Operand);
        }
        else
        {
            Assert.Same(load, Assert.IsType<AddressExpr>(receiver).Target);
            receiver.Emit(context);
            Assert.Equal(CilOpCodes.Ldflda, body.Instructions[^1].OpCode);
        }
    }

    [Fact]
    public void LabeledFieldReceiver_KeepsAddressForPlainValueTypeInInterfaceDispatch()
    {
        var module = new ModuleDefinition("Synthetic");
        var corlib = module.CorLibTypeFactory;
        var fieldType = corlib.Int32;
        var body = new CilMethodBody();
        var local = new CilLocalVariable(fieldType);
        body.LocalVariables.Add(local);
        var field = new FieldDefinition("Receiver", FieldAttributes.Public, new FieldSignature(fieldType));
        var load = new FieldExpr(new LocalExpr(local), field, fieldType);
        var receiver = CallDispatcher.DeriveLabeledFieldReceiver(load, interfaceDispatchLayout: true);
        var context = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

        Assert.Same(load, Assert.IsType<AddressExpr>(receiver).Target);
        receiver.Emit(context);
        Assert.Equal(CilOpCodes.Ldflda, body.Instructions[^1].OpCode);
    }

    [Fact]
    public void StubBuilder_WidensNestedTypeNamedByExposedSignature()
    {
        var mod = new ModuleDefinition("AccessibilityStub", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var outer = new TypeDefinition("Demo", "Outer", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        mod.TopLevelTypes.Add(outer);
        var container = new TypeDefinition("Demo", "Container", TypeAttributes.NotPublic);
        mod.TopLevelTypes.Add(container);
        var nested = new TypeDefinition(null, "_Data", TypeAttributes.NestedPrivate | TypeAttributes.BeforeFieldInit);
        container.NestedTypes.Add(nested);
        var unrelated = new TypeDefinition(null, "_Data", TypeAttributes.NestedPrivate);
        outer.NestedTypes.Add(unrelated);
        var get = new MethodDefinition("Get", MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(nested.ToTypeSignature(false)));
        outer.Methods.Add(get);

        var privateOnlyMod = new ModuleDefinition("AccessibilityPrivate", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var privateOuter = new TypeDefinition("Demo", "PrivateOuter", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        privateOnlyMod.TopLevelTypes.Add(privateOuter);
        var privateNested = new TypeDefinition(null, "Hidden", TypeAttributes.NestedPrivate | TypeAttributes.BeforeFieldInit);
        privateOuter.NestedTypes.Add(privateNested);
        privateOuter.Methods.Add(new MethodDefinition("Get", MethodAttributes.Private | MethodAttributes.Static,
            MethodSignature.CreateStatic(privateNested.ToTypeSignature(false))));

        Il2CppStudio.Core.Lifting.StubAssemblyBuilder.WidenExposedSignatureTypes(mod);
        Il2CppStudio.Core.Lifting.StubAssemblyBuilder.WidenExposedSignatureTypes(privateOnlyMod);

        Assert.Equal(TypeAttributes.NestedPublic, nested.Attributes & TypeAttributes.VisibilityMask);
        Assert.Equal(TypeAttributes.Public, container.Attributes & TypeAttributes.VisibilityMask);
        Assert.Equal(TypeAttributes.NestedPrivate, unrelated.Attributes & TypeAttributes.VisibilityMask);
        Assert.Equal(TypeAttributes.NestedPrivate, privateNested.Attributes & TypeAttributes.VisibilityMask);
    }

    [Fact]
    public void InterfaceTailDispatchShape_IsRecognizedOnWin32AndRejectsReturningHelpers()
    {
        // 32-bit tail helper: movzx ecx, word ptr [eax+0B6h]; padded body; call slow lookup; jmp [eax]
        var win32 = Convert.FromHexString(
            "0FB788B6000000" + "9090909090" + "E800000000" + "9090" + "FF20");
        var decoder32 = Decoder.Create(32, new ByteArrayCodeReader(win32), 0x1000);
        var instructions32 = new List<Instruction>();
        while (decoder32.IP < 0x1000 + (ulong)win32.Length)
        {
            decoder32.Decode(out var ins);
            instructions32.Add(ins);
        }
        Assert.True(RuntimeHelperMap.IsIfaceTailDispatchInstructions(instructions32, 0xB6));

        var withReturn = Convert.FromHexString(
            "0FB788B6000000" + "9090909090" + "E800000000" + "9090" + "C3" + "FF20");
        var decoderRet = Decoder.Create(32, new ByteArrayCodeReader(withReturn), 0x1000);
        var returning = new List<Instruction>();
        while (decoderRet.IP < 0x1000 + (ulong)withReturn.Length)
        {
            decoderRet.Decode(out var ins);
            returning.Add(ins);
        }
        Assert.False(RuntimeHelperMap.IsIfaceTailDispatchInstructions(returning, 0xB6));
    }

    [Fact]
    public void InterfaceTailDispatchShape_AcceptsOlderKlassCountOffsetOnlyWithTableLoad()
    {
        static List<Instruction> Decode(string hex)
        {
            var code = Convert.FromHexString(hex);
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1000);
            var instructions = new List<Instruction>();
            while (decoder.IP < 0x1000 + (ulong)code.Length)
            {
                decoder.Decode(out var ins);
                instructions.Add(ins);
            }
            return instructions;
        }

        // Older 64-bit layout: movzx r10d, word ptr [r8+12Ah]; mov r9, [r8+0B0h];
        // padded body; call slow lookup; jmp [rax].
        var older = Decode(
            "450FB7902A010000" + "4D8B88B0000000" + "9090909090909090" + "E800000000" + "9090" + "FF20");
        Assert.True(RuntimeHelperMap.IsIfaceTailDispatchInstructions(older, 0x12E));

        // The same count offset without the interface-offset table load declines:
        // the alternate offset alone does not prove the walk.
        var noTable = Decode(
            "450FB7902A010000" + "909090909090909090909090" + "E800000000" + "9090" + "FF20");
        Assert.False(RuntimeHelperMap.IsIfaceTailDispatchInstructions(noTable, 0x12E));

        // The current offset without the table load declines too.
        var currentNoTable = Decode(
            "450FB7902E010000" + "909090909090909090909090" + "E800000000" + "9090" + "FF20");
        Assert.False(RuntimeHelperMap.IsIfaceTailDispatchInstructions(currentNoTable, 0x12E));
    }

}
