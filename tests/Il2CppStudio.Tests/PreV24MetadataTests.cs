using System.Buffers.Binary;
using System.IO.Compression;
using System.Security.Cryptography;
using System.Text;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using AsmResolver.PE.DotNet.StrongName;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using Il2CppStudio.Core.Workspace;
using BindingFlags = System.Reflection.BindingFlags;
using Decoder = Iced.Intel.Decoder;

namespace Il2CppStudio.Tests;

public sealed class PreV24MetadataTests
{
    [Theory]
    [InlineData(0, -1)]
    [InlineData(0x1000, 0)]
    public void InternalCallSignatures_RequiresInternalCallFlagAndMatchingSignature(ushort flags, int expected)
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.Methods[0] = md.Methods[0] with { IFlags = flags, ParameterCount = 0 };
        var names = new TypeNameService(md, MetadataModel.Build(md, sink), null);
        var signatures = new InternalCallSignatures(md, names);

        Assert.Equal(expected, signatures.Resolve("Game.Player::Run()"));
        Assert.Equal(-1, signatures.Resolve("Game.Player::Run(int)"));
        Assert.Equal(-1, signatures.Resolve("Game.Player::Run() trailing"));
    }

    [Theory]
    [InlineData(0x0046, 0)]
    [InlineData(0x0146, -1)]
    public void IcfResolver_UsesBaseSlotOnlyForAnOverride(ushort callerFlags, int expected)
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _, methodRecords: 3);
        var sink = NullDiagnosticSink.Instance;
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.TypeDefinitions[1] = md.TypeDefinitions[1] with
        {
            ByvalTypeIndex = -1, ParentIndex = 0, MethodStart = 1, MethodCount = 2,
        };
        md.Methods[0] = md.Methods[0] with { Flags = 0x0146, Slot = 0, ParameterCount = 0 };
        md.Methods[1] = md.Methods[1] with { Flags = callerFlags, DeclaringType = 1, Slot = 0, ParameterCount = 0 };
        md.Methods[2] = md.Methods[2] with
        {
            Flags = 0x0146, DeclaringType = 1, Slot = 1, ParameterCount = 0,
            NameIndex = md.TypeDefinitions[1].NameIndex,
        };
        using var image = BuildSyntheticBinary(md, true, true, out var address, out _, out _);
        var registration = Il2CppRegistration.Load(image, md, sink);
        var names = new TypeNameService(md, MetadataModel.Build(md, sink), registration);
        var candidates = new NativeSymbol[] { new(address, 2, -1, "near", null), new(address, 0, -1, "base", null) };

        Assert.True(registration.TryGetType(md.TypeDefinitions[1].ParentIndex, out var parentType));
        Assert.Equal(0, names.ResolveTypeDefIndex(parentType));
        // Both candidates sit on the receiver's chain and only inheritance depth separates them:
        // that is a preference, not identity, so the choice declines.
        Assert.Null(IcfResolver.Choose(candidates, 1, md, registration, names,
            context: new IcfCallContext(CallerTypeDef: 1)));
        // An override caller identifies the base slot; a new-slot caller identifies nothing.
        Assert.Equal(expected, IcfResolver.Choose(candidates, 1, md, registration, names,
            context: new IcfCallContext(CallerTypeDef: 1, CallerMethodIndex: 1))?.MethodIndex ?? -1);
        // All-invalid candidates decline instead of falling back to the first entry.
        var invalid = new NativeSymbol[] { new(address, 999, -1, "invalid-a", null), new(address, -1, 999, "invalid-b", null) };
        Assert.Null(IcfResolver.Choose(invalid, 1, md, registration, names));
        Assert.Null(IcfResolver.Choose([invalid[0]], 1, md, registration, names));
    }

    [Fact]
    public void RgctxScope_MustMatchTheOwnerMethodAritiesExactly()
    {
        // Owner with one class and one method generic parameter: only the exact pair passes;
        // a wrong-but-plausible scope (extra argument from another call) is rejected.
        Assert.True(MemoryResolver.ScopeMatchesArities(1, 1, 1, 1));
        Assert.True(MemoryResolver.ScopeMatchesArities(0, 0, 0, 0));
        Assert.False(MemoryResolver.ScopeMatchesArities(2, 1, 1, 1));
        Assert.False(MemoryResolver.ScopeMatchesArities(1, 2, 1, 1));
        Assert.False(MemoryResolver.ScopeMatchesArities(0, 1, 1, 1));
        Assert.False(MemoryResolver.ScopeMatchesArities(1, 0, 1, 1));
    }

    [Theory]
    [InlineData(16, 192, 108, 56, 12, 20, 60)]
    [InlineData(19, 216, 112, 56, 16, 24, 60)]
    [InlineData(20, 224, 112, 56, 16, 24, 68)]
    [InlineData(21, 240, 120, 56, 16, 24, 68)]
    [InlineData(22, 256, 120, 56, 16, 24, 68)]
    [InlineData(23, 264, 104, 56, 16, 24, 68)]
    public void PreV24_HeaderAndRecordSizes_MatchUnityAbi(
        int major, int expectedHeader, int expectedTypeSize, int expectedMethodSize,
        int expectedFieldSize, int expectedImageSize, int expectedAssemblySize)
    {
        var v = new MetadataVersion(major);
        Assert.True(v.IsSupported);
        Assert.Equal(expectedHeader, MetadataHeader.SizeFor(v));
        Assert.Equal(expectedTypeSize, Il2CppTypeDefinition.SizeOf(v));
        Assert.Equal(expectedMethodSize, Il2CppMethodDefinition.SizeOf(v));
        Assert.Equal(expectedFieldSize, Il2CppFieldDefinition.SizeOf(v));
        Assert.Equal(expectedImageSize, Il2CppImageDefinition.SizeOf(v));
        Assert.Equal(expectedAssemblySize, Il2CppAssemblyDefinition.SizeOf(v));
    }

    [Theory]
    [InlineData(16)]
    [InlineData(19)]
    [InlineData(20)]
    [InlineData(21)]
    [InlineData(22)]
    [InlineData(23)]
    public void PreV24_GlobalMetadataAndModel_LoadCleanlyWithoutWarningsOrErrors(int major)
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-prev24-md-{major}-{Guid.NewGuid():N}.dat");
        try
        {
            var metaBytes = BuildSyntheticMetadata(new MetadataVersion(major), out var expectedLiteral);
            File.WriteAllBytes(tmp, metaBytes);

            var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using var md = GlobalMetadata.Load(tmp, sink);
            Assert.Equal(major, md.Version.Major);
            Assert.Equal(expectedLiteral, md.GetStringLiteral(0));
            Assert.All(md.SectionReports, r => { Assert.True(r.InBounds); Assert.True(r.Aligned); });

            var model = MetadataModel.Build(md, sink);
            var asm = Assert.Single(model.Assemblies, a => a.Name == "Assembly-CSharp");
            if (major >= 20)
                Assert.Equal(["mscorlib"], asm.References);
            else
                Assert.Empty(asm.References);

            var player = Assert.Single(model.Types, t => t.Name == "Player" && t.Namespace == "Game");
            Assert.Equal("Run", Assert.Single(player.Methods).Name);
            Assert.Equal("hp", Assert.Single(player.Fields).Name);
            Assert.Equal("Score", Assert.Single(player.Properties).Name);
            Assert.Equal("OnHit", Assert.Single(player.Events).Name);

            Assert.Empty(sink.Query(DiagnosticSeverity.Warning));
            Assert.Empty(sink.Query(DiagnosticSeverity.Error));
        }
        finally
        {
            if (File.Exists(tmp)) File.Delete(tmp);
        }
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void Export_reference_uses_the_metadata_public_key_only_when_its_token_matches(bool matchingToken)
    {
        using var rsa = RSA.Create(1024);
        var key = new StrongNamePublicKey(rsa.ExportParameters(false)).CreatePublicKeyBlob(AssemblyHashAlgorithm.Sha1);
        var token = SHA1.HashData(key)[^8..];
        Array.Reverse(token);
        if (!matchingToken) token[0] ^= 1;
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _, publicKey: key,
            publicKeyToken: BinaryPrimitives.ReadUInt64LittleEndian(token));
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        var model = MetadataModel.Build(md, sink);
        var stubs = new StubAssemblyBuilder(md, model, null, new TypeNameService(md, model, null), sink);

        var stub = stubs.GetModule(1);
        var image = Assert.IsType<byte[]>(stubs.Write(stub));
        var verifiedKey = stubs.GetVerifiedAssemblyPublicKey(1);
        var compileReference = ReferencePublicizer.Publicize(image, null, verifiedKey);
        var assembly = Assert.IsAssignableFrom<AsmResolver.DotNet.AssemblyDefinition>(
            AsmResolver.DotNet.ModuleDefinition.FromBytes(compileReference).Assembly);
        if (matchingToken)
        {
            Assert.Equal(key, assembly.PublicKey);
            Assert.Equal(token, assembly.GetPublicKeyToken());
        }
        else
        {
            Assert.Null(verifiedKey);
            Assert.Equal("B77A5C561934E089", Convert.ToHexString(assembly.GetPublicKeyToken()!));
        }
        var reference = Assert.Single(stubs.GetModule(0).Module.AssemblyReferences, r => r.Name == "mscorlib");
        Assert.Equal(token, reference.GetPublicKeyToken());
    }

    [Theory]
    [InlineData(15)]
    [InlineData(17)]
    [InlineData(18)]
    [InlineData(25)]
    [InlineData(26)]
    [InlineData(28)]
    [InlineData(30)]
    [InlineData(32)]
    public void UnshippedOrOutOfRangeMetadataVersions_ThrowUnsupportedDiagnostic(int rawVersion)
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-badver-{rawVersion}-{Guid.NewGuid():N}.dat");
        try
        {
            var buf = new byte[300];
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0, 4), MetadataHeader.ExpectedSanity);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(4, 4), rawVersion);
            File.WriteAllBytes(tmp, buf);

            var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            Assert.Throws<MetadataLoadException>(() => GlobalMetadata.Load(tmp, sink));
            Assert.Contains(sink.Query(DiagnosticSeverity.Error), e => e.Code == DiagnosticCodes.MetadataVersionUnsupported);
        }
        finally
        {
            if (File.Exists(tmp)) File.Delete(tmp);
        }
    }

    [Theory]
    [InlineData(0x10, 0, true)]
    [InlineData(0x18, 0, false)]
    [InlineData(0x18, 8, true)]
    [InlineData(0x18, 9, false)]
    [InlineData(0x18, -8, false)]
    [InlineData(-1, 0, false)]
    public void ByRefArgumentUsesTheOriginalFieldOnlyAtItsReportedOffset(int fieldOffset, int displacement, bool expectedMatch)
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with { Bitfield = 1 };
        var model = MetadataModel.Build(md, sink);
        using var image = BuildSyntheticBinary(md, true, true, out _, out _, out _, fieldOffset, Il2CppTypeEnum.I4);
        var reg = Il2CppRegistration.Load(image, md, sink);
        Assert.True(reg.IsComplete);
        var names = new TypeNameService(md, model, reg);
        var stubs = new StubAssemblyBuilder(md, model, reg, names, sink);
        var module = stubs.GetModule(0).Module;
        var owner = stubs.GetTypeDef(0)!.ToTypeSignature(true);
        var integer = module.CorLibTypeFactory.Int32;
        var caller = new MethodDefinition("Forward", MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [new ByReferenceTypeSignature(owner)]));
        Expr pointer = new ArgExpr(caller.Parameters[0], new ByReferenceTypeSignature(owner));
        if (displacement != 0)
            pointer = new BinaryExpr(CilOpCodes.Add, pointer, new ConstExpr(displacement, ValueKind.I8), ValueKind.I8);
        var resolver = new MemoryResolver(md, model, reg, names, stubs, module, MemoryResolver.BuildTypeIndex(model));
        Assert.Null(resolver.ResolveByRefFieldAddress(pointer, owner));
        Assert.Null(resolver.ResolveByRefFieldAddress(pointer, module.CorLibTypeFactory.UInt32));
        var resolved = resolver.ResolveByRefFieldAddress(pointer, integer);
        if (!expectedMatch)
        {
            Assert.Null(resolved);
            return;
        }

        var instructions = new CilMethodBody().Instructions;
        Assert.IsType<AddressExpr>(resolved).Emit(new EmitContext(instructions, module, null!));
        Assert.Collection(instructions,
            load => { Assert.Equal(CilOpCodes.Ldarg, load.OpCode); Assert.Same(caller.Parameters[0], load.Operand); },
            field => { Assert.Equal(CilOpCodes.Ldflda, field.OpCode); Assert.Same(stubs.GetFieldDef(0), field.Operand); });
    }

    [Fact]
    public void MovdReadsAProvenScalarLaneInsteadOfTheRefLikeAggregate()
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with { Bitfield = 1 };
        var model = MetadataModel.Build(md, sink);
        using var image = BuildSyntheticBinary(md, true, true, out _, out _, out _, 0x10, Il2CppTypeEnum.I4);
        var registration = Il2CppRegistration.Load(image, md, sink);
        Assert.True(registration.IsComplete);
        var names = new TypeNameService(md, model, registration);
        var stubs = new StubAssemblyBuilder(md, model, registration, names, sink);
        var module = stubs.GetModule(0).Module;
        var owner = stubs.GetTypeDef(0)!;
        var attribute = new TypeReference(module, module.CorLibTypeFactory.CorLibScope,
            "System.Runtime.CompilerServices", "IsByRefLikeAttribute");
        owner.CustomAttributes.Add(new CustomAttribute(new MemberReference(attribute, ".ctor",
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void))));
        var memory = new MemoryResolver(md, model, registration, names, stubs, module, MemoryResolver.BuildTypeIndex(model));
        var registers = new RegisterTracker(new CilMethodBody(), module.CorLibTypeFactory);
        var reader = new OperandReader(registers, new StructSlotTable(registers), memory, null!, module.CorLibTypeFactory);
        var aggregate = new LocalExpr(registers.NewLocal(owner.ToTypeSignature(true)));
        registers.Set(Register.XMM0, aggregate);

        var scalar = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString("660F7EC0"))).Decode();
        var wide = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString("66480F7EC0"))).Decode();
        var field = Assert.IsType<FieldExpr>(reader.Read(scalar, 1));
        Assert.Same(stubs.GetFieldDef(0), field.Field);
        Assert.Same(aggregate, field.Instance);
        Assert.Same(aggregate, reader.Read(wide, 1));
    }

    [Theory]
    [InlineData(29, "488B81B8000000C3", "488B8198000000C3")]
    [InlineData(108, "488B8198000000C3", "488B81B8000000C3")]
    public void StaticFieldsHelperClassifiesAndEmitsWithTheSameVersionLayout(int major, string expectedBody, string wrongBody)
    {
        var version = new MetadataVersion(major);
        var metadata = new byte[MetadataHeader.SizeFor(version)];
        BinaryPrimitives.WriteUInt32LittleEndian(metadata, MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(metadata.AsSpan(4), major);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        Assert.Equal(major, md.Version.Major);
        var model = MetadataModel.Build(md, sink);
        var names = new TypeNameService(md, model, null);
        var module = new ModuleDefinition("LayoutFixture", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var memory = new MemoryResolver(md, model, null!, names, null!, module, [], pointerSize: 8);

        static Instruction[] DecodeBody(string hex)
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(hex)));
            return [decoder.Decode(), decoder.Decode()];
        }

        var offset = MemoryResolver.StaticFieldsOffsetFor(8, major);
        Assert.True(RuntimeHelperMap.IsStaticFieldsLoadInstructions(DecodeBody(expectedBody), offset));
        Assert.False(RuntimeHelperMap.IsStaticFieldsLoadInstructions(DecodeBody(wrongBody), offset));

        const ulong helper = 0x1000;
        var map = new RuntimeHelperMap();
        typeof(RuntimeHelperMap).GetMethod("Add", BindingFlags.Instance | BindingFlags.NonPublic)!
            .Invoke(map, [helper, RuntimeHelperKind.StaticFieldsLoad, "fixture", 2]);
        var body = new CilMethodBody();
        var registers = new RegisterTracker(body, module.CorLibTypeFactory);
        var emitter = new RuntimeHelperEmitter(map, null!, module, registers, null!, mem: memory);
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            registers.Set(Register.RCX, new MarkerExpr(MarkerKind.TypeInfo, 0, "TypeInfo"));
            var context = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            Assert.Equal(HelperOutcome.Handled, emitter.Emit(context, helper, resultNullTested: false));
            var fields = Assert.IsType<MarkerExpr>(registers.Get(Register.RAX));
            Assert.Equal(MarkerKind.StaticFields, fields.Marker);
            Assert.Equal(0, fields.Index);
            Assert.Empty(body.Instructions);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(0x08u, 0x12, Il2CppTypeEnum.U2, 0, true)]
    [InlineData(0x08u, 0x14, Il2CppTypeEnum.U2, 0, false)]
    [InlineData(0x10u, 0x11, Il2CppTypeEnum.U2, 0, false)]
    [InlineData(0x08u, 0x12, Il2CppTypeEnum.I2, 0, false)]
    [InlineData(0x08u, -1, Il2CppTypeEnum.U2, 0, false)]
    [InlineData(0x08u, 0x12, Il2CppTypeEnum.U2, 1, false)]
    public void DwordLoadCombinesOnlyAnExactPairOfUnsignedWordFields(uint flags, int secondOffset, Il2CppTypeEnum secondType,
        int displacement, bool expectPair)
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _, secondField: true);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with { Flags = flags, Bitfield = 1 };
        var model = MetadataModel.Build(md, sink);
        using var image = BuildSyntheticBinary(md, true, true, out _, out _, out _, 0x10, Il2CppTypeEnum.U2,
            secondFieldOffset: secondOffset, secondFieldType: secondType);
        var registration = Il2CppRegistration.Load(image, md, sink);
        Assert.True(registration.IsComplete);
        var names = new TypeNameService(md, model, registration);
        var stubs = new StubAssemblyBuilder(md, model, registration, names, sink);
        var module = stubs.GetModule(0).Module;
        var memory = new MemoryResolver(md, model, registration, names, stubs, module, MemoryResolver.BuildTypeIndex(model))
        {
            RecoverStructMemory = true,
        };
        var body = new CilMethodBody();
        var registers = new RegisterTracker(body, module.CorLibTypeFactory);
        var owner = new LocalExpr(registers.NewLocal(stubs.GetTypeDef(0)!.ToTypeSignature(true)));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var value = memory.Load(new AddressExpr(owner), null, 1, displacement, 4);
            if (!expectPair)
            {
                Assert.False(value is BinaryExpr { Op.Code: CilCode.Or });
                return;
            }

            var packed = Assert.IsType<BinaryExpr>(value);
            Assert.Equal(ValueKind.I4, packed.Kind);
            Assert.Equal(CilCode.Or, packed.Op.Code);
            Assert.Same(stubs.GetFieldDef(0), Assert.IsType<FieldExpr>(packed.Left).Field);
            var shifted = Assert.IsType<BinaryExpr>(packed.Right);
            Assert.Equal(CilCode.Shl, shifted.Op.Code);
            Assert.Same(stubs.GetFieldDef(1), Assert.IsType<FieldExpr>(shifted.Left).Field);
            Assert.Equal(16, Assert.IsType<ConstExpr>(shifted.Right).Value);
            Assert.Same(stubs.GetFieldDef(0), Assert.IsType<FieldExpr>(memory.Load(new AddressExpr(owner), null, 1, 0, 2)).Field);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }
    }

    [Theory]
    [InlineData(0x08u, 0x10, 0x14, Il2CppTypeEnum.I4, 0, 0, true)]
    [InlineData(0x08u, 0x18, 0x1C, Il2CppTypeEnum.U4, 8, 8, true)]
    [InlineData(0x08u, 0x18, 0x1C, Il2CppTypeEnum.I4, 8, 4, false)]
    [InlineData(0x08u, 0x10, 0x18, Il2CppTypeEnum.I4, 0, 0, false)]
    [InlineData(0x08u, 0x10, -1, Il2CppTypeEnum.I4, 0, 0, false)]
    [InlineData(0x08u, 0x10, 0x14, Il2CppTypeEnum.I2, 0, 0, false)]
    [InlineData(0x10u, 0x10, 0x13, Il2CppTypeEnum.I4, 0, 0, false)]
    public void MovqProjectsOnlyCompleteNonOverlappingDwordLanes(uint flags, int firstOffset, int secondOffset,
        Il2CppTypeEnum secondType, int chunkOffset, int chunkSize, bool expected)
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _, secondField: true);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with { Flags = flags, Bitfield = 1 };
        var model = MetadataModel.Build(md, sink);
        using var image = BuildSyntheticBinary(md, true, true, out _, out _, out _, firstOffset, Il2CppTypeEnum.I4,
            secondFieldOffset: secondOffset, secondFieldType: secondType);
        var registration = Il2CppRegistration.Load(image, md, sink);
        Assert.True(registration.IsComplete);
        var names = new TypeNameService(md, model, registration);
        var stubs = new StubAssemblyBuilder(md, model, registration, names, sink);
        var module = stubs.GetModule(0).Module;
        var memory = new MemoryResolver(md, model, registration, names, stubs, module, MemoryResolver.BuildTypeIndex(model))
        {
            RecoverStructMemory = true,
        };
        var body = new CilMethodBody();
        var registers = new RegisterTracker(body, module.CorLibTypeFactory);
        var slots = new StructSlotTable(registers);
        var reader = new OperandReader(registers, slots, memory, null!, module.CorLibTypeFactory);
        var translator = new InstructionTranslators(registers, reader, new OperandWriter(registers, slots, memory), module.CorLibTypeFactory);
        var owner = new LocalExpr(registers.NewLocal(stubs.GetTypeDef(0)!.ToTypeSignature(true)));
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            registers.Set(Register.XMM0, chunkSize == 0 ? owner : new StructChunkExpr(owner, chunkOffset, chunkSize));
            var context = new EmitContext(body.Instructions, module, null!);
            Assert.True(translator.Translate(context, Decode("66480F7EC0")));
            if (!expected)
            {
                Assert.IsNotType<PackedIntsExpr>(registers.Get(Register.RAX));
                return;
            }

            var packed = Assert.IsType<PackedIntsExpr>(registers.Get(Register.RAX));
            Assert.Same(stubs.GetFieldDef(0), Assert.IsType<FieldExpr>(packed.Lo).Field);
            Assert.Same(stubs.GetFieldDef(1), Assert.IsType<FieldExpr>(packed.Hi).Field);
            Assert.Same(packed.Lo, registers.Get(Register.EAX));
            Assert.True(translator.Translate(context, Decode("48C1E820")));
            var shifted = Assert.IsType<PackedIntsExpr>(registers.Get(Register.RAX));
            Assert.Same(packed.Hi, shifted.Lo);
            Assert.Equal(0, Assert.IsType<ConstExpr>(shifted.Hi).Value);
            Assert.Same(packed.Hi, registers.Get(Register.EAX));
            shifted.Emit(context);
            Assert.Contains(context.IL, instruction => instruction.OpCode.Code == CilCode.Conv_U8);
        }
        finally
        {
            ArgumentLocations.Abi = previousAbi;
        }

        static Instruction Decode(string encoding) => Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(encoding))).Decode();
    }

    [Theory]
    [InlineData(0x08u, 0x10C01u, -1, false, "0F1001", true)]
    [InlineData(0x08u, 0x10C01u, 0x18, false, "660F6F01", true)]
    [InlineData(0x08u, 0x10C01u, 0x1C, false, "0F1001", false)]
    [InlineData(0x10u, 0x10C01u, -1, false, "0F1001", false)]
    [InlineData(0x08u, 0x10401u, -1, false, "0F1001", false)]
    [InlineData(0x08u, 0x0C01u, -1, false, "0F1001", false)]
    [InlineData(0x08u, 0x10C01u, -1, true, "0F1001", false)]
    [InlineData(0x08u, 0x10C01u, -1, false, "0F104108", false)]
    [InlineData(0x08u, 0x10C01u, -1, false, "640F1001", false)]
    public void PackedArgumentMoveSnapshotsOnlyProvenLanes(uint flags, uint bitfield, int secondOffset, bool byRef,
        string encoding, bool expectProjection)
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _, secondField: true);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        md.TypeDefinitions[0] = md.TypeDefinitions[0] with { Flags = flags, Bitfield = bitfield };
        var model = MetadataModel.Build(md, sink);
        using var image = BuildSyntheticBinary(md, true, true, out _, out _, out _, 0x10, Il2CppTypeEnum.I,
            secondFieldOffset: secondOffset);
        var registration = Il2CppRegistration.Load(image, md, sink);
        Assert.True(registration.IsComplete);
        var names = new TypeNameService(md, model, registration);
        var stubs = new StubAssemblyBuilder(md, model, registration, names, sink);
        var module = stubs.GetModule(0).Module;
        var owner = stubs.GetTypeDef(0)!.ToTypeSignature(true);
        var method = new MethodDefinition("Forward", MethodAttributes.Static,
            MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [byRef ? new ByReferenceTypeSignature(owner) : owner]));
        var argument = new ArgExpr(method.Parameters[0], owner);
        var memory = new MemoryResolver(md, model, registration, names, stubs, module, MemoryResolver.BuildTypeIndex(model));
        var body = new CilMethodBody();
        var registers = new RegisterTracker(body, module.CorLibTypeFactory);
        registers.Set(Register.RCX, new AddressExpr(argument));
        var reader = new OperandReader(registers, new StructSlotTable(registers), memory, null!, module.CorLibTypeFactory);
        var instruction = Decoder.Create(64, new ByteArrayCodeReader(Convert.FromHexString(encoding))).Decode();
        var previousAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var value = reader.ReadMoveSource(new EmitContext(body.Instructions, module, null!), instruction);
            if (!expectProjection)
            {
                Assert.IsNotType<PackedLanesExpr>(value);
                Assert.Empty(body.Instructions);
                return;
            }

            var lanes = Assert.IsType<PackedLanesExpr>(value);
            Assert.False(lanes.CoversWholeValue());
            Assert.Null(lanes.ShiftRight(12));
            Assert.Collection(lanes.Parts,
                first => Assert.Equal((0, 8, ValueKind.I8), (first.Offset, first.Width, Assert.IsType<LocalExpr>(first.Value).Kind)),
                second => Assert.Equal((8, 4, ValueKind.I4), (second.Offset, second.Width, Assert.IsType<LocalExpr>(second.Value).Kind)));
            Assert.Equal(new[] { stubs.GetFieldDef(0), stubs.GetFieldDef(1) },
                body.Instructions.Where(ins => ins.OpCode == CilOpCodes.Ldfld).Select(ins => Assert.IsType<FieldDefinition>(ins.Operand)));
        }
        finally { ArgumentLocations.Abi = previousAbi; }
    }

    [Fact]
    public void StaticFieldsMarkerRetainsConcreteOwnerAndOrigin()
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        var model = MetadataModel.Build(md, sink);
        using var image = BuildSyntheticBinary(md, true, true, out _, out _, out _);
        var registration = Il2CppRegistration.Load(image, md, sink);
        var names = new TypeNameService(md, model, registration);
        var stubs = new StubAssemblyBuilder(md, model, registration, names, sink);
        var module = stubs.GetModule(0).Module;
        var memory = new MemoryResolver(md, model, registration, names, stubs, module, MemoryResolver.BuildTypeIndex(model));
        var concreteOwner = new GenericInstanceTypeSignature(stubs.GetTypeDef(0)!, false, [module.CorLibTypeFactory.Int32]);
        var usage = new MetadataUsage(0, MetadataUsageKind.TypeInfo, md.TypeDefinitions[0].ByvalTypeIndex);
        var origin = new MarkerExpr(MarkerKind.MethodInfo, 0, "owner context");
        var typeInfo = new MarkerExpr(MarkerKind.TypeInfo, 0, "owner", usage: usage) { ResolvedType = concreteOwner, Origin = origin };

        var staticFields = Assert.IsType<MarkerExpr>(memory.Load(typeInfo, null, 1, memory.StaticFieldsOffset, 8));

        Assert.Equal(MarkerKind.StaticFields, staticFields.Marker);
        Assert.Equal(usage, staticFields.Usage);
        Assert.Same(concreteOwner, staticFields.ResolvedType);
        Assert.Same(origin, staticFields.Origin);
    }

    [Fact]
    public void StubReferencesDistinguishSameNamedTypesWithImageLocalTokens()
    {
        var metadata = BuildSyntheticMetadata(new MetadataVersion(23), out _);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", metadata), sink);
        var first = md.TypeDefinitions[0];
        md.TypeDefinitions[1] = md.TypeDefinitions[1] with
        {
            NameIndex = first.NameIndex, NamespaceIndex = first.NamespaceIndex, Token = first.Token,
        };
        var model = MetadataModel.Build(md, sink);
        var names = new TypeNameService(md, model, null);
        var stubs = new StubAssemblyBuilder(md, model, null, names, sink);
        var module = stubs.GetModule(0).Module;
        var local = Assert.IsType<TypeDefinition>(stubs.TypeRefFor(module, 0));
        var external = Assert.IsType<TypeReference>(stubs.TypeRefFor(module, 1));

        Assert.Equal(local.FullName, external.FullName);
        Assert.Equal(0, stubs.IndexOfTypeReference(local));
        Assert.Equal(1, stubs.IndexOfTypeReference(external));
        Assert.Equal(-1, stubs.IndexOfTypeReference(new TypeReference(module, external.Scope, external.Namespace, external.Name)));
    }

    [Theory]
    [InlineData(16, true, false)]
    [InlineData(20, true, false)]
    [InlineData(21, true, false)]
    [InlineData(21, true, true)]
    [InlineData(22, true, true)]
    [InlineData(23, true, true)]
    [InlineData(23, false, true)]
    public void PreV24_RegistrationDiscoveryAndCacheRoundTrip_WorkAcrossAllStructVariants(
        int major, bool is64Bit, bool v21PointerFieldOffsets)
    {
        var tmpDir = Path.Combine(Path.GetTempPath(), $"il2cppstudio-prev24-reg-{major}-{Guid.NewGuid():N}");
        var prevCacheDir = Environment.GetEnvironmentVariable("IL2CPPSTUDIO_REG_CACHE_DIR");
        Directory.CreateDirectory(tmpDir);
        try
        {
            Environment.SetEnvironmentVariable("IL2CPPSTUDIO_REG_CACHE_DIR", Path.Combine(tmpDir, "cache"));
            var version = new MetadataVersion(major);
            var metaPath = Path.Combine(tmpDir, "global-metadata.dat");
            File.WriteAllBytes(metaPath, BuildSyntheticMetadata(version, out _));

            var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using var md = GlobalMetadata.Load(metaPath, sink);
            var model = MetadataModel.Build(md, sink);

            using var image = BuildSyntheticBinary(md, is64Bit, v21PointerFieldOffsets,
                out var expectedMethodVa, out var expectedFieldOffset, out var expectedUsageGlobalVa);

            var reg = Il2CppRegistration.Load(image, md, sink);
            Assert.True(reg.IsComplete);
            var expectFlat = (major <= 20) || (major == 21 && !v21PointerFieldOffsets);
            Assert.Equal(!expectFlat, reg.FieldOffsetsArePointers);
            Assert.Equal(!expectFlat, reg.TypeSizesArePointers);
            Assert.Equal(expectedFieldOffset, reg.GetFieldOffset(0, 0));
            Assert.Equal(24, reg.GetInstanceSize(0));

            var names = new TypeNameService(md, model, reg);
            var map = new MethodAddressMap(md, model, reg, names, [], null, sink);
            Assert.Equal(expectedMethodVa, image.ImageBase + map.GetMethodRva(0));

            if (major >= 19)
            {
                Assert.True(reg.MetadataUsages.TryGetValue(expectedUsageGlobalVa, out var usage));
                Assert.Equal(MetadataUsageKind.StringLiteral, usage.Kind);
                Assert.Equal(0, usage.Index);
            }
            else
            {
                Assert.Empty(reg.MetadataUsages);
            }

            // Second load hits RegistrationCache and reconstructs identical state cleanly.
            var regCached = Il2CppRegistration.Load(image, md, sink);
            Assert.True(regCached.IsComplete);
            Assert.Equal(reg.MetadataRegistrationVa, regCached.MetadataRegistrationVa);
            Assert.Equal(reg.CodeRegistrationVa, regCached.CodeRegistrationVa);
            Assert.Equal(expectedFieldOffset, regCached.GetFieldOffset(0, 0));
            Assert.Equal(24, regCached.GetInstanceSize(0));
            Assert.Empty(sink.Query(DiagnosticSeverity.Error));
        }
        finally
        {
            Environment.SetEnvironmentVariable("IL2CPPSTUDIO_REG_CACHE_DIR", prevCacheDir);
            if (Directory.Exists(tmpDir)) Directory.Delete(tmpDir, recursive: true);
        }
    }

    [Fact]
    public void WebDataExtractor_UnpacksDatagzEmscriptenManifestAndDetectsAsmJs()
    {
        var root = Path.Combine(Path.GetTempPath(), $"il2cppstudio-datagz-manifest-{Guid.NewGuid():N}");
        var release = Path.Combine(root, "Release");
        Directory.CreateDirectory(release);
        try
        {
            var dataUnity3d = BuildUnityFsBundle("5.3.0f1");
            var metaBytes = BuildSyntheticMetadata(new MetadataVersion(16), out _, rawMethodToken: 1u);

            var dataEnd = dataUnity3d.Length;
            var metaStart = dataEnd;
            var metaEnd = metaStart + metaBytes.Length;
            var rawBlob = new byte[metaEnd];
            Buffer.BlockCopy(dataUnity3d, 0, rawBlob, 0, dataUnity3d.Length);
            Buffer.BlockCopy(metaBytes, 0, rawBlob, metaStart, metaBytes.Length);

            var dataGzPath = Path.Combine(release, "game.datagz");
            File.WriteAllBytes(dataGzPath, CompressGzip(rawBlob));
            File.WriteAllBytes(Path.Combine(release, "game.jsgz"), CompressGzip("// asm.js\n"u8.ToArray()));
            File.WriteAllBytes(Path.Combine(release, "game.js.memgz"), CompressGzip([1, 2, 3, 4]));
            File.WriteAllText(Path.Combine(release, "UnityLoader.js"),
                $"new t(0,{dataEnd},0,0).open(\"GET\",\"/data.unity3d\"),new t({metaStart},{metaEnd},0,0).open(\"GET\",\"/Il2CppData/Metadata/global-metadata.dat\")");

            foreach (var target in new[] { root, release, dataGzPath })
            {
                var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
                using var ws = Il2CppWorkspace.Load(target, sink);
                Assert.Empty(sink.Query(DiagnosticSeverity.Error));
                Assert.Empty(sink.Query(DiagnosticSeverity.Warning));
                Assert.Equal(16, ws.Metadata.Version.Major);
                Assert.Equal("5.3.0f1", ws.Environment.UnityVersion);
                Assert.Equal("IL2CPP", ws.Environment.ScriptingBackend);
                Assert.NotNull(ws.Files.LegacyAsmJsPath);
                Assert.Contains("asm.js", ws.LiftingUnavailableReason ?? "", StringComparison.OrdinalIgnoreCase);
                Assert.Contains(sink.Query(DiagnosticSeverity.Information), d =>
                    d.Severity == DiagnosticSeverity.Information && d.Code == DiagnosticCodes.BinaryFormatUnsupported && d.Message.Contains("asm.js", StringComparison.OrdinalIgnoreCase));

                var player = Assert.Single(ws.Model.Types, t => t.Name == "Player" && t.Namespace == "Game");
                var run = Assert.Single(player.Methods);
                Assert.Equal("Run", run.Name);
                Assert.Equal(0x06000001u, run.Token);
                Assert.Equal("hp", Assert.Single(player.Fields).Name);
                Assert.Equal("Score", Assert.Single(player.Properties).Name);
                Assert.Equal("OnHit", Assert.Single(player.Events).Name);
            }
        }
        finally
        {
            if (Directory.Exists(root)) Directory.Delete(root, recursive: true);
        }
    }

    [Fact]
    public void WebDataExtractor_UnpacksDatagzRawFallbackAndUnityWebDataGzip()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-datagz-fallback-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            // (a) Compressed/game.datagz raw concatenated blob with NO UnityLoader.js
            var rootRaw = Path.Combine(tmp, "raw");
            var compressedDir = Path.Combine(rootRaw, "Compressed");
            Directory.CreateDirectory(compressedDir);

            var dataUnity3d = BuildUnityFsBundle("5.4.1f1");
            var metaBytes = BuildSyntheticMetadata(new MetadataVersion(20), out _);
            var rawConcat = new byte[dataUnity3d.Length + metaBytes.Length];
            Buffer.BlockCopy(dataUnity3d, 0, rawConcat, 0, dataUnity3d.Length);
            Buffer.BlockCopy(metaBytes, 0, rawConcat, dataUnity3d.Length, metaBytes.Length);
            File.WriteAllBytes(Path.Combine(compressedDir, "game.datagz"), CompressGzip(rawConcat));
            File.WriteAllText(Path.Combine(compressedDir, "game.asm.js"), "// asm.js");

            var sinkRaw = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using (var wsRaw = Il2CppWorkspace.Load(rootRaw, sinkRaw))
            {
                Assert.Empty(sinkRaw.Query(DiagnosticSeverity.Error));
                Assert.Empty(sinkRaw.Query(DiagnosticSeverity.Warning));
                Assert.Equal(20, wsRaw.Metadata.Version.Major);
                Assert.Equal("5.4.1f1", wsRaw.Environment.UnityVersion);
                Assert.NotNull(wsRaw.Files.LegacyAsmJsPath);
            }

            // (b) Release/game.datagz wrapping gzip-compressed UnityWebData1.0\0
            var rootUwd = Path.Combine(tmp, "uwd");
            var releaseUwd = Path.Combine(rootUwd, "Release");
            Directory.CreateDirectory(releaseUwd);
            var uwdBytes = BuildUnityWebData([
                ("Il2CppData/Metadata/global-metadata.dat", metaBytes),
                ("data.unity3d", dataUnity3d),
            ]);
            File.WriteAllBytes(Path.Combine(releaseUwd, "game.datagz"), CompressGzip(uwdBytes));

            var sinkUwd = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using (var wsUwd = Il2CppWorkspace.Load(rootUwd, sinkUwd))
            {
                Assert.Empty(sinkUwd.Query(DiagnosticSeverity.Error));
                Assert.Equal(20, wsUwd.Metadata.Version.Major);
                Assert.Equal("5.4.1f1", wsUwd.Environment.UnityVersion);
            }
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    [Fact]
    public void RealUnity53WebGlBuild_DatagzAndV16Metadata_ReconstructsCSharpAndUnityScript()
    {
        var repoRoot = TemplateBuildFixture.RepositoryRoot;
        var webGlRoot = repoRoot is null ? null : Path.Combine(repoRoot, "testdata", "unity 5.3 webgl");
        if (webGlRoot is null || !Directory.Exists(webGlRoot))
            Assert.Skip($"Local Unity 5.3 WebGL test fixture not found at '{webGlRoot}'.");

        var releaseDir = Path.Combine(webGlRoot, "Release");
        var targets = Directory.Exists(releaseDir) ? new[] { webGlRoot, releaseDir } : [webGlRoot];

        foreach (var target in targets)
        {
            var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using var ws = Il2CppWorkspace.Load(target, sink);
            WorkspaceSetup.Attach(ws);

            Assert.Empty(sink.Query(DiagnosticSeverity.Error));
            Assert.Equal(16, ws.Metadata.Version.Major);
            Assert.Equal("5.3.0f1", ws.Environment.UnityVersion);
            Assert.Equal("IL2CPP", ws.Environment.ScriptingBackend);
            Assert.IsType<AsmJsBinaryImage>(ws.Binary);
            Assert.NotNull(ws.Registration);
            Assert.True(ws.Registration!.IsComplete);
            Assert.True(ws.HasNativeCode);
            Assert.Null(ws.LiftingUnavailableReason);

            Assert.All(ws.Metadata.SectionReports, r =>
            {
                Assert.True(r.InBounds, $"Section {r.Name} out of bounds");
                Assert.True(r.Aligned, $"Section {r.Name} misaligned");
            });

            Assert.Equal(7, ws.Model.Assemblies.Count);
            Assert.Contains(ws.Model.Assemblies, a => a.Name == "Assembly-CSharp");
            Assert.Contains(ws.Model.Assemblies, a => a.Name == "Assembly-UnityScript");

            var pc = Assert.Single(ws.FindTypes("PlayerController"));
            Assert.Equal(["moveSpeed", "turnSpeed", "startColor", "objRenderer"], pc.Fields.Select(f => f.Name));
            Assert.Equal([".ctor", "Start", "Update"], pc.Methods.Select(m => m.Name));
            Assert.Equal([0x06000001u, 0x06000002u, 0x06000003u], pc.Methods.Select(m => m.Token));

            var ur = Assert.Single(ws.FindTypes("objRenderer"));
            Assert.Equal(["moveSpeed", "turnSpeed", "startColor", "objRenderer"], ur.Fields.Select(f => f.Name));
            Assert.Equal([".ctor", "Start", "Update", "Main"], ur.Methods.Select(m => m.Name));

            var literals = Enumerable.Range(0, ws.Metadata.StringLiterals.Length)
                .Select(ws.Metadata.GetStringLiteral)
                .ToHashSet(StringComparer.Ordinal);
            Assert.Contains("Vertical", literals);
            Assert.Contains("Horizontal", literals);
            Assert.Contains("Jump pressed in C#!", literals);
            Assert.Contains("Jump pressed in UnityScript!", literals);

            var csPc = ws.Render(pc, method: null, CodeView.CSharp);
            Assert.Contains("class PlayerController : MonoBehaviour", csPc);
            Assert.Contains("float moveSpeed", csPc);
            Assert.Contains("Color startColor", csPc);
            Assert.Contains("Renderer objRenderer", csPc);
            Assert.Contains("GetComponent<Renderer>()", csPc);
            Assert.Contains("Input.GetAxis", csPc);
            Assert.Contains("Translate", csPc);
            Assert.Contains("Rotate", csPc);
            Assert.Contains("Input.GetKeyDown", csPc);
            Assert.Contains("Debug.Log", csPc);
            Assert.DoesNotContain("throw null", csPc);
            Assert.DoesNotContain("NativeIntrinsics.CallNative", csPc);
            Assert.DoesNotContain("NativeIntrinsics.Asm", csPc);
            Assert.DoesNotContain("NativeIntrinsics.Stmt", csPc);

            var csUr = ws.Render(ur, method: null, CodeView.CSharp);
            Assert.Contains("class objRenderer : MonoBehaviour", csUr);
            Assert.Contains("Main()", csUr);
            Assert.DoesNotContain("throw null", csUr);
            Assert.DoesNotContain("NativeIntrinsics.CallNative", csUr);
            Assert.DoesNotContain("NativeIntrinsics.Asm", csUr);
            Assert.DoesNotContain("NativeIntrinsics.Stmt", csUr);
        }
    }

    [Fact]
    public void RealUnity53AndroidApk_Armv7V16_LiftsPlayerControllerAndUnityScriptCleanly()
    {
        var repoRoot = TemplateBuildFixture.RepositoryRoot;
        var apkPath = repoRoot is null ? null : Path.Combine(repoRoot, "testdata", "unity 5.3 android", "sum.apk");
        if (apkPath is null || !File.Exists(apkPath))
            Assert.Skip($"Local Unity 5.3 ARMv7 APK fixture not found at '{apkPath}'.");

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(apkPath, sink);
        WorkspaceSetup.Attach(ws);

        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
        Assert.Equal(16, ws.Metadata.Version.Major);
        Assert.Equal("5.3.0f1", ws.Environment.UnityVersion);
        Assert.Equal("IL2CPP", ws.Environment.ScriptingBackend);
        var elf = Assert.IsType<ElfBinaryImage>(ws.Binary);
        Assert.Equal(CpuArchitecture.Arm, elf.Architecture);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.True(ws.HasNativeCode);

        var pc = Assert.Single(ws.FindTypes("PlayerController"));
        Assert.Equal(["moveSpeed", "turnSpeed", "startColor", "objRenderer"], pc.Fields.Select(f => f.Name));
        Assert.Equal([".ctor", "Start", "Update"], pc.Methods.Select(m => m.Name));

        var csPc = ws.Render(pc, method: null, CodeView.CSharp);
        Assert.Contains("class PlayerController : MonoBehaviour", csPc);
        Assert.Contains("GetComponent<Renderer>()", csPc);
        Assert.Contains("Input.GetAxis", csPc);
        Assert.Contains("Translate", csPc);
        Assert.Contains("Rotate", csPc);
        Assert.Contains("Input.GetKeyDown", csPc);
        Assert.Contains("Debug.Log", csPc);
        Assert.DoesNotContain("throw null", csPc);
        Assert.DoesNotContain("NativeIntrinsics.CallNative", csPc);
        Assert.DoesNotContain("NativeIntrinsics.Asm", csPc);
        Assert.DoesNotContain("NativeIntrinsics.Stmt", csPc);

        var ur = Assert.Single(ws.FindTypes("objRenderer"));
        Assert.Equal([".ctor", "Start", "Update", "Main"], ur.Methods.Select(m => m.Name));

        var csUr = ws.Render(ur, method: null, CodeView.CSharp);
        Assert.Contains("class objRenderer : MonoBehaviour", csUr);
        Assert.Contains("GetComponent<Renderer>()", csUr);
        Assert.DoesNotContain("throw null", csUr);
        Assert.DoesNotContain("NativeIntrinsics.CallNative", csUr);
        Assert.DoesNotContain("NativeIntrinsics.Asm", csUr);
        Assert.DoesNotContain("NativeIntrinsics.Stmt", csUr);
    }

    // ------------------------------------------------------------------ synthetic fixtures

    private static byte[] BuildSyntheticMetadata(MetadataVersion v, out string expectedLiteral,
        uint rawMethodToken = 0x06000001u, byte[]? publicKey = null, ulong publicKeyToken = 0, int methodRecords = 1,
        bool secondField = false)
    {
        expectedLiteral = "pre_v24_ok";

        // Build string table and track offsets.
        var strStream = new MemoryStream();
        int AddStr(string s)
        {
            var off = (int)strStream.Position;
            strStream.Write(Encoding.UTF8.GetBytes(s));
            strStream.WriteByte(0);
            return off;
        }
        var sEmpty = AddStr("");
        var sGameAsmImg = AddStr("Assembly-CSharp.dll");
        var sGameAsm = AddStr("Assembly-CSharp");
        var sMscorlibImg = AddStr("mscorlib.dll");
        var sMscorlib = AddStr("mscorlib");
        var sNs = AddStr("Game");
        var sPlayer = AddStr("Player");
        var sRun = AddStr("Run");
        var sParamX = AddStr("x");
        var sFieldHp = AddStr("hp");
        var sLane = secondField ? AddStr("lane") : 0;
        var sPropScore = AddStr("Score");
        var sEventHit = AddStr("OnHit");
        var sObj = AddStr("Dummy");
        var publicKeyIndex = 0;
        if (publicKey is not null)
        {
            publicKeyIndex = (int)strStream.Position;
            Assert.InRange(publicKey.Length, 0x80, 0x3FFF);
            strStream.WriteByte((byte)(0x80 | (publicKey.Length >> 8)));
            strStream.WriteByte((byte)publicKey.Length);
            strStream.Write(publicKey);
        }
        var stringTable = strStream.ToArray();

        var litData = Encoding.UTF8.GetBytes(expectedLiteral);

        var sections = new Dictionary<string, byte[]>(StringComparer.Ordinal);

        // stringLiteral: 1 entry (length, dataIndex)
        var stringLitTable = new byte[8];
        BinaryPrimitives.WriteUInt32LittleEndian(stringLitTable.AsSpan(0, 4), (uint)litData.Length);
        BinaryPrimitives.WriteInt32LittleEndian(stringLitTable.AsSpan(4, 4), 0);
        sections["stringLiteral"] = stringLitTable;
        sections["stringLiteralData"] = litData;
        sections["string"] = stringTable;

        // events (1), properties (1), methods (1), parameters (1), fields (1)
        sections["events"] = WriteRecord(Il2CppEventDefinition.SizeOf(v), w =>
        {
            w.Write(sEventHit); w.Write(0); w.Write(-1); w.Write(-1); w.Write(-1);
            if (v.HasCustomAttributeIndex) w.Write(0);
            if (v.HasTokens) w.Write(0x14000001u);
        });
        sections["properties"] = WriteRecord(Il2CppPropertyDefinition.SizeOf(v), w =>
        {
            w.Write(sPropScore); w.Write(0); w.Write(-1); w.Write(0u);
            if (v.HasCustomAttributeIndex) w.Write(0);
            if (v.HasTokens) w.Write(0x17000001u);
        });
        byte[] MethodRecord(int ordinal) => WriteRecord(Il2CppMethodDefinition.SizeOf(v), w =>
        {
            w.Write(sRun); w.Write(0); w.Write(0);
            if (v.HasReturnParameterToken) w.Write(0u);
            w.Write(0); // paramStart
            if (v.HasCustomAttributeIndex) w.Write(0);
            w.Write(-1); // genericContainerIndex
            if (v.HasCodegenIndices)
            {
                w.Write(0);  // methodIndex
                w.Write(0);  // invokerIndex
                w.Write(-1); // delegateWrapperIndex
                w.Write(-1); // rgctxStartIndex
                w.Write(0);  // rgctxCount
            }
            w.Write(rawMethodToken + (uint)ordinal); // token
            w.Write((ushort)0x0086); // Public
            w.Write((ushort)0);
            w.Write(ushort.MaxValue);
            w.Write((ushort)1);
        });
        sections["methods"] = Enumerable.Range(0, methodRecords).SelectMany(MethodRecord).ToArray();
        sections["parameters"] = WriteRecord(Il2CppParameterDefinition.SizeOf(v), w =>
        {
            w.Write(sParamX);
            w.Write(0x08000001u);
            if (v.HasCustomAttributeIndex) w.Write(0);
            w.Write(0);
        });
        byte[] FieldRecord(int name, int typeIndex) => WriteRecord(Il2CppFieldDefinition.SizeOf(v), w =>
        {
            w.Write(name);
            w.Write(typeIndex);
            if (v.HasCustomAttributeIndex) w.Write(0);
            if (v.HasTokens) w.Write(0x04000001u + (uint)typeIndex);
        });
        sections["fields"] = secondField ? [.. FieldRecord(sFieldHp, 0), .. FieldRecord(sLane, 1)] : FieldRecord(sFieldHp, 0);

        // TypeDefinitions: 2 types (Player with 1 field, Dummy in mscorlib with 0 fields) so Fields.Length (1) != TypeDefinitions.Length (2)
        var tdSize = Il2CppTypeDefinition.SizeOf(v);
        var tdBytes = new byte[tdSize * 2];
        WriteTypeDef(tdBytes.AsSpan(0, tdSize), v, sPlayer, sNs, methodStart: 0, methodCount: 1, fieldStart: 0, fieldCount: (ushort)(secondField ? 2 : 1), propCount: 1, eventCount: 1, token: 0x02000001u);
        WriteTypeDef(tdBytes.AsSpan(tdSize, tdSize), v, sObj, sNs, methodStart: 0, methodCount: 0, fieldStart: 0, fieldCount: 0, propCount: 0, eventCount: 0, token: 0x02000002u);
        sections["typeDefinitions"] = tdBytes;

        // Images (2) & Assemblies (2)
        var imgSize = Il2CppImageDefinition.SizeOf(v);
        var imgBytes = new byte[imgSize * 2];
        WriteImage(imgBytes.AsSpan(0, imgSize), v, sGameAsmImg, asmIdx: 0, typeStart: 0, typeCount: 1);
        WriteImage(imgBytes.AsSpan(imgSize, imgSize), v, sMscorlibImg, asmIdx: 1, typeStart: 1, typeCount: 1);
        sections["images"] = imgBytes;

        var asmSize = Il2CppAssemblyDefinition.SizeOf(v);
        var asmBytes = new byte[asmSize * 2];
        WriteAssembly(asmBytes.AsSpan(0, asmSize), v, imageIdx: 0, refStart: 0, refCount: v.HasReferencedAssemblies ? 1 : 0, nameIdx: sGameAsm, cultureIdx: sEmpty);
        WriteAssembly(asmBytes.AsSpan(asmSize, asmSize), v, imageIdx: 1, refStart: 0, refCount: 0, nameIdx: sMscorlib,
            cultureIdx: sEmpty, publicKeyIndex, publicKeyToken);
        sections["assemblies"] = asmBytes;

        if (v.HasReferencedAssemblies)
        {
            var refBytes = new byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(refBytes, 1); // mscorlib
            sections["referencedAssemblies"] = refBytes;
        }

        if (v.HasMetadataUsageTables)
        {
            var list = new byte[8];
            BinaryPrimitives.WriteUInt32LittleEndian(list.AsSpan(0, 4), 0u);
            BinaryPrimitives.WriteUInt32LittleEndian(list.AsSpan(4, 4), 1u);
            sections["metadataUsageLists"] = list;

            var pair = new byte[8];
            BinaryPrimitives.WriteUInt32LittleEndian(pair.AsSpan(0, 4), 0u);
            BinaryPrimitives.WriteUInt32LittleEndian(pair.AsSpan(4, 4), (5u << 29) | 0u); // StringLiteral #0
            sections["metadataUsagePairs"] = pair;
        }

        if (v.HasCustomAttributeTables)
        {
            var range = new byte[Il2CppCustomAttributeTypeRange.SizeOf(v)];
            // ImageAttributeRanges is false pre-24.1 -> 8 bytes: (start, count)
            BinaryPrimitives.WriteInt32LittleEndian(range.AsSpan(0, 4), 0);
            BinaryPrimitives.WriteInt32LittleEndian(range.AsSpan(4, 4), 1);
            sections["attributesInfo"] = range;

            var attrTypes = new byte[4];
            BinaryPrimitives.WriteInt32LittleEndian(attrTypes, 0);
            sections["attributeTypes"] = attrTypes;
        }

        // Lay out sections sequentially after the exact header size
        var sectionDefs = MetadataHeader.SectionNames(v);
        var headerSize = MetadataHeader.SizeFor(v);
        using var file = new MemoryStream();
        file.Write(new byte[headerSize]);

        Span<byte> hdr = new byte[headerSize];
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.Slice(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(hdr.Slice(4, 4), v.Major);

        for (var idx = 0; idx < sectionDefs.Count; idx++)
        {
            var name = sectionDefs[idx].Name;
            var payload = sections.GetValueOrDefault(name, []);
            var offset = (int)file.Position;
            if (payload.Length > 0) file.Write(payload);
            BinaryPrimitives.WriteInt32LittleEndian(hdr.Slice(8 + idx * 8, 4), offset);
            BinaryPrimitives.WriteInt32LittleEndian(hdr.Slice(8 + idx * 8 + 4, 4), payload.Length);
        }

        var result = file.ToArray();
        hdr.CopyTo(result.AsSpan(0, headerSize));
        return result;
    }

    private static byte[] WriteRecord(int expectedSize, Action<BinaryWriter> write)
    {
        using var ms = new MemoryStream();
        using var bw = new BinaryWriter(ms, Encoding.UTF8, leaveOpen: true);
        write(bw);
        bw.Flush();
        var bytes = ms.ToArray();
        Assert.Equal(expectedSize, bytes.Length);
        return bytes;
    }

    private static void W32(Span<byte> d, ref int pos, int val) { BinaryPrimitives.WriteInt32LittleEndian(d.Slice(pos, 4), val); pos += 4; }
    private static void WU32(Span<byte> d, ref int pos, uint val) { BinaryPrimitives.WriteUInt32LittleEndian(d.Slice(pos, 4), val); pos += 4; }
    private static void WU16(Span<byte> d, ref int pos, ushort val) { BinaryPrimitives.WriteUInt16LittleEndian(d.Slice(pos, 2), val); pos += 2; }

    private static void WriteTypeDef(Span<byte> dst, MetadataVersion v, int nameIdx, int nsIdx,
        int methodStart, ushort methodCount, int fieldStart, ushort fieldCount, ushort propCount, ushort eventCount, uint token)
    {
        var pos = 0;
        W32(dst, ref pos, nameIdx);
        W32(dst, ref pos, nsIdx);
        if (v.HasCustomAttributeIndex) W32(dst, ref pos, 0);
        W32(dst, ref pos, 0); // byvalTypeIndex
        if (v.HasByrefTypeIndex) W32(dst, ref pos, -1);
        W32(dst, ref pos, -1); W32(dst, ref pos, -1); W32(dst, ref pos, -1); // declaring, parent, element
        if (v.HasCodegenIndices) { W32(dst, ref pos, -1); W32(dst, ref pos, 0); }
        W32(dst, ref pos, -1); // genericContainerIndex
        if (v.HasTypeDelegateAndMarshalingIndices) { W32(dst, ref pos, -1); W32(dst, ref pos, -1); }
        if (v.HasTypeCcwAndGuidIndices) { W32(dst, ref pos, -1); W32(dst, ref pos, -1); }
        WU32(dst, ref pos, 0x00100001u); // Public class
        W32(dst, ref pos, fieldStart);
        W32(dst, ref pos, methodStart);
        W32(dst, ref pos, 0); // eventStart
        W32(dst, ref pos, 0); // propertyStart
        W32(dst, ref pos, 0); // nestedTypesStart
        W32(dst, ref pos, 0); // interfacesStart
        W32(dst, ref pos, 0); // vtableStart
        W32(dst, ref pos, 0); // interfaceOffsetsStart
        WU16(dst, ref pos, methodCount);
        WU16(dst, ref pos, propCount);
        WU16(dst, ref pos, fieldCount);
        WU16(dst, ref pos, eventCount);
        WU16(dst, ref pos, 0); WU16(dst, ref pos, 0); WU16(dst, ref pos, 0); WU16(dst, ref pos, 0);
        WU32(dst, ref pos, 0); // bitfield
        if (v.HasTokens) WU32(dst, ref pos, token);
        Assert.Equal(dst.Length, pos);
    }

    private static void WriteImage(Span<byte> dst, MetadataVersion v, int nameIdx, int asmIdx, int typeStart, uint typeCount)
    {
        var pos = 0;
        W32(dst, ref pos, nameIdx); W32(dst, ref pos, asmIdx); W32(dst, ref pos, typeStart); WU32(dst, ref pos, typeCount);
        if (v.HasExportedTypeDefinitions) { W32(dst, ref pos, 0); WU32(dst, ref pos, 0); }
        W32(dst, ref pos, -1);
        if (v.HasTokens) WU32(dst, ref pos, 1u);
        if (v.HasImageAttributeRanges) { W32(dst, ref pos, 0); WU32(dst, ref pos, 0); }
        Assert.Equal(dst.Length, pos);
    }

    private static void WriteAssembly(Span<byte> dst, MetadataVersion v, int imageIdx, int refStart, int refCount,
        int nameIdx, int cultureIdx, int publicKeyIndex = 0, ulong publicKeyToken = 0)
    {
        var pos = 0;
        W32(dst, ref pos, imageIdx);
        W32(dst, ref pos, 0); // customAttributeIndex / token
        if (v.HasReferencedAssemblies) { W32(dst, ref pos, refStart); W32(dst, ref pos, refCount); }
        W32(dst, ref pos, nameIdx); W32(dst, ref pos, cultureIdx);
        if (v.HasHashValueIndex) W32(dst, ref pos, 0);
        W32(dst, ref pos, publicKeyIndex);
        for (var i = 0; i < 7; i++) W32(dst, ref pos, 0);
        BinaryPrimitives.WriteUInt64LittleEndian(dst[pos..], publicKeyToken);
        pos += 8;
        Assert.Equal(dst.Length, pos);
    }

    private static SyntheticBinaryImage BuildSyntheticBinary(
        GlobalMetadata md,
        bool is64Bit,
        bool v21PointerFieldOffsets,
        out ulong expectedMethodVa,
        out int expectedFieldOffset,
        out ulong expectedUsageGlobalVa,
        int fieldOffset = 0x18,
        Il2CppTypeEnum fieldType = Il2CppTypeEnum.Class,
        int? secondFieldOffset = null,
        Il2CppTypeEnum secondFieldType = Il2CppTypeEnum.I4)
    {
        var ptrSize = is64Bit ? 8 : 4;
        const ulong imageBase = 0x100000;
        const ulong textRva = 0x1000;
        const ulong dataRva = 0x2000;
        const int totalSize = 0x5000;
        var buf = new byte[totalSize];

        void WritePtr(int fileOff, ulong val)
        {
            if (is64Bit) BinaryPrimitives.WriteUInt64LittleEndian(buf.AsSpan(fileOff, 8), val);
            else BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(fileOff, 4), checked((uint)val));
        }

        // Code body at RVA 0x1100
        expectedMethodVa = imageBase + 0x1100;
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(0x1100, 4), 0xE12FFF1E); // bx lr
        expectedFieldOffset = fieldOffset;
        expectedUsageGlobalVa = imageBase + 0x3800;

        // Data structures placed inside [0x2000..0x4000)
        var cursor = 0x2000;
        int Alloc(int size)
        {
            var aligned = (cursor + 15) & ~15;
            cursor = aligned + size;
            return aligned;
        }

        // Il2CppType[1]
        var type0Off = Alloc(ptrSize + 8);
        WritePtr(type0Off, 0); // klassIndex = 0
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(type0Off + ptrSize, 4), (uint)fieldType << 16);

        var typeCount = secondFieldOffset.HasValue ? 2 : 1;
        var typesArrOff = Alloc(ptrSize * typeCount);
        WritePtr(typesArrOff, imageBase + (ulong)type0Off);
        if (secondFieldOffset.HasValue)
        {
            var typeOffset = Alloc(ptrSize + 8);
            BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(typeOffset + ptrSize, 4), (uint)secondFieldType << 16);
            WritePtr(typesArrOff + ptrSize, imageBase + (ulong)typeOffset);
        }

        // typeDefinitionsSizes[2]: flat 16-byte structs for v16-v20 (and early v21), pointer table otherwise
        var flatTypeSizes = (md.Version.Major <= 20) || (md.Version.Major == 21 && !v21PointerFieldOffsets);
        int tdSizesArrOff;
        if (flatTypeSizes)
        {
            tdSizesArrOff = Alloc(16 * 2);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(tdSizesArrOff, 4), 24);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(tdSizesArrOff + 16, 4), 24);
        }
        else
        {
            var tdSize0Off = Alloc(16);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(tdSize0Off, 4), secondFieldOffset.HasValue ? 32 : 24);
            tdSizesArrOff = Alloc(ptrSize * 2);
            WritePtr(tdSizesArrOff, imageBase + (ulong)tdSize0Off);
            WritePtr(tdSizesArrOff + ptrSize, imageBase + (ulong)tdSize0Off);
        }

        // fieldOffsets (either flat int32[1] or pointer table[2])
        int fieldOffsetsOff;
        ulong fieldOffsetsCount;
        if ((md.Version.Major <= 20) || (md.Version.Major == 21 && !v21PointerFieldOffsets))
        {
            fieldOffsetsCount = (ulong)md.Fields.Length;
            fieldOffsetsOff = Alloc(4);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(fieldOffsetsOff, 4), expectedFieldOffset);
        }
        else
        {
            fieldOffsetsCount = (ulong)md.TypeDefinitions.Length;
            var fo0Off = Alloc(4 * typeCount);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(fo0Off, 4), expectedFieldOffset);
            if (secondFieldOffset is { } secondOffset)
                BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(fo0Off + 4, 4), secondOffset);
            fieldOffsetsOff = Alloc(ptrSize * 2);
            WritePtr(fieldOffsetsOff, imageBase + (ulong)fo0Off);
            WritePtr(fieldOffsetsOff + ptrSize, 0);
        }

        // metadataUsages[1] for v19+
        var metaUsagesOff = Alloc(ptrSize);
        WritePtr(metaUsagesOff, expectedUsageGlobalVa);

        // methodPointers[1], invokerPointers[1], customAttributeGenerators[1]
        var methodPtrsOff = Alloc(ptrSize);
        WritePtr(methodPtrsOff, expectedMethodVa);
        var invokerPtrsOff = Alloc(ptrSize);
        WritePtr(invokerPtrsOff, imageBase + 0x1100);
        var attrGenOff = Alloc(ptrSize);
        WritePtr(attrGenOff, imageBase + 0x1100);

        // Il2CppMetadataRegistration struct
        var metaRegWords = md.Version.HasMethodReferencesInMetadataReg ? 16 : 16;
        var metaRegOff = Alloc(metaRegWords * ptrSize);
        var fieldOffIdx = md.Version.HasMethodReferencesInMetadataReg ? 12 : 10;
        var typeSizeIdx = fieldOffIdx + 2;
        WritePtr(metaRegOff + 6 * ptrSize, (ulong)typeCount); // typesCount
        WritePtr(metaRegOff + 7 * ptrSize, imageBase + (ulong)typesArrOff);
        WritePtr(metaRegOff + fieldOffIdx * ptrSize, fieldOffsetsCount);
        WritePtr(metaRegOff + (fieldOffIdx + 1) * ptrSize, imageBase + (ulong)fieldOffsetsOff);
        WritePtr(metaRegOff + typeSizeIdx * ptrSize, (ulong)md.TypeDefinitions.Length);
        WritePtr(metaRegOff + (typeSizeIdx + 1) * ptrSize, imageBase + (ulong)tdSizesArrOff);
        if (md.Version.HasMetadataUsageTables)
        {
            WritePtr(metaRegOff + 14 * ptrSize, 1);
            WritePtr(metaRegOff + 15 * ptrSize, imageBase + (ulong)metaUsagesOff);
        }

        // Il2CppCodeRegistration struct
        var (gmpIdx, invIdx, attrIdx, totalWords) = md.Version.Major switch
        {
            <= 20 => (8, 10, 12, 14),
            21 => (10, 12, 14, 18),
            22 => (10, 12, 14, 20),
            _ => (4, 6, 8, 14),
        };
        var codeRegOff = Alloc(totalWords * ptrSize);
        WritePtr(codeRegOff + 0 * ptrSize, 1); // methodPointersCount
        WritePtr(codeRegOff + 1 * ptrSize, imageBase + (ulong)methodPtrsOff);
        WritePtr(codeRegOff + gmpIdx * ptrSize, 0);
        WritePtr(codeRegOff + invIdx * ptrSize, 1);
        WritePtr(codeRegOff + (invIdx + 1) * ptrSize, imageBase + (ulong)invokerPtrsOff);
        WritePtr(codeRegOff + attrIdx * ptrSize, (ulong)md.AttributeTypeRanges.Length);
        WritePtr(codeRegOff + (attrIdx + 1) * ptrSize, imageBase + (ulong)attrGenOff);

        var sections = new BinarySection[]
        {
            new(".text", textRva, 0x1000, (long)textRva, 0x1000, IsExecutable: true, IsWritable: false, IsReadable: true),
            new(".data", dataRva, 0x2000, (long)dataRva, 0x2000, IsExecutable: false, IsWritable: true, IsReadable: true),
        };
        return new SyntheticBinaryImage(is64Bit, imageBase, buf, sections);
    }

    private static byte[] CompressGzip(ReadOnlySpan<byte> payload)
    {
        using var ms = new MemoryStream();
        using (var gz = new GZipStream(ms, CompressionLevel.Fastest, leaveOpen: true))
            gz.Write(payload);
        return ms.ToArray();
    }

    private static byte[] BuildUnityFsBundle(string unityRevision)
    {
        using var ms = new MemoryStream();
        ms.Write("UnityFS\0"u8);
        ms.Write([0, 0, 0, 6]); // format 6
        ms.Write("5.x.x\0"u8);
        ms.Write(Encoding.ASCII.GetBytes(unityRevision));
        ms.WriteByte(0);
        ms.Write(new byte[32]);
        return ms.ToArray();
    }

    private static byte[] BuildUnityWebData((string Name, byte[] Data)[] files)
    {
        const string magic = "UnityWebData1.0\0";
        var nameBytes = files.Select(f => Encoding.UTF8.GetBytes(f.Name)).ToArray();
        var headerSize = magic.Length + 4 + nameBytes.Sum(nb => 12 + nb.Length);
        var totalSize = headerSize + files.Sum(f => f.Data.Length);
        var buf = new byte[totalSize];
        Encoding.ASCII.GetBytes(magic, buf.AsSpan(0, magic.Length));
        BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(magic.Length, 4), headerSize);

        var hdrPos = magic.Length + 4;
        var dataPos = headerSize;
        for (var i = 0; i < files.Length; i++)
        {
            var nb = nameBytes[i];
            var payload = files[i].Data;
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(hdrPos, 4), dataPos);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(hdrPos + 4, 4), payload.Length);
            BinaryPrimitives.WriteInt32LittleEndian(buf.AsSpan(hdrPos + 8, 4), nb.Length);
            nb.CopyTo(buf.AsSpan(hdrPos + 12));
            hdrPos += 12 + nb.Length;

            payload.CopyTo(buf.AsSpan(dataPos));
            dataPos += payload.Length;
        }
        return buf;
    }

    private sealed class SyntheticBinaryImage(bool is64Bit, ulong imageBase, byte[] data, IReadOnlyList<BinarySection> sections) : IBinaryImage
    {
        public string Path => is64Bit ? "synthetic64.so" : "synthetic32.so";
        public BinaryFormat Format => BinaryFormat.Elf;
        public CpuArchitecture Architecture => is64Bit ? CpuArchitecture.Arm64 : CpuArchitecture.Arm;
        public bool Is64Bit => is64Bit;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections => sections;
        public ReadOnlyMemory<byte> Data => data;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) => SectionMath.TryRvaToOffset(sections, rva, out fileOffset);
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) => SectionMath.TryOffsetToRva(sections, fileOffset, out rva);
        public void Dispose() { }
    }
}
