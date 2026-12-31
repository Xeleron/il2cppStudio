using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

[CollectionDefinition(Name, DisableParallelization = true)]
public sealed class Win32Wave5TestsCollection
{
    public const string Name = nameof(Win32Wave5Tests);
}

// These tests pin the process-global ABI; parallel tests mutating it
// would flip the proofs under test.
[Collection(Win32Wave5TestsCollection.Name)]
public sealed class Win32Wave5Tests
{
    private const ulong BaseVa = 0x10001000;
    private const ulong DestroyVa = 0x10200000;

    public struct ImplicitMaskSample
    {
        public int m_Mask;
        public static implicit operator int(ImplicitMaskSample m) => m.m_Mask;
        public static implicit operator ImplicitMaskSample(int v) => new() { m_Mask = v };
    }

    private static IReadOnlyList<Instruction> Assemble32(Action<Assembler> build)
    {
        var asm = new Assembler(32);
        build(asm);
        using var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var bytes = stream.ToArray();
        var decoder = Decoder.Create(32, bytes, BaseVa);
        var list = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)bytes.Length)
            list.Add(decoder.Decode());
        return list;
    }

    private static BlockGraph MakeWin32Graph(IReadOnlyList<Instruction> ins)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(ins, reg, returnReg: Register.RAX);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    private static string Render(SyntaxTree tree)
    {
        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        return sw.ToString();
    }

    [Fact]
    public void BlockGraph_IsLoopHeader_DistinguishesTrueLoopFromTailMergedBranch()
    {
        var tailMerged = Assemble32(a =>
        {
            var sharedCall = a.CreateLabel();
            var alt = a.CreateLabel();
            var done = a.CreateLabel();
            a.test(eax, eax);
            a.jne(alt);
            a.Label(ref sharedCall);
            a.call(DestroyVa);
            a.Label(ref done);
            a.ret();
            a.Label(ref alt);
            a.mov(eax, 1);
            a.jmp(sharedCall); // higher-address block jumping backward to a non-cyclic tail!
        });
        var tmGraph = MakeWin32Graph(tailMerged);
        var callVa = tailMerged.First(i => i.Mnemonic == Mnemonic.Call).IP;
        var callBlock = tmGraph.BlockAt(callVa);
        Assert.NotNull(callBlock);
        Assert.False(tmGraph.IsLoopHeader(callBlock!));

        var trueLoop = Assemble32(a =>
        {
            var header = a.CreateLabel();
            var exit = a.CreateLabel();
            a.Label(ref header);
            a.dec(ecx);
            a.je(exit);
            a.jmp(header);
            a.Label(ref exit);
            a.ret();
        });
        var loopGraph = MakeWin32Graph(trueLoop);
        var loopBlock = loopGraph.BlockAt(BaseVa);
        Assert.NotNull(loopBlock);
        Assert.True(loopGraph.IsLoopHeader(loopBlock!));
    }

    [Fact]
    public void OperandWriter_WholeStructSelfCopyIntoBoundSlot_PreservesStructSlotBinding()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5Slot", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes),
                new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger()));
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var writer = new OperandWriter(regs, slots, mem);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));

            var boundLocal = slots.GetOrCreate(16, corlib.Int32, 4, isMutableLvalue: false);
            var rectType = new TypeDefinition("UnityEngine", "Rect", TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.Sealed,
                new TypeReference(module, corlib.CorLibScope, "System", "ValueType"));
            var xField = new FieldDefinition("x", FieldAttributes.Public, corlib.Single);
            rectType.Fields.Add(xField);
            module.TopLevelTypes.Add(rectType);
            // Note: without metadata registration, ValueSize(struct) defaults to pointer size (4).
            var rectSig = rectType.ToTypeSignature(isValueType: true);
            var rectLocal = slots.GetOrCreate(32, rectSig, 4, isMutableLvalue: false);
            var ins = Assemble32(a =>
            {
                a.mov(__dword_ptr[ebp + 32], eax);
                a.ret();
            })[0];

            regs.RspDelta = 0;
            // Self-copy at offset 0 of size == ValueSize(rectSig) must keep `rectLocal` bound in StructSlotTable.
            writer.Write(ctx, ins, new LocalExpr(rectLocal));
            Assert.True(slots.TryFind(32, out var stillBound, out var off));
            Assert.Same(rectLocal, stillBound);
            Assert.Equal(0, off);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void CallEmitter_Win32ThisCandidate_DoesNotSkipStructThisWhenNextSlotIsZeroMethodInfo()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5This", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes),
                new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger()));
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(null!, reg, null!, module, mem, regs, slots, binder);

            // Case 1: Touch::get_phase(&touch, 0) -> s0 is bound &touch, s1 is 0 (MethodInfo*). Must keep s0!
            slots.GetOrCreate(64, corlib.Int32, 4, isMutableLvalue: true);
            var s0Touch = new StackAddrPlaceholder(64);
            regs.SetSlot(0, s0Touch, 4);
            regs.SetSlot(4, new ConstExpr(0, ValueKind.I4), 4);
            Assert.Same(s0Touch, emitter.Win32ThisCandidate());

            // Case 2: Vector3::get_normalized(&retBuf, &vec) -> s0 is unbound &retBuf, s1 is &vec. Must pick s1!
            var s0RetBuf = new StackAddrPlaceholder(128);
            var s1Vec = new StackAddrPlaceholder(160);
            regs.SetSlot(0, s0RetBuf, 4);
            regs.SetSlot(4, s1Vec, 4);
            Assert.Same(s1Vec, emitter.Win32ThisCandidate());
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ArrayCursorRecovery_MatchesPreheaderSpillWithLatchUpdateStore()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5Cursor", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var arrType = new SzArrayTypeSignature(module.CorLibTypeFactory.Object);
            var method = new MethodDefinition("Loop",
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [arrType]));
            regs.Set(Register.ECX, new ArgExpr(method.Parameters[0], arrType));

            // Mirrors HandObjectFalls: spill in preheader right after lea, reload + update-store in latch.
            var ins = Assemble32(a =>
            {
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.mov(__dword_ptr[ebp + 8], eax); // preheader spill
                a.Label(ref header);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(__dword_ptr[ebp + 8], eax); // latch update store
                a.mov(edx, esi);
                a.jmp(header);
                a.Label(ref exit);
                a.xor(eax, eax);
                a.ret();
            });

            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var graph = new BlockGraph(ins, reg, returnReg: Register.RAX);
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var recovery = new Win32ArrayCursorRecovery(graph, regs, mem);

            var leaIns = ins.First(i => i.Mnemonic == Mnemonic.Lea);
            Assert.True(recovery.TryIntercept(ctx, leaIns));
            var readIns = ins.First(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && i.MemoryBase == Register.EAX && i.MemoryDisplacement32 == 0);
            Assert.True(recovery.TryRead(readIns, out var elem));
            Assert.IsType<ArrayElementExpr>(elem);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void RetargetDisjointFieldReceivers_UsesCastInsteadOfReinterpretForImplicitConversion()
    {
        using var pe = new PEFile(typeof(Win32Wave5Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var intType = compilation.FindType(typeof(int));
        var maskType = compilation.FindType(typeof(ImplicitMaskSample));
        var maskField = maskType.GetFields(f => f.Name == "m_Mask").Single();

        var literal = new PrimitiveExpression(8192);
        literal.AddAnnotation(new ResolveResult(intType));
        var memberRef = new MemberReferenceExpression(literal, "m_Mask");
        memberRef.AddAnnotation(new MemberResolveResult(null, maskField));

        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), memberRef)),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.RetargetDisjointFieldReceivers(tree);
        var output = Render(tree);

        Assert.DoesNotContain("Reinterpret<", output);
        Assert.Contains("ImplicitMaskSample", output);
        Assert.Contains(".m_Mask", output);
    }

    [Fact]
    public void DropIdentityCastMemberReceivers_UnwrapsStructIdentityCastOnLhs()
    {
        using var pe = new PEFile(typeof(Win32Wave5Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var maskType = compilation.FindType(typeof(ImplicitMaskSample));
        var astType = new SimpleType("ImplicitMaskSample");
        astType.AddAnnotation(new TypeResolveResult(maskType));
        var localId = new IdentifierExpression("s");
        localId.AddAnnotation(new ResolveResult(maskType));
        var cast = new CastExpression(astType, localId);
        var member = new MemberReferenceExpression(new ParenthesizedExpression(cast), "m_Mask");
        var assign = new AssignmentExpression(member, new PrimitiveExpression(1));

        var varType = new SimpleType("ImplicitMaskSample");
        varType.AddAnnotation(new TypeResolveResult(maskType));
        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(varType, "s"),
                new ExpressionStatement(assign),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.Apply(tree);
        var output = Render(tree);
        Assert.Contains("s.m_Mask = 1;", output);
        Assert.DoesNotContain("(ImplicitMaskSample)s", output);
    }

    [Fact]
    public void MemoryResolver_RebasesAddMarkerConstLoadToVTableEntry()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5VtRebase", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            var sink = new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
            var model = Il2CppStudio.Core.Metadata.MetadataModel.Build(md, sink);
            var names = new Il2CppStudio.Core.Analysis.TypeNameService(md, model, null);
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, model, reg, names, null!, module, new(), pointerSize: 4);

            var klass = new MarkerExpr(MarkerKind.Klass, 1, "Foo->klass", new ConstExpr(0, ValueKind.Ref));
            var added = new BinaryExpr(CilOpCodes.Add, klass, new ConstExpr(mem.VTableOffset, ValueKind.I4), ValueKind.I4);
            var loaded = mem.Load(added, null, 1, 0, 4);
            var vt = Assert.IsType<MarkerExpr>(loaded);
            Assert.Equal(MarkerKind.VTableEntry, vt.Marker);
            Assert.Equal(0, vt.Index);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void InlinedTypeTestRecovery_MatchesWin32SevenInstructionKlassReloadCore()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var ins = Assemble32(a =>
            {
                var fail = a.CreateLabel();
                a.mov(eax, __dword_ptr[edx]);
                a.mov(ecx, __dword_ptr[0x112A0000]);
                a.mov(al, __byte_ptr[eax + 0xB8]); // clobbers eax!
                a.cmp(al, __byte_ptr[ecx + 0xB8]);
                a.jb(fail);
                a.mov(eax, __dword_ptr[edx]); // reload klass ptr!
                a.movzx(ebx, __byte_ptr[ecx + 0xB8]);
                a.mov(eax, __dword_ptr[eax + 0x64]);
                a.cmp(__dword_ptr[eax + ebx * 4 - 4], ecx);
                a.jne(fail);
                a.mov(eax, 1);
                a.ret();
                a.Label(ref fail);
                a.xor(eax, eax);
                a.ret();
            });
            var graph = MakeWin32Graph(ins);
            var usage = new MetadataUsage(0x112A0000, MetadataUsageKind.TypeInfo, 1);
            var count = InlinedTypeTestRecovery.Recover(graph,
                addr => addr == 0x112A0000 ? usage : null,
                typeHierarchyOffset: 0x64,
                typeHierarchyDepthOffset: 0xB8,
                isTrapVa: _ => false);
            Assert.Equal(1, count);
            Assert.Single(graph.TypeTestBranches);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Win32ArrayCursorRecovery_WalksBackAcrossTrapOnlyNullCheckForIndexZero()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave5CursorTrap", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var arrType = new SzArrayTypeSignature(module.CorLibTypeFactory.Object);
            var method = new MethodDefinition("Loop",
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [arrType]));
            regs.Set(Register.ECX, new ArgExpr(method.Parameters[0], arrType));

            var ins = Assemble32(a =>
            {
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                var trap = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.test(ecx, ecx);
                a.je(trap); // splits preheader away from xor!
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.Label(ref header);
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.mov(edx, esi);
                a.jmp(header);
                a.Label(ref exit);
                a.xor(eax, eax);
                a.ret();
                a.Label(ref trap);
                a.call(DestroyVa);
                a.int3();
            });

            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var graph = new BlockGraph(ins, reg, returnReg: Register.RAX);
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var recovery = new Win32ArrayCursorRecovery(graph, regs, mem);

            var leaIns = ins.First(i => i.Mnemonic == Mnemonic.Lea);
            Assert.True(recovery.TryIntercept(ctx, leaIns));
            var readIns = ins.First(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && i.MemoryBase == Register.EAX && i.MemoryDisplacement32 == 0);
            Assert.True(recovery.TryRead(readIns, out var elem));
            Assert.IsType<ArrayElementExpr>(elem);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void CastFixups_PreservesUserDefinedImplicitCastFromIntToStruct()
    {
        using var pe = new PEFile(typeof(Win32Wave5Tests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var intType = compilation.FindType(typeof(int));
        var maskType = compilation.FindType(typeof(ImplicitMaskSample));
        var astType = new SimpleType("ImplicitMaskSample");
        astType.AddAnnotation(new TypeResolveResult(maskType));
        var lit = new PrimitiveExpression(8192);
        lit.AddAnnotation(new ResolveResult(intType));
        var cast = new CastExpression(astType, lit);
        var member = new MemberReferenceExpression(new ParenthesizedExpression(cast), "m_Mask");

        var method = new MethodDeclaration
        {
            Name = "Test",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), member)),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Host", Members = { method } } } };

        CompileFixups.Apply(tree);
        var output = Render(tree);
        Assert.DoesNotContain("Reinterpret<", output);
        Assert.Contains("(ImplicitMaskSample)8192", output);
    }

    [Fact]
    public void Win32ArrayCursorRecovery_SkipsMultibyteNopUsingActiveCursorRegister()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave6CursorNop", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory);
            var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
            var arrType = new SzArrayTypeSignature(module.CorLibTypeFactory.Object);
            var method = new MethodDefinition("Loop",
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(module.CorLibTypeFactory.Void, [arrType]));
            regs.Set(Register.ECX, new ArgExpr(method.Parameters[0], arrType));

            var ins = Assemble32(a =>
            {
                var header = a.CreateLabel();
                var exit = a.CreateLabel();
                a.xor(esi, esi);
                a.xor(edx, edx);
                a.lea(eax, __dword_ptr[ecx + 0x10]);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.Label(ref header);
                a.nop(__dword_ptr[eax]); // MSVC 0F 1F 00 alignment nop!
                a.cmp(edx, __dword_ptr[ecx + 0x0C]);
                a.jge(exit);
                a.mov(eax, __dword_ptr[eax]);
                a.push(eax);
                a.call(DestroyVa);
                a.mov(eax, __dword_ptr[ebp + 8]);
                a.inc(esi);
                a.add(esp, 4);
                a.add(eax, 4);
                a.mov(__dword_ptr[ebp + 8], eax);
                a.mov(edx, esi);
                a.jmp(header);
                a.Label(ref exit);
                a.xor(eax, eax);
                a.ret();
            });

            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var graph = new BlockGraph(ins, reg, returnReg: Register.RAX);
            var mem = new MemoryResolver(null!, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var recovery = new Win32ArrayCursorRecovery(graph, regs, mem);

            var leaIns = ins.First(i => i.Mnemonic == Mnemonic.Lea);
            Assert.True(recovery.TryIntercept(ctx, leaIns));
            var readIns = ins.First(i => i.Mnemonic == Mnemonic.Mov && i.Op0Kind == OpKind.Register && i.Op1Kind == OpKind.Memory && i.MemoryBase == Register.EAX && i.MemoryDisplacement32 == 0);
            Assert.True(recovery.TryRead(readIns, out var elem));
            Assert.IsType<ArrayElementExpr>(elem);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void IcfResolver_TryImplicitlyConvertibleAlias_MatchesMaterialColorVectorPairs()
    {
        Assert.True(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "SetColor", "SetVector", out var setCanon));
        Assert.Equal("SetColor", setCanon);
        Assert.True(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "SetVector", "SetColor", out var setCanonRev));
        Assert.Equal("SetColor", setCanonRev);
        Assert.True(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "GetColor", "GetVector", out var getCanon));
        Assert.Equal("GetColor", getCanon);
        Assert.False(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Material", "SetFloat", "SetInt", out _));
        Assert.False(IcfResolver.TryImplicitlyConvertibleAlias("UnityEngine.Shader", "SetColor", "SetVector", out _));
    }

    [Fact]
    public void CallEmitter_ReceiverType_ResolvesStackAddrPlaceholderFromSlotExpr()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32Wave6RecvType", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var corlib = module.CorLibTypeFactory;
            var regs = new RegisterTracker(body, corlib);
            var slots = new StructSlotTable(regs);
            var mdBytes = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(mdBytes.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(mdBytes.AsSpan(4, 4), 31);
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes),
                new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger()));
            using var image = new TestImage32();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var mem = new MemoryResolver(md, null!, reg, null!, null!, module, new(), pointerSize: 4);
            var binder = new StructBinder(regs, slots, mem);
            var emitter = new CallEmitter(null!, reg, null!, module, mem, regs, slots, binder);

            var method = new MethodDefinition("Validate", MethodAttributes.Public,
                MethodSignature.CreateInstance(corlib.Char, [corlib.Char]));
            regs.SetSlot(16, new ArgExpr(method.Parameters[0], corlib.Char), 2);
            regs.RspDelta = 24;
            regs.SetSlot(regs.SlotKey(0), new StackAddrPlaceholder(16), 4);
            regs.SetSlot(regs.SlotKey(4), new ConstExpr(0, ValueKind.I4), 4);

            Assert.Equal(corlib.Char, emitter.ReceiverType());
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void ReadStack_SixteenByteFourFloatSlots_ReturnsPackedFloat4InsteadOfPackedLanes()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var module = new ModuleDefinition("Win32ReadStackFloat4", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var corlib = module.CorLibTypeFactory;
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib) { RspDelta = 40 };
            var slots = new StructSlotTable(regs);
            var reader = new OperandReader(regs, slots, null!, null!, corlib);

            var qKey = regs.SlotKey(0);
            regs.SetSlot(qKey, new FloatExpr(1f, single: true), 4);
            regs.SetSlot(qKey + 4, new FloatExpr(2f, single: true), 4);
            regs.SetSlot(qKey + 8, new FloatExpr(3f, single: true), 4);
            regs.SetSlot(qKey + 12, new FloatExpr(4f, single: true), 4);
            var pf4 = Assert.IsType<PackedFloat4Expr>(reader.ReadStack(qKey, 16));
            Assert.Equal(1f, Assert.IsType<FloatExpr>(pf4.Lane0).Value);
            Assert.Equal(4f, Assert.IsType<FloatExpr>(pf4.Lane3).Value);

            // Sub-4-byte interior slot prevents misreading as PackedFloat4Expr.
            regs.SetSlot(qKey + 2, new ConstExpr(7, ValueKind.I4), 2);
            Assert.IsNotType<PackedFloat4Expr>(reader.ReadStack(qKey, 16));

            // Non-float pointer + int + int still reads as PackedLanesExpr.
            var pKey = regs.SlotKey(16);
            var ptr = new LocalExpr(regs.NewLocal(new PointerTypeSignature(corlib.Byte)));
            regs.SetSlot(pKey, ptr, 4);
            regs.SetSlot(pKey + 4, new ConstExpr(12, ValueKind.I4), 4);
            regs.SetSlot(pKey + 8, new ConstExpr(0, ValueKind.I4), 4);
            Assert.IsType<PackedLanesExpr>(reader.ReadStack(pKey, 16));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void SpillLiveOut_PackedFloat4ToStructEntryLocal_StoresAllFourFields()
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win32;
            var fNames = new[] { "x", "y", "z", "w" };

            // Minimal v31 metadata with 1 ValueType (Quaternion) and 4 float fields.
            var strMs = new MemoryStream();
            int AddStr(string s)
            {
                var off = (int)strMs.Position;
                strMs.Write(System.Text.Encoding.UTF8.GetBytes(s));
                strMs.WriteByte(0);
                return off;
            }
            AddStr("");
            var qNameIdx = AddStr("Quaternion");
            var qNsIdx = AddStr("UnityEngine");
            var fNameIdxs = fNames.Select(AddStr).ToArray();
            // Add 1 minimal image entry (40 bytes) so MetadataModel + StubAssemblyBuilder resolve Quaternion.
            var imgNameIdx = AddStr("Test.dll");
            var asmNameIdx = AddStr("Test");
            var asmBytes = new byte[64];
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(0, 4), 0); // imageIndex
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(asmBytes.AsSpan(4, 4), 0x20000001u); // token
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(16, 4), asmNameIdx);
            var imgBytes = new byte[40];
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(0, 4), imgNameIdx);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(4, 4), 0); // assemblyIndex
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(8, 4), 0); // typeStart
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(12, 4), 1); // typeCount
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(24, 4), 0x00000001u); // token

            var strBytes = strMs.ToArray();

            var fieldBytes = new byte[4 * 12];
            for (var i = 0; i < 4; i++)
            {
                System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(fieldBytes.AsSpan(i * 12, 4), fNameIdxs[i]);
                System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(fieldBytes.AsSpan(i * 12 + 4, 4), 0); // typeIndex (Single)
                System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(fieldBytes.AsSpan(i * 12 + 8, 4), (uint)(0x04000001 + i));
            }
            // v31 Il2CppTypeDefinition is 88 bytes.
            var tdBytes = new byte[88];
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(0, 4), qNameIdx);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(4, 4), qNsIdx);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(8, 4), 1); // byvalTypeIndex (Quaternion)
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(12, 4), -1); // declaringTypeIndex
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(16, 4), -1); // parentIndex
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(20, 4), -1); // elementTypeIndex
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(24, 4), -1); // genericContainerIndex
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(tdBytes.AsSpan(28, 4), 0x00100101u); // flags
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(32, 4), 0); // fieldStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(36, 4), -1); // methodStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(40, 4), -1); // eventStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(44, 4), -1); // propertyStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(48, 4), -1); // nestedTypesStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(52, 4), -1); // interfacesStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(56, 4), -1); // vtableStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(tdBytes.AsSpan(60, 4), -1); // interfaceOffsetsStart
            System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(tdBytes.AsSpan(68, 2), 4); // fieldCount
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(tdBytes.AsSpan(80, 4), 1u); // bitfield: IsValueType

            var hdr = new byte[256];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(hdr.AsSpan(0, 4), 0xFAB11BAFu);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(4, 4), 31);
            var pos = hdr.Length;
            void SetSec(int hdrOff, byte[] data)
            {
                System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff, 4), pos);
                System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff + 4, 4), data.Length);
                pos += data.Length;
            }
            SetSec(24, strBytes);      // string
            SetSec(96, fieldBytes);    // fields
            SetSec(160, tdBytes);      // typeDefinitions
            SetSec(168, imgBytes);     // images
            SetSec(176, asmBytes);     // assemblies
            var mdBytes = new byte[pos];
            hdr.CopyTo(mdBytes, 0);
            var w = hdr.Length;
            strBytes.CopyTo(mdBytes, w); w += strBytes.Length;
            fieldBytes.CopyTo(mdBytes, w); w += fieldBytes.Length;
            tdBytes.CopyTo(mdBytes, w); w += tdBytes.Length;
            imgBytes.CopyTo(mdBytes, w); w += imgBytes.Length;
            asmBytes.CopyTo(mdBytes, w);

            // Synthetic 32-bit image containing:
            //   0x1000: Il2CppType for Single (data=0, bits=(0x0C << 16))
            //   0x1008: Il2CppType for Quaternion (data=0, bits=(0x11 << 16))
            //   0x1010: field offsets array [8, 12, 16, 20] (includes 8-byte Win32 object header)
            //   0x1020: Il2CppTypeDefinitionSizes.instance_size = 24 (8 + 16)
            var imgMem = new byte[0x40];
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x04, 4), 0x0Cu << 16); // R4
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x0C, 4), 0x11u << 16); // ValueType
            for (var i = 0; i < 4; i++)
                System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgMem.AsSpan(0x10 + i * 4, 4), 8 + i * 4);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgMem.AsSpan(0x20, 4), 24);

            var sink = new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
            using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
                Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
            var model = Il2CppStudio.Core.Metadata.MetadataModel.Build(md, sink);
            using var image = new TestImage32(imgMem);
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            typeof(Il2CppRegistration).GetField("_md", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!
                .SetValue(reg, md);
            typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeVas))!
                .SetValue(reg, (IReadOnlyList<ulong>)[0x10001000UL, 0x10001008UL]);
            typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.FieldOffsetTableVas))!
                .SetValue(reg, (IReadOnlyList<ulong>)[0x10001010UL]);
            typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeSizeTableVas))!
                .SetValue(reg, (IReadOnlyList<ulong>)[0x10001020UL]);
            var names = new Il2CppStudio.Core.Analysis.TypeNameService(md, model, reg);
            var stubs = new StubAssemblyBuilder(md, model, reg, names, sink);
            var stubMod = stubs.GetModule(0);
            var module = stubMod.Module;
            var corlib = module.CorLibTypeFactory;
            var qSig = stubs.GetTypeDef(0)!.ToTypeSignature(isValueType: true);
            var mem = new MemoryResolver(md, model, reg, names, stubs, module, MemoryResolver.BuildTypeIndex(model), pointerSize: 4);
            Assert.Equal(0, mem.TypeDefOf(qSig));
            Assert.Equal(16, mem.ValueSize(qSig));
            Assert.Equal(4, mem.FieldsOf(0, qSig).Count);

            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, corlib) { Mem = mem };
            var ctx = new EmitContext(body.Instructions, module, stubMod.Intrinsics);
            var qLocal = regs.NewLocal(qSig);

            var pred = new NativeBlock { Start = 0, End = 1, Va = BaseVa };
            var join = new NativeBlock { Start = 1, End = 2, Va = BaseVa + 4 };
            pred.Successors.Add(join);
            join.Predecessors.Add(pred);
            pred.LiveOut.Add(Register.XMM0);
            join.LiveIn.Add(Register.XMM0);

            // Seed join's _entryLocals[XMM0] = qLocal (via a predecessor exiting with a Quaternion local).
            var otherPred = new NativeBlock { Start = 2, End = 3, Va = BaseVa + 8 };
            otherPred.Successors.Add(join);
            join.Predecessors.Add(otherPred);
            otherPred.LiveOut.Add(Register.XMM0);
            regs.EnterBlock(otherPred, isEntry: false);
            regs.Set(Register.XMM0, new LocalExpr(qLocal));
            regs.SpillLiveOut(ctx, otherPred);
            regs.EnterBlock(join, isEntry: false);
            Assert.IsType<LocalExpr>(regs.Get(Register.XMM0));

            // Now spill a PackedFloat4Expr from pred into join: must emit 4 stfld into qLocal.
            var ilBefore = body.Instructions.Count;
            regs.EnterBlock(pred, isEntry: false);
            regs.Set(Register.XMM0, new PackedFloat4Expr(
                new FloatExpr(1f, true), new FloatExpr(2f, true),
                new FloatExpr(3f, true), new FloatExpr(4f, true), corlib.Single));
            regs.SpillLiveOut(ctx, pred);

            var stflds = body.Instructions.Skip(ilBefore).Where(i => i.OpCode == CilOpCodes.Stfld).ToList();
            Assert.Equal(4, stflds.Count);
            Assert.Equal(fNames, stflds.Select(i => ((IFieldDescriptor)i.Operand!).Name!.ToString()).ToArray());
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void IcfResolver_NativeArgumentExactTypeBeatsBaseAssignable()
    {
        var strMs = new MemoryStream();
        int AddStr(string s)
        {
            var off = (int)strMs.Position;
            strMs.Write(System.Text.Encoding.UTF8.GetBytes(s));
            strMs.WriteByte(0);
            return off;
        }
        AddStr("");
        var baseNameIdx = AddStr("Base");
        var derivedNameIdx = AddStr("Derived");
        var targetNameIdx = AddStr("Target");
        var acceptDerivedIdx = AddStr("AcceptDerived");
        var acceptBaseIdx = AddStr("AcceptBase");
        var paramNameIdx = AddStr("arg");
        var imgNameIdx = AddStr("Test.dll");
        var asmNameIdx = AddStr("Test");
        var strBytes = strMs.ToArray();

        // 2 Il2CppMethodDefinition records (v31 = 36 bytes each).
        var methodBytes = new byte[2 * 36];
        void WriteMethod(int idx, int nameIdx, int paramStart, uint token)
        {
            var s = methodBytes.AsSpan(idx * 36, 36);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[0..4], nameIdx);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[4..8], 2); // declaring = Target
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[8..12], 0); // returnType = Void
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(s[12..16], 0x08000001u); // returnParameterToken
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[16..20], paramStart);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[20..24], -1); // genericContainerIndex
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(s[24..28], token);
            System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(s[28..30], 0x0006); // Public
            System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(s[32..34], 0xFFFF); // Slot (non-virtual)
            System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(s[34..36], 1); // ParameterCount
        }
        WriteMethod(0, acceptDerivedIdx, 0, 0x06000001u);
        WriteMethod(1, acceptBaseIdx, 1, 0x06000002u);

        // 2 Il2CppParameterDefinition records (v31 = 12 bytes each).
        var paramBytes = new byte[2 * 12];
        void WriteParam(int idx, uint token, int typeIndex)
        {
            var s = paramBytes.AsSpan(idx * 12, 12);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[0..4], paramNameIdx);
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(s[4..8], token);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[8..12], typeIndex);
        }
        WriteParam(0, 0x08000002u, 2); // Derived
        WriteParam(1, 0x08000003u, 1); // Base

        // 3 Il2CppTypeDefinition records (v31 = 88 bytes each): Base (0), Derived (1), Target (2).
        var tdBytes = new byte[3 * 88];
        void WriteTypeDef(int idx, int nameIdx, int byval, int parent, int methodStart, ushort methodCount, uint token)
        {
            var s = tdBytes.AsSpan(idx * 88, 88);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[0..4], nameIdx);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[4..8], 0); // namespace ""
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[8..12], byval);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[12..16], -1); // declaring
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[16..20], parent);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[20..24], -1); // element
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[24..28], -1); // genericContainer
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(s[28..32], 0x00100001u); // Public | Class
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[32..36], -1); // fieldStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[36..40], methodStart);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[40..44], -1); // eventStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[44..48], -1); // propertyStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[48..52], -1); // nestedTypesStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[52..56], -1); // interfacesStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[56..60], -1); // vtableStart
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(s[60..64], -1); // interfaceOffsetsStart
            System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(s[64..66], methodCount);
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(s[84..88], token);
        }
        WriteTypeDef(0, baseNameIdx, 1, -1, -1, 0, 0x02000001u);
        WriteTypeDef(1, derivedNameIdx, 2, 1, -1, 0, 0x02000002u);
        WriteTypeDef(2, targetNameIdx, 3, -1, 0, 2, 0x02000003u);

        var asmBytes = new byte[64];
        System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(0, 4), 0); // imageIndex
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(asmBytes.AsSpan(4, 4), 0x20000001u);
        System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(asmBytes.AsSpan(16, 4), asmNameIdx);
        var imgBytes = new byte[40];
        System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(0, 4), imgNameIdx);
        System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(4, 4), 0);
        System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(imgBytes.AsSpan(8, 4), 0); // typeStart
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(12, 4), 3); // typeCount
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgBytes.AsSpan(24, 4), 0x00000001u);

        var hdr = new byte[256];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(hdr.AsSpan(0, 4), 0xFAB11BAFu);
        System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(4, 4), 31);
        var pos = hdr.Length;
        void SetSec(int hdrOff, byte[] data)
        {
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff, 4), pos);
            System.Buffers.Binary.BinaryPrimitives.WriteInt32LittleEndian(hdr.AsSpan(hdrOff + 4, 4), data.Length);
            pos += data.Length;
        }
        SetSec(24, strBytes);      // string
        SetSec(48, methodBytes);   // methods
        SetSec(88, paramBytes);    // parameters
        SetSec(160, tdBytes);      // typeDefinitions
        SetSec(168, imgBytes);     // images
        SetSec(176, asmBytes);     // assemblies
        var mdBytes = new byte[pos];
        hdr.CopyTo(mdBytes, 0);
        var w = hdr.Length;
        strBytes.CopyTo(mdBytes, w); w += strBytes.Length;
        methodBytes.CopyTo(mdBytes, w); w += methodBytes.Length;
        paramBytes.CopyTo(mdBytes, w); w += paramBytes.Length;
        tdBytes.CopyTo(mdBytes, w); w += tdBytes.Length;
        imgBytes.CopyTo(mdBytes, w); w += imgBytes.Length;
        asmBytes.CopyTo(mdBytes, w);

        // 4 Il2CppType records (8 bytes each on 32-bit):
        //   0x1000: Void (data=0, bits=(0x01 << 16))
        //   0x1008: Class Base (data=0, bits=(0x12 << 16))
        //   0x1010: Class Derived (data=1, bits=(0x12 << 16))
        //   0x1018: Class Target (data=2, bits=(0x12 << 16))
        var imgMem = new byte[0x20];
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x04, 4), 0x01u << 16);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x08, 4), 0);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x0C, 4), 0x12u << 16);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x10, 4), 1);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x14, 4), 0x12u << 16);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x18, 4), 2);
        System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(imgMem.AsSpan(0x1C, 4), 0x12u << 16);

        var sink = new Il2CppStudio.Core.Diagnostics.DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var md = Il2CppStudio.Core.Metadata.GlobalMetadata.Load(
            Il2CppStudio.Core.IO.VirtualFileBuffer.FromArray("global-metadata.dat", mdBytes), sink);
        var model = Il2CppStudio.Core.Metadata.MetadataModel.Build(md, sink);
        using var image = new TestImage32(imgMem);
        var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        typeof(Il2CppRegistration).GetField("_md", System.Reflection.BindingFlags.Instance | System.Reflection.BindingFlags.NonPublic)!
            .SetValue(reg, md);
        typeof(Il2CppRegistration).GetProperty(nameof(Il2CppRegistration.TypeVas))!
            .SetValue(reg, (IReadOnlyList<ulong>)[0x10001000UL, 0x10001008UL, 0x10001010UL, 0x10001018UL]);
        var names = new Il2CppStudio.Core.Analysis.TypeNameService(md, model, reg);

        var module = new ModuleDefinition("synthetic");
        var derivedSig = new TypeReference(module, "", "Derived").ToTypeSignature(isValueType: false);
        var baseSig = new TypeReference(module, "", "Base").ToTypeSignature(isValueType: false);
        var fakeVa = 0x10002000UL;
        var cExact = new Il2CppStudio.Core.Analysis.NativeSymbol(fakeVa, 0, -1, "Target::AcceptDerived", null);
        var cBase = new Il2CppStudio.Core.Analysis.NativeSymbol(fakeVa, 1, -1, "Target::AcceptBase", null);

        var derivedCtx = new IcfCallContext(NativeArguments:
        [
            new IcfNativeArgument(Kind: ValueKind.Ref, TypeDef: 2),
            new IcfNativeArgument(derivedSig, ValueKind.Ref, 1),
        ]);
        Assert.Equal(0, IcfResolver.Choose([cBase, cExact], receiverTypeDef: 2, md, reg, names, context: derivedCtx)!.MethodIndex);
        Assert.Equal(0, IcfResolver.Choose([cExact, cBase], receiverTypeDef: 2, md, reg, names, context: derivedCtx)!.MethodIndex);

        var baseCtx = new IcfCallContext(NativeArguments:
        [
            new IcfNativeArgument(Kind: ValueKind.Ref, TypeDef: 2),
            new IcfNativeArgument(baseSig, ValueKind.Ref, 0),
        ]);
        Assert.Equal(1, IcfResolver.Choose([cBase, cExact], receiverTypeDef: 2, md, reg, names, context: baseCtx)!.MethodIndex);
    }

    [Fact]
    public void GenericSpecCopyMatcher_HashesMatchNormalizedAndAbstractEquivalence()
    {
        IReadOnlyList<Instruction> Decode64(Action<Assembler> emit)
        {
            var a = new Assembler(64);
            emit(a);
            var ms = new MemoryStream();
            a.Assemble(new StreamCodeWriter(ms), 0x140001000UL);
            return Il2CppStudio.Core.Disassembly.X64Disassembler.DisassembleBytes(ms.ToArray(), 0x140001000UL, 0x140000000UL, 64).Instructions;
        }

        // Abstract hashes: exact distinguishes registers; loose ignores registers; bag ignores order.
        var abs1 = Decode64(a => { a.mov(r8, rbx); a.add(r8, 4); a.ret(); });
        var absRenamed = Decode64(a => { a.mov(rcx, rdx); a.add(rcx, 4); a.ret(); });
        var absReordered = Decode64(a => { a.add(rcx, 4); a.mov(rcx, rdx); a.ret(); });
        var h1 = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeAbstractHashes(null, null, abs1, 0x140001000UL, 0x140002000UL);
        var hRen = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeAbstractHashes(null, null, absRenamed, 0x140001000UL, 0x140002000UL);
        var hReo = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeAbstractHashes(null, null, absReordered, 0x140001000UL, 0x140002000UL);
        Assert.NotEqual(h1.Exact, hRen.Exact);
        Assert.Equal(h1.Loose, hRen.Loose);
        Assert.NotEqual(hRen.Loose, hReo.Loose);
        Assert.Equal(hRen.Bag, hReo.Bag);

        // Normalized hashes: xor/sub zero == mov 0, test r,r == cmp r,0, inc == add 1, dec == sub -1, L2 addss == addsd.
        var xorZero = Decode64(a => { a.xor(eax, eax); a.ret(); });
        var subZero = Decode64(a => { a.sub(ecx, ecx); a.ret(); });
        var movZero = Decode64(a => { a.mov(edx, 0); a.ret(); });
        var nXor = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, xorZero, 0x140001000UL, 0x140002000UL);
        var nSub = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, subZero, 0x140001000UL, 0x140002000UL);
        var nMov = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, movZero, 0x140001000UL, 0x140002000UL);
        Assert.Equal(nMov.N1, nXor.N1);
        Assert.Equal(nMov.N1, nSub.N1);
        Assert.Equal(nMov.N2, nXor.N2);

        var testSelf = Decode64(a => { a.test(eax, eax); a.ret(); });
        var cmpZero = Decode64(a => { a.cmp(ecx, 0); a.ret(); });
        Assert.Equal(
            Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, cmpZero, 0x140001000UL, 0x140002000UL).N1,
            Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, testSelf, 0x140001000UL, 0x140002000UL).N1);

        var incIns = Decode64(a => { a.inc(eax); a.ret(); });
        var addOne = Decode64(a => { a.add(ecx, 1); a.ret(); });
        Assert.Equal(
            Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, addOne, 0x140001000UL, 0x140002000UL).N1,
            Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, incIns, 0x140001000UL, 0x140002000UL).N1);

        var decIns = Decode64(a => { a.dec(eax); a.ret(); });
        var subNegOne = Decode64(a => { a.sub(ecx, -1); a.ret(); });
        Assert.Equal(
            Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, subNegOne, 0x140001000UL, 0x140002000UL).N1,
            Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, decIns, 0x140001000UL, 0x140002000UL).N1);

        var addSs = Decode64(a => { a.addss(xmm0, xmm1); a.ret(); });
        var addSd = Decode64(a => { a.addsd(xmm0, xmm1); a.ret(); });
        var nSs = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, addSs, 0x140001000UL, 0x140002000UL);
        var nSd = Il2CppStudio.Core.Lifting.Runtime.GenericSpecCopyMatcher.ComputeNormalizedHashes(null, null, addSd, 0x140001000UL, 0x140002000UL);
        Assert.NotEqual(nSs.N1, nSd.N1);
        Assert.Equal(nSs.N2, nSd.N2);
    }

    private sealed class TestImage32(byte[]? data = null) : IBinaryImage
    {
        private readonly byte[] _data = data ?? [];
        public string Path => "empty32.dll";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X86;
        public bool Is64Bit => false;
        public ulong ImageBase => 0x10000000;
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
