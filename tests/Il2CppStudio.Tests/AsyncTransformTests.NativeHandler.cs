using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    [Theory]
    [InlineData("isinst", null)]
    [InlineData("padding", null)]
    [InlineData("padding-truncated", "decode")]
    [InlineData("padding-gap", "decode")]
    [InlineData("unverified-tail", "decode")]
    [InlineData("assignable", null)]
    [InlineData("generic", null)]
    [InlineData("custom", null)]
    [InlineData("custom-generic", null)]
    [InlineData("custom-wrong-owner", "method-identity")]
    [InlineData("custom-try", null)]
    [InlineData("custom-try-void", "method-identity")]
    [InlineData("custom-try-read", "continuation-value")]
    [InlineData("custom-wrong-argument", "method-identity")]
    [InlineData("const", null)]
    [InlineData("reference", null)]
    [InlineData("const-reference", null)]
    [InlineData("reference-assignable", null)]
    [InlineData("reference-dispatch", "dispatch-object")]
    [InlineData("reference-argument", "exception-argument")]
    [InlineData("reference-miss", "miss-object")]
    [InlineData("flags", "catch-object:flags")]
    [InlineData("slot", "catch-object:slot")]
    [InlineData("regions", null)]
    [InlineData("regions-distinct", null)]
    [InlineData("regions-nested", "regions:nested:catch-state")]
    [InlineData("tree", null)]
    [InlineData("tree-custom", null)]
    [InlineData("tree-shared-end", null)]
    [InlineData("tree-reversed", null)]
    [InlineData("tree-branch", null)]
    [InlineData("tree-crossing", "regions:nested:crossing-state")]
    [InlineData("tree-duplicate", "regions:nested:ambiguous-state")]
    [InlineData("tree-handler-state", "regions:nested:handler-in-parent")]
    [InlineData("tree-split", "regions:nested:split-range")]
    [InlineData("tree-inner", "regions:nested:inner:state")]
    [InlineData("tree-identity", "regions:nested:handler-identity")]
    [InlineData("tree-target", "regions:nested:leave-target")]
    [InlineData("tree-descriptor", "regions:nested:descriptor")]
    [InlineData("tree-emit-stack", null)]
    [InlineData("tree-emit-exit", null)]
    [InlineData("tree-emit-leave", null)]
    [InlineData("finally", null)]
    [InlineData("finally-deep", null)]
    [InlineData("finally-parent", "regions:nested:unwind-parent")]
    [InlineData("finally-body", "regions:nested:finally-body")]
    [InlineData("finally-value", "regions:nested:finally-normal")]
    [InlineData("finally-skip", "regions:nested:finally-bypass")]
    [InlineData("finally-chain", "regions:nested:unwind-chain")]
    [InlineData("finally-emit-copy", null)]
    [InlineData("regions-clauses", "regions:clauses")]
    [InlineData("regions-gap", "regions:gap")]
    [InlineData("regions-descriptor", "regions:descriptor")]
    [InlineData("regions-missing", "regions:funclet")]
    [InlineData("regions-unproven", "regions:state")]
    [InlineData("reordered", null)]
    [InlineData("other-register", "builder")]
    [InlineData("foreign-builder", "non-bcl-builder")]
    [InlineData("clobbered", "exception-argument")]
    [InlineData("lost-marker", "method-info")]
    [InlineData("stack-alias", "parent-frame")]
    [InlineData("bad-exit", null)]
    [InlineData("alias", "parent-frame")]
    [InlineData("overlap", "parent-frame")]
    [InlineData("layout", "field-layout")]
    [InlineData("cleanup", "regions:nested:finally-abi")]
    [InlineData("descriptor", "catch-object")]
    [InlineData("second", "continuation-count")]
    [InlineData("open", "protected-range")]
    [InlineData("filter", "dispatch-identity")]
    [InlineData("subtype", "dispatch-type")]
    [InlineData("wrong-this", "receiver")]
    [InlineData("wrong-state", "state")]
    [InlineData("other-field", "builder")]
    [InlineData("changed", "exception-argument")]
    [InlineData("unresolved", "method-identity")]
    [InlineData("other-method", "method-identity")]
    [InlineData("other-owner", "method-identity")]
    [InlineData("extra-call", "continuation-value")]
    [InlineData("miss", "miss-object")]
    [InlineData("no-raise", "miss-raise")]
    [InlineData("extra-store", "epilogue")]
    public void NativeHandlerRequiresTheCompleteFrameDispatchAndCall(string mutation, string? decline)
    {
        const ulong imageBase = 0x180000000, typeVa = imageBase + 0x4000, testVa = imageBase + 0x5000,
            raiseVa = imageBase + 0x6000, setVa = imageBase + 0x7000, markerVa = imageBase + 0x8000;
        var generic = mutation is "generic" or "custom-generic";
        var custom = mutation.StartsWith("custom", StringComparison.Ordinal) || mutation is "tree-custom" or "tree-identity";
        var treeCatch = mutation.StartsWith("tree", StringComparison.Ordinal);
        var cleanup = mutation.StartsWith("finally", StringComparison.Ordinal);
        var deep = mutation is "finally-deep" or "finally-parent";
        var trying = mutation.StartsWith("custom-try", StringComparison.Ordinal);
        var byRef = mutation.Contains("reference", StringComparison.Ordinal);
        var regions = mutation.StartsWith("regions", StringComparison.Ordinal);
        var assignable = mutation is "assignable" or "filter" or "reference-assignable";
        var module = new ModuleDefinition("Synthetic.dll", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var f = module.CorLibTypeFactory;
        var exception = new TypeReference(module, f.CorLibScope, "System", "Exception").ToTypeSignature(false);
        TypeReference Builder(string name) => new(module, mutation == "foreign-builder" ? module : f.CorLibScope,
            "System.Runtime.CompilerServices", name);
        TypeSignature builderType = generic
            ? new GenericInstanceTypeSignature(Builder("AsyncTaskMethodBuilder`1"), true, [f.Int32])
            : Builder("AsyncTaskMethodBuilder").ToTypeSignature(true);
        if (custom)
        {
            var definition = new TypeReference(module, module, "Synthetic", generic ? "Builder`1" : "Builder");
            builderType = generic ? new GenericInstanceTypeSignature(definition, true, [f.Int32]) : definition.ToTypeSignature(true);
        }
        var machine = new TypeDefinition("Synthetic", "<Run>d__1", TypeAttributes.Sealed,
            new TypeReference(module, f.CorLibScope, "System", "ValueType"));
        module.TopLevelTypes.Add(machine);
        var method = new MethodDefinition("MoveNext", MethodAttributes.Public, MethodSignature.CreateInstance(f.Void));
        machine.Methods.Add(method);
        var state = new FieldDefinition("<>1__state", FieldAttributes.Public, f.Int32);
        var builder = new FieldDefinition("<>t__builder", FieldAttributes.Public, builderType);
        machine.Fields.Add(state);
        machine.Fields.Add(builder);
        var set = new MemberReference(mutation is "other-owner" or "custom-wrong-owner" ? Builder("AsyncVoidMethodBuilder") : builderType.ToTypeDefOrRef(),
            mutation == "other-method" ? "Observe" : trying ? "TrySetException" : "SetException",
            MethodSignature.CreateInstance(trying && mutation != "custom-try-void" ? f.Boolean : f.Void,
                [mutation == "custom-wrong-argument" ? f.Object : exception]));

        DisassembledFunction Decode(Assembler asm, ulong va)
        {
            using var stream = new MemoryStream();
            asm.Assemble(new StreamCodeWriter(stream), va);
            if (mutation.StartsWith("padding", StringComparison.Ordinal))
                stream.Write([0xCC, 0x90, 0x66, 0x90]);
            return X64Disassembler.DisassembleBytes(stream.ToArray(), va, imageBase, 64);
        }
        var main = new Assembler(64);
        main.mov(__qword_ptr[rsp + 8], mutation == "alias" ? rdx : rcx);
        main.sub(rsp, 0x48);
        if (mutation == "stack-alias") main.lea(rax, __[rsp + 32]);
        if (mutation == "overlap") main.mov(__dword_ptr[rsp + 0x54], eax);
        main.call(imageBase + 0x9000);
        var finish = main.CreateLabel();
        if (treeCatch || cleanup)
        {
            main.call(imageBase + 0x9100);
            if (mutation is "tree-branch" or "finally-skip") main.je(finish);
            if (cleanup)
            {
                main.mov(rax, __qword_ptr[rsp + 0x50]);
                main.mov(__dword_ptr[rax], -1);
            }
            if (mutation != "tree-shared-end") main.call(imageBase + 0x9200);
            if (mutation == "tree-split") main.call(imageBase + 0x9300);
        }
        if (mutation == "regions-gap") main.call(imageBase + 0x9200);
        if (regions) main.call(imageBase + 0x9100);
        main.Label(ref finish);
        main.add(rsp, 0x48);
        main.ret();
        var parent = Decode(main, imageBase + 0x1000);
        var start = (uint)(parent.Instructions[2].IP - imageBase);
        var exit = (uint)(parent.Instructions[^2].IP - imageBase);
        var flags = mutation switch { "const" => 1u, "const-reference" => 9u, "flags" => 0x40u, _ => byRef ? 8u : 0u };
        var clause = new X64CatchClause(0x2000, mutation == "slot" ? 0 : 0x28, 0x3000, flags, mutation == "second" ? [exit, start] : [exit]);
        var eh = new X64ExceptionInfo(1, [new X64TryBlock(0, 0, 1, [clause])],
            mutation == "cleanup" ? [new X64UnwindAction(-1, 0x9000)] : [],
            mutation == "open" ? [new X64IpState(start, 0)] : [new X64IpState(start, 0), new X64IpState(exit, -1)]);

        if (regions)
        {
            var sibling = clause with
            {
                TypeDescriptorRva = mutation == "regions-descriptor" ? 0x3100u : clause.TypeDescriptorRva,
                HandlerRva = mutation is "regions-distinct" or "regions-missing" or "regions-unproven" ? 0x2400u : clause.HandlerRva,
            };
            var second = new X64TryBlock(mutation == "regions-nested" ? 1 : 2, 2, 3,
                mutation == "regions-clauses" ? [sibling, clause] : [sibling]);
            var map = new List<X64IpState> { new(start, 0) };
            if (mutation == "regions-gap") map.Add(new((uint)(parent.Instructions[3].IP - imageBase), -1));
            map.Add(new((uint)(parent.Instructions[^3].IP - imageBase), 2));
            map.Add(new(exit, -1));
            eh = new X64ExceptionInfo(3, [eh.TryBlocks.Single(), second], [], map);
        }
        uint Rva(int n) => (uint)(parent.Instructions[n].IP - imageBase);
        if (treeCatch)
        {
            var outer = new X64TryBlock(0, 2, 3, [clause]);
            var inner = new X64TryBlock(mutation == "tree-duplicate" ? 0 : 1, 1, mutation == "tree-crossing" ? 3 : 2,
                [clause with { HandlerRva = 0x2400, ContinuationRvas = [mutation == "tree-target" ? Rva(4) : exit],
                    TypeDescriptorRva = mutation == "tree-descriptor" ? 0x3300u : clause.TypeDescriptorRva }]);
            var map = new List<X64IpState> { new(start, 0), new(Rva(3), mutation == "tree-handler-state" ? 2 : 1) };
            if (mutation != "tree-shared-end") map.Add(new(Rva(mutation == "tree-branch" ? 5 : 4), 0));
            if (mutation == "tree-split") map.Add(new(Rva(5), 1));
            map.Add(new(exit, -1));
            eh = new X64ExceptionInfo(3, mutation == "tree-reversed" ? [inner, outer] : [outer, inner], [], map);
        }
        if (cleanup)
        {
            eh = new X64ExceptionInfo(2, [new X64TryBlock(0, 1, 2, [clause])],
                [new(-1, 0), new(mutation == "finally-chain" ? 1 : 0, 0x2800) { IsFrameHandler = true }, new(-1, 0)],
                [new(start, 0), new(Rva(3), 1), new(Rva(mutation == "finally-skip" ? 5 : 4), 0), new(exit, -1)]);
            if (deep)
                eh = new X64ExceptionInfo(4, [new(0, 3, 4, [clause]), new(1, 2, 3, [clause with { HandlerRva = 0x2400 }])],
                    [new(-1, 0), new(0, 0), new(1, 0x2800) { IsFrameHandler = true },
                        new(mutation == "finally-parent" ? -1 : 0, 0), new(-1, 0)],
                    [new(start, 0), new(Rva(3), 2), new(Rva(4), 1), new(exit, -1)]);
        }

        var asm = new Assembler(64);
        var miss = asm.CreateLabel();
        var done = asm.CreateLabel();
        if (mutation == "reordered") asm.mov(__qword_ptr[rsp + 16], rdx);
        asm.push(rbp);
        asm.sub(rsp, 0x20);
        asm.mov(rbp, rdx);
        if (assignable)
        {
            asm.mov(rax, __qword_ptr[rbp + 0x28]);
            if (byRef) asm.mov(rax, __qword_ptr[rax]);
            asm.mov(rdx, __qword_ptr[rax]);
        }
        else
        {
            asm.mov(rcx, __qword_ptr[rbp + 0x28]);
            if (byRef && mutation != "reference-dispatch") asm.mov(rcx, __qword_ptr[rcx]);
        }
        asm.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, assignable ? Register.RCX : Register.RDX,
            new MemoryOperand(Register.RIP, (long)typeVa)));
        asm.call(testVa);
        if (assignable) asm.test(al, al);
        else asm.test(rax, rax);
        asm.je(miss);
        if (generic) asm.mov(rdx, rax);
        if (mutation is "reordered" or "other-register")
        {
            asm.mov(rcx, __qword_ptr[rbp + 0x50]);
            asm.xor(r8d, r8d);
            asm.mov(rdx, __qword_ptr[rbp + 0x28]);
            asm.mov(__dword_ptr[rcx], -2);
            asm.add(mutation == "other-register" ? rsp : rcx, 8);
        }
        else
        {
            asm.mov(rax, __qword_ptr[rbp + (mutation == "wrong-this" ? 0x48 : 0x50)]);
            asm.mov(__dword_ptr[rax], mutation == "wrong-state" ? -1 : -2);
            asm.lea(rcx, __[rax + (mutation == "other-field" ? 16 : 8)]);
            if (mutation == "clobbered") asm.mov(rdx, rax);
            else if (!generic) asm.mov(rdx, __qword_ptr[rbp + (mutation == "changed" ? 0x30 : 0x28)]);
            if (byRef && mutation != "reference-argument") asm.mov(rdx, __qword_ptr[rdx]);
            if (generic) asm.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.R8,
                new MemoryOperand(Register.RIP, (long)markerVa)));
            else if (mutation != "lost-marker") asm.xor(r8d, r8d);
        }
        asm.call(setVa);
        if (mutation == "extra-call") asm.call(setVa);
        if (mutation == "custom-try-read") asm.test(al, al);
        if (generic) asm.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RAX,
            new MemoryOperand(Register.RIP, (long)imageBase + exit)));
        else asm.xor(eax, eax);
        asm.jmp(done);
        asm.Label(ref miss);
        asm.mov(rcx, __qword_ptr[rbp + (mutation == "miss" ? 0x30 : 0x28)]);
        if (byRef && mutation != "reference-miss") asm.mov(rcx, __qword_ptr[rcx]);
        asm.xor(edx, edx);
        asm.call(raiseVa);
        asm.int3();
        asm.Label(ref done);
        if (mutation == "extra-store") asm.mov(__dword_ptr[rbp + 0x38], eax);
        asm.add(rsp, 0x20);
        asm.pop(rbp);
        asm.ret();
        var funclet = Decode(asm, imageBase + eh.TryBlocks[0].Catches[0].HandlerRva);
        if (mutation == "padding-truncated") funclet = funclet with { Truncated = true };
        if (mutation == "padding-gap") parent = parent with { EndVa = parent.EndVa + 1 };
        if (mutation == "unverified-tail") funclet = funclet with { EndVa = funclet.EndVa + 4 };
        MetadataUsage? Usage(ulong va) => va == typeVa ? new(va, MetadataUsageKind.TypeInfo, 1)
            : va == markerVa ? new(va, MetadataUsageKind.MethodRef, 2) : null;
        RuntimeHelperKind Helper(ulong va) => va == testVa && !assignable ? RuntimeHelperKind.IsInst
            : va == raiseVa && mutation != "no-raise" ? RuntimeHelperKind.Raise : RuntimeHelperKind.Unknown;
        DisassembledFunction Sibling(uint rva)
        {
            if (rva == 0x2800)
            {
                var action = new Assembler(64);
                action.mov(rax, __qword_ptr[rdx + 0x50]);
                action.mov(__dword_ptr[rax], mutation == "finally-value" ? 1 : -1);
                if (mutation == "finally-body") action.call(setVa);
                action.ret();
                return Decode(action, imageBase + rva);
            }
            var decoded = Decode(asm, imageBase + rva);
            if (mutation == "tree-identity")
            {
                var altered = decoded.Instructions.ToArray();
                altered[Array.FindIndex(altered, i => i.NearBranchTarget == setVa)].NearBranch64 = setVa + 8;
                return decoded with { Instructions = altered };
            }
            if (mutation is not ("regions-unproven" or "tree-inner")) return decoded;
            var instructions = decoded.Instructions.ToArray();
            var index = Array.FindIndex(instructions, ins => ins.Code == Code.Mov_rm32_imm32);
            instructions[index].Immediate32 = 1;
            return decoded with { Instructions = instructions };
        }
        var variant = treeCatch ? "nested-catch" : cleanup ? "nested-finally"
            : mutation == "padding" ? "return-padding" : regions ? "adjacent-regions" : byRef ? "reference-catch" : mutation == "const" ? "const-catch"
            : trying ? "try-setexception" : custom ? "custom-builder" : null;
        var variantKey = "async:eh:variant:" + variant;
        var beforeProof = Hits(variantKey);
        var reason = AsyncHandler.Plan(method, field => field == state ? 0 : mutation == "layout" ? -1 : 8,
            eh, mutation == "descriptor" ? null : ".?AUIl2CppExceptionWrapper@@", parent, funclet, imageBase,
            Usage, i => i == 1 && mutation != "subtype" ? exception : f.Object,
            (va, token) => va == setVa + 8 ? new MemberReference(builderType.ToTypeDefOrRef(), "TrySetException",
                    MethodSignature.CreateInstance(f.Boolean, [exception]))
                : va == setVa && mutation != "unresolved" && (generic ? token?.Index == 2 : token is null) ? set : null,
            va => va == testVa && mutation is "assignable" or "reference-assignable", Helper, out var plan, mutation == "regions-missing" ? null : Sibling);
        Assert.Equal(decline, reason);
        if (decline is not null)
        {
            Assert.Null(plan);
            return;
        }
        Assert.NotNull(plan);
        if (variant is not null) Assert.Equal(beforeProof + (ShapeCounters.Enabled ? 1 : 0), Hits(variantKey));
        Assert.Equal((start, exit), Assert.Single(plan.ProtectedRanges));
        Assert.False(HandlerEmission.Analyze(eh, eh.TryBlocks.First(), clause, funclet.Instructions,
            Usage, Helper, imageBase, 0x1000, (uint)(parent.EndVa - imageBase)).IsProven);

        using var image = RawDumpBinaryImage.Load("synthetic.bin", new byte[256], NullDiagnosticSink.Instance,
            new BinaryLoadOptions(ImageBaseOverride: imageBase, ArchitectureOverride: CpuArchitecture.X64));
        var graph = new BlockGraph(parent.Instructions, Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image)),
            extraLeaderVas: [imageBase + start, imageBase + exit,
                .. plan.Async!.Regions.SelectMany(r => new[] { imageBase + r.Start, imageBase + r.End, imageBase + (r.Finally?.Resume ?? r.End) })]);
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        var ranges = new Dictionary<NativeBlock, (int, int)>();
        var snapshots = new Dictionary<NativeBlock, BlockEntrySnapshot>();
        foreach (var b in graph.Blocks)
        {
            var pos = body.Instructions.Count;
            b.Label.Instruction = body.Instructions.Add(CilOpCodes.Nop);
            if (mutation == "tree-emit-stack" && b.Va == imageBase + Rva(3)) body.Instructions.Add(CilOpCodes.Ldc_I4_1);
            if (mutation == "tree-emit-leave" && b.Va == imageBase + Rva(3))
                body.Instructions.Add(CilOpCodes.Br, graph.BlockAt(imageBase + exit)!.Label);
            if (mutation == "tree-branch" && b.Va == imageBase + Rva(3))
            {
                body.Instructions.Add(CilOpCodes.Ldc_I4_1);
                body.Instructions.Add(CilOpCodes.Brtrue, graph.BlockAt(imageBase + exit)!.Label);
            }
            if (cleanup && b.Va == imageBase + Rva(4))
            {
                body.Instructions.Add(CilOpCodes.Ldarg_0);
                body.Instructions.Add(CilOpCodes.Ldc_I4, mutation == "finally-emit-copy" ? 0 : -1);
                body.Instructions.Add(CilOpCodes.Stfld, state);
            }
            if (mutation == "isinst" && b.Va == imageBase + start)
            {
                body.Instructions.Add(CilOpCodes.Ldarg_0);
                body.Instructions.Add(CilOpCodes.Ldflda, builder);
                body.Instructions.Add(CilOpCodes.Call, new MemberReference(builderType.ToTypeDefOrRef(),
                    "SetResult", MethodSignature.CreateInstance(f.Void)));
            }
            if (b.Va == imageBase + exit)
            {
                if (mutation is "bad-exit" or "tree-emit-exit") body.Instructions.Add(CilOpCodes.Ldc_I4, 1);
                body.Instructions.Add(CilOpCodes.Ret);
            }
            ranges[b] = (pos, body.Instructions.Count);
            snapshots[b] = new(0x48, new Dictionary<long, Expr>(), new Dictionary<Register, Expr?>());
        }
        var before = body.Instructions.ToArray();
        var emitDecline = mutation switch
        {
            "bad-exit" => "async-exit",
            "tree-emit-exit" => "nested-exit",
            "tree-emit-stack" => "nested-stack-nonempty-leave",
            "tree-emit-leave" => "nested-leave-target",
            "finally-emit-copy" => "nested-finally-copy",
            _ => null,
        };
        var key = emitDecline is not null ? "async:eh:declined:emit:" + emitDecline : "async:eh:emitted:setexception";
        var prior = Hits(key);
        var emitted = HandlerRegionEmitter.TryEmit(ctx, body, graph, plan, clause, exception, imageBase,
            graph.Blocks, ranges, snapshots, new HashSet<NativeBlock>(), t => new CilLocalVariable(t), f.Void);
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
        if (emitDecline is not null)
        {
            Assert.False(emitted);
            Assert.Equal(before, body.Instructions.ToArray());
            Assert.Empty(body.LocalVariables);
            Assert.Empty(body.ExceptionHandlers);
            return;
        }
        Assert.True(emitted);
        if (treeCatch || cleanup)
        {
            Assert.Equal(deep ? 3 : 2, body.ExceptionHandlers.Count);
            var inner = body.ExceptionHandlers[0];
            var outer = body.ExceptionHandlers[1];
            Assert.Equal(cleanup ? CilExceptionHandlerType.Finally : CilExceptionHandlerType.Exception, inner.HandlerType);
            Assert.Equal(CilExceptionHandlerType.Exception, outer.HandlerType);
            Assert.Equal(cleanup && !deep ? 1 : 2, body.LocalVariables.Count);
            Assert.Equal(cleanup && !deep ? 1 : 2, body.Instructions.Count(i => ReferenceEquals(i.Operand, set)));
            Assert.Equal(cleanup ? 1 : 0, body.Instructions.Count(i => i.OpCode.Code == CilCode.Endfinally));
            Assert.Equal(deep ? 3 : 2, body.Instructions.Count(i => ReferenceEquals(i.Operand, state)));
            var leaves = body.Instructions.Where(i => i.OpCode.Code == CilCode.Leave).ToArray();
            Assert.Equal((cleanup && !deep || mutation == "tree-shared-end" ? 3 : 4) + (mutation == "tree-branch" ? 1 : 0), leaves.Length);
            Assert.Same(graph.BlockAt(imageBase + exit)!.Label, leaves[^1].Operand);
            if (mutation != "tree-shared-end")
                Assert.Contains(leaves, i => ReferenceEquals(i.Operand, graph.BlockAt(imageBase + plan.Async.Regions[^1].End)!.Label));
            new AssemblyDefinition("Synthetic", new Version(1, 0)).Modules.Add(module);
            method.CilMethodBody = body;
            using var output = new MemoryStream();
            module.Write(output);
            Assert.True(outer.TryStart!.Offset < inner.TryStart!.Offset);
            Assert.True(inner.HandlerEnd!.Offset <= outer.TryEnd!.Offset);
            return;
        }
        var region = Assert.Single(body.ExceptionHandlers);
        var local = Assert.Single(body.LocalVariables);
        var handler = body.Instructions.SkipWhile(i => i != ((CilInstructionLabel)region.HandlerStart!).Instruction)
            .TakeWhile(i => i != ((CilInstructionLabel)region.HandlerEnd!).Instruction).ToArray();
        if (trying)
        {
            Assert.Equal(CilCode.Pop, handler[^2].OpCode.Code);
            handler = [.. handler[..^2], handler[^1]];
        }
        Assert.Equal([CilCode.Stloc, CilCode.Ldarg_0, CilCode.Ldc_I4, CilCode.Stfld, CilCode.Ldarg_0,
            CilCode.Ldflda, CilCode.Ldloc, CilCode.Call, CilCode.Leave], handler.Select(i => i.OpCode.Code));
        Assert.Same(local, handler[0].Operand);
        Assert.Equal(-2, handler[2].Operand);
        Assert.Same(state, handler[3].Operand);
        Assert.Same(builder, handler[5].Operand);
        Assert.Same(local, handler[6].Operand);
        Assert.Same(set, handler[7].Operand);
        Assert.Same(graph.BlockAt(imageBase + exit)!.Label, handler[8].Operand);

        if (mutation != "isinst") return;
        // Round-trip through the same CIL reader and settings that feed the
        // transform, including the catch variable created at the EH boundary.
        new AssemblyDefinition("Synthetic", new Version(1, 0)).Modules.Add(module);
        method.CilMethodBody = body;
        using var stream = new MemoryStream();
        module.Write(stream);
        stream.Position = 0;
        using var pe = new PEFile("Synthetic.dll", stream);
        var settings = DecompilerService.CreateSettings();
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"), settings);
        var owner = compilation.MainModule.TypeDefinitions.Single(t => t.Name == machine.Name);
        var tree = new CSharpDecompiler(compilation, settings).Decompile([owner.MetadataToken]);
        var guard = Assert.Single(tree.Descendants.OfType<TryCatchStatement>());
        var caught = Assert.Single(guard.CatchClauses);
        var call = Assert.Single(caught.Body.Descendants.OfType<InvocationExpression>());
        Assert.Equal("SetException", Assert.IsType<MemberReferenceExpression>(call.Target).MemberName);
        Assert.Equal(caught.VariableName, Assert.IsType<IdentifierExpression>(Assert.Single(call.Arguments)).Identifier);
        Assert.Contains("SetResult", guard.TryBlock.ToString());
    }
}
