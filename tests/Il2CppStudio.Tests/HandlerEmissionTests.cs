using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: the handler-emission plan for the proven
/// single-catch slice. Dispatch proof alone never licenses a catch
/// clause; the plan additionally requires one continuation, closed
/// protected ranges and a handler body of named parent-frame operations.
/// A call or conditional branch inside the handler (filter-shaped work)
/// declines instead of being swallowed or flattened. Generic shapes only.
/// </summary>
public sealed class HandlerEmissionTests
{
    private const ulong BaseVa = 0x180001000;
    private const ulong TypeInfoVa = 0x180100000;
    private const ulong TestHelperVa = 0x180002000;
    private const ulong RaiseVa = 0x180003000;

    private static List<Instruction> Funclet(bool handlerCall = false, bool handlerBranch = false, bool indexedStore = false)
    {
        var asm = new Assembler(64);
        var rethrow = asm.CreateLabel();
        var done = asm.CreateLabel();
        var skip = asm.CreateLabel();
        asm.mov(rbp, rdx);                              // parent frame
        asm.mov(rax, __qword_ptr[rbp + 0x20]);          // catch-object slot
        asm.mov(rdx, __qword_ptr[rax]);                 // exception klass
        asm.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, Register.RCX,
            new MemoryOperand(Register.RIP, (long)TypeInfoVa)));
        asm.call(TestHelperVa);
        asm.test(al, al);
        asm.je(rethrow);                                // no match: rethrow
        if (indexedStore)
        {
            asm.movsxd(rcx, __dword_ptr[rbp + 0x30]);   // counter slot
            asm.mov(__qword_ptr[rbp + rcx * 8 + 0x40], rax); // buffer element
        }
        asm.inc(__dword_ptr[rbp + 0x30]);               // handler body
        if (handlerCall) asm.call(TestHelperVa);
        if (handlerBranch)
        {
            asm.test(eax, eax);
            asm.je(skip);
            asm.Label(ref skip);
        }
        asm.mov(eax, 0x40);                             // continuation offset
        asm.jmp(done);
        asm.Label(ref rethrow);
        asm.mov(rcx, __qword_ptr[rbp + 0x20]);
        asm.AddInstruction(Instruction.Create(Code.Lea_r64_m, Register.RDX,
            new MemoryOperand(Register.RIP, 0x1000)));
        asm.call(RaiseVa);
        asm.nop();
        asm.Label(ref done);
        asm.add(rsp, 0x20);
        asm.pop(rbp);
        asm.ret();
        var stream = new MemoryStream();
        asm.Assemble(new StreamCodeWriter(stream), BaseVa);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(stream.ToArray()), BaseVa);
        var instructions = new List<Instruction>();
        while (decoder.IP < BaseVa + (ulong)stream.Length)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid) break;
            instructions.Add(ins);
        }
        return instructions;
    }

    private static X64ExceptionInfo Eh(int tryBlocks = 1) => new(
        MaxState: 0,
        TryBlocks: Enumerable.Range(0, tryBlocks).Select(_ => new X64TryBlock(
            TryLow: 0, TryHigh: 0, CatchHigh: 0,
            Catches: [new X64CatchClause(
                HandlerRva: 0x2000, CatchObjectDisplacement: 0x20,
                TypeDescriptorRva: 0x3000, Adjectives: 0,
                ContinuationRvas: [0x1040])])).ToList(),
        UnwindActions: [],
        IpStates: [new X64IpState(0x1010, 0), new X64IpState(0x1040, -1)]);

    private static HandlerEmissionPlan Analyze(List<Instruction> funclet, int tryBlocks = 1)
    {
        var eh = Eh(tryBlocks);
        return HandlerEmission.Analyze(
            eh, eh.TryBlocks[0], eh.TryBlocks[0].Catches[0], funclet,
            va => va == TypeInfoVa
                ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 7)
                : null,
            va => va == RaiseVa ? RuntimeHelperKind.Raise : RuntimeHelperKind.Unknown,
            imageBase: 0x180000000, methodRva: 0x1000, methodEndRva: 0x1100);
    }

    [Fact]
    public void ProvenSingleCatchWithParentSlotBodyPlans()
    {
        var plan = Analyze(Funclet());
        Assert.True(plan.IsProven, plan.DeclineReason);
        Assert.Equal(0x1040u, plan.ContinuationRva);
        Assert.Single(plan.ProtectedRanges);
        Assert.Contains(plan.Ops, op => op.Kind == "inc-slot" && op.Displacement == 0x30 && op.Size == 4);
        Assert.Contains(plan.Ops, op => op.Kind == "mov-reg-imm");
    }

    [Fact]
    public void IndexedParentSlotStoreIsNamedInPlan()
    {
        // The buffer element store is named exactly (index, scale, source)
        // so the emitter can decline on buffer identity with evidence,
        // rather than the plan dropping the handler body shape entirely.
        var plan = Analyze(Funclet(indexedStore: true));
        Assert.True(plan.IsProven, plan.DeclineReason);
        Assert.Contains(plan.Ops, op => op.Kind == "store-indexed-slot-reg"
            && op.Register == Register.RCX && op.Immediate == 8
            && op.SourceRegister == Register.RAX && op.Displacement == 0x40);
        Assert.Contains(plan.Ops, op => op.Kind == "inc-slot" && op.Displacement == 0x30);
    }

    [Fact]
    public void HandlerCallDeclinesInsteadOfSwallowingBody()
    {
        var plan = Analyze(Funclet(handlerCall: true));
        Assert.False(plan.IsProven);
        Assert.StartsWith("handler-call:", plan.DeclineReason);
    }

    [Fact]
    public void HandlerConditionalBranchDeclinesFilterNeverFlattens()
    {
        var plan = Analyze(Funclet(handlerBranch: true));
        Assert.False(plan.IsProven);
        Assert.Equal("handler-conditional-branch", plan.DeclineReason);
    }

    [Fact]
    public void SiblingTryBlocksDoNotBlockTheProvenClause()
    {
        // Other regions stay unemitted as they are today; they neither
        // flatten into this clause nor block its own proof.
        var plan = Analyze(Funclet(), tryBlocks: 2);
        Assert.True(plan.IsProven, plan.DeclineReason);
    }

    // Continuation value-slot routing: the try path leaves its result on
    // the stack at the continuation (a leave cannot carry it), the catch
    // path proves the same slot's value in a register. Routing stores
    // both through a fresh local and loads it at the continuation.
    private static bool TryEmitSynthetic(bool unknownProducer, out CilMethodBody body)
    {
        const ulong imageBase = 0x180000000;
        // entry nop; protected mov eax,7 / jmp continuation; continuation ret.
        byte[] code = [0x90, 0xB8, 0x07, 0x00, 0x00, 0x00, 0xEB, 0x09,
            0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0x90, 0xC3];
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase + 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + 0x1000 + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var image = new TestImage(imageBase);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var graph = new BlockGraph(instructions, registration,
            extraLeaderVas: [imageBase + 0x1001, imageBase + 0x1008, imageBase + 0x1010]);
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module,
            StubAssemblyBuilder.CreateIntrinsics(module));
        var returnLocal = new CilLocalVariable(corlib.Int32);
        body.LocalVariables.Add(returnLocal);
        var bodyLocal = body;
        CilLocalVariable NewLocal(TypeSignature type)
        {
            var local = new CilLocalVariable(type);
            bodyLocal.LocalVariables.Add(local);
            return local;
        }
        var entry = graph.BlockAt(imageBase + 0x1000)!;
        var protectedBlock = graph.BlockAt(imageBase + 0x1001)!;
        var continuation = graph.BlockAt(imageBase + 0x1010)!;
        continuation.LiveIn.Add(Register.RAX);
        var emitted = new List<NativeBlock> { entry, protectedBlock, continuation };
        var ranges = new Dictionary<NativeBlock, (int, int)>();
        foreach (var block in emitted)
        {
            var start = body.Instructions.Count;
            block.Label.Instruction = body.Instructions.Add(CilOpCodes.Nop);
            if (block == protectedBlock)
            {
                if (unknownProducer)
                {
                    body.Instructions.Add(CilOpCodes.Ldc_I4, 1);
                    body.Instructions.Add(CilOpCodes.Ldc_I4, 2);
                    body.Instructions.Add(CilOpCodes.Add);
                }
                else
                {
                    body.Instructions.Add(CilOpCodes.Ldc_I4, 7);
                }
                body.Instructions.Add(CilOpCodes.Br, continuation.Label);
            }
            else if (block == continuation)
            {
                body.Instructions.Add(CilOpCodes.Ret);
            }
            ranges[block] = (start, body.Instructions.Count);
        }
        var snapshots = new Dictionary<NativeBlock, BlockEntrySnapshot>
        {
            [protectedBlock] = new(0, new Dictionary<long, Expr>(),
                new Dictionary<Register, Expr?>()),
            [continuation] = new(0, new Dictionary<long, Expr>(),
                new Dictionary<Register, Expr?> { [Register.RAX] = new LocalExpr(returnLocal) }),
        };
        var plan = new HandlerEmissionPlan("none",
            [new HandlerOp("mov-reg-imm", 0, 8, 0, Register.RAX, Register.None)],
            [(0x1001, 0x1008)], 0x1010, null, "mov-rdx", 0);
        var clause = new X64CatchClause(0x2000, 0x20, 0x3000, 0, [0x1010]);
        return HandlerRegionEmitter.TryEmit(ctx, body, graph, plan, clause,
            corlib.Object, imageBase, emitted, ranges, snapshots,
            new HashSet<NativeBlock>(), NewLocal, corlib.Int32);
    }

    [Fact]
    public void ContinuationStackValueRoutesThroughLocal()
    {
        Assert.True(TryEmitSynthetic(unknownProducer: false, out var body));
        Assert.Single(body.ExceptionHandlers);
        var codes = body.Instructions.Select(i => i.OpCode.Code).ToList();
        // try: ldc 7, stloc routing, leave; handler: pop, store return
        // local, store routing local, leave; continuation: ldloc, ret.
        Assert.Contains(CilCode.Leave, codes);
        Assert.Equal(3, codes.Count(c => c == CilCode.Stloc));
        Assert.Equal(CilCode.Ldloc, codes[^3]);
        Assert.Equal(CilCode.Ret, codes[^1]);
    }

    [Fact]
    public void ContinuationRoutingDeclinesUnknownProducer()
    {
        Assert.False(TryEmitSynthetic(unknownProducer: true, out var body));
        Assert.Empty(body.ExceptionHandlers);
    }

    // Two disjoint proven clauses in one method emit sequentially in a
    // single rebuild; neither blocks the other.
    [Fact]
    public void TwoDisjointClausesEmitSequentially()
    {
        const ulong imageBase = 0x180000000;
        // entry; protA; contA; protB; contB(ret): one nop per block.
        byte[] code = [0x90, 0x90, 0x90, 0x90, 0xC3];
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase + 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + 0x1000 + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var image = new TestImage(imageBase);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var graph = new BlockGraph(instructions, registration,
            extraLeaderVas:
            [
                imageBase + 0x1001, imageBase + 0x1002,
                imageBase + 0x1003, imageBase + 0x1004,
            ]);
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module,
            StubAssemblyBuilder.CreateIntrinsics(module));
        CilLocalVariable NewLocal(TypeSignature type)
        {
            var local = new CilLocalVariable(type);
            body.LocalVariables.Add(local);
            return local;
        }
        var emitted = Enumerable.Range(0, 5)
            .Select(i => graph.BlockAt(imageBase + 0x1000 + (ulong)i)!)
            .ToList();
        var ranges = new Dictionary<NativeBlock, (int, int)>();
        foreach (var block in emitted)
        {
            var start = body.Instructions.Count;
            block.Label.Instruction = body.Instructions.Add(CilOpCodes.Nop);
            if (block == emitted[^1]) body.Instructions.Add(CilOpCodes.Ret);
            ranges[block] = (start, body.Instructions.Count);
        }
        foreach (var block in emitted) block.LiveIn.Clear();
        var snapshots = emitted.ToDictionary(
            block => block,
            _ => new BlockEntrySnapshot(0, new Dictionary<long, Expr>(),
                new Dictionary<Register, Expr?>()));
        HandlerRegionInput Input(uint start, uint end, uint continuation) => new(
            new HandlerEmissionPlan("none",
                [new HandlerOp("mov-reg-imm", 0, 8, 0, Register.RAX, Register.None)],
                [(start, end)], continuation, null, "mov-rdx", 0),
            new X64CatchClause(0x2000, 0x20, 0x3000, 0, [continuation]),
            corlib.Object);
        var emittedOk = HandlerRegionEmitter.TryEmitRegions(
            ctx, body, graph,
            [Input(0x1001, 0x1002, 0x1002), Input(0x1003, 0x1004, 0x1004)],
            imageBase, emitted, ranges, snapshots,
            new HashSet<NativeBlock>(), NewLocal, corlib.Void);
        Assert.True(emittedOk);
        Assert.Equal(2, body.ExceptionHandlers.Count);
    }

    // A predecessor branching to the region anchor from outside enters
    // through a trampoline nop immediately before the try; its own work
    // stays outside the catch and the try is entered by fallthrough.
    [Fact]
    public void BranchToAnchorEntersThroughTrampoline()
    {
        const ulong imageBase = 0x180000000;
        // entry: je anchor; skip: jmp cont; anchor: nop; cont: ret.
        byte[] code = [0x74, 0x02, 0xEB, 0x01, 0x90, 0xC3];
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase + 0x1000);
        var instructions = new List<Instruction>();
        while (decoder.IP < imageBase + 0x1000 + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            instructions.Add(ins);
        }
        using var image = new TestImage(imageBase);
        var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
        var graph = new BlockGraph(instructions, registration,
            extraLeaderVas: [imageBase + 0x1002, imageBase + 0x1004, imageBase + 0x1005]);
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module,
            StubAssemblyBuilder.CreateIntrinsics(module));
        CilLocalVariable NewLocal(TypeSignature type)
        {
            var local = new CilLocalVariable(type);
            body.LocalVariables.Add(local);
            return local;
        }
        var entry = graph.BlockAt(imageBase + 0x1000)!;
        var skip = graph.BlockAt(imageBase + 0x1002)!;
        var anchor = graph.BlockAt(imageBase + 0x1004)!;
        var continuation = graph.BlockAt(imageBase + 0x1005)!;
        var emitted = new List<NativeBlock> { entry, skip, anchor, continuation };
        var ranges = new Dictionary<NativeBlock, (int, int)>();
        foreach (var block in emitted)
        {
            var start = body.Instructions.Count;
            block.Label.Instruction = body.Instructions.Add(CilOpCodes.Nop);
            if (block == entry)
            {
                body.Instructions.Add(CilOpCodes.Ldc_I4, 1);
                body.Instructions.Add(CilOpCodes.Brtrue, anchor.Label);
            }
            else if (block == skip)
            {
                body.Instructions.Add(CilOpCodes.Br, continuation.Label);
            }
            else if (block == continuation)
            {
                body.Instructions.Add(CilOpCodes.Ret);
            }
            ranges[block] = (start, body.Instructions.Count);
        }
        foreach (var block in emitted) block.LiveIn.Clear();
        var snapshots = emitted.ToDictionary(
            block => block,
            _ => new BlockEntrySnapshot(0, new Dictionary<long, Expr>(),
                new Dictionary<Register, Expr?>()));
        var plan = new HandlerEmissionPlan("none",
            [new HandlerOp("mov-reg-imm", 0, 8, 0, Register.RAX, Register.None)],
            [(0x1004, 0x1005)], 0x1005, null, "mov-rdx", 0);
        var clause = new X64CatchClause(0x2000, 0x20, 0x3000, 0, [0x1005]);
        var emittedOk = HandlerRegionEmitter.TryEmit(
            ctx, body, graph, plan, clause, corlib.Object, imageBase,
            emitted, ranges, snapshots, new HashSet<NativeBlock>(),
            NewLocal, corlib.Void);
        Assert.True(emittedOk);
        var handler = Assert.Single(body.ExceptionHandlers);
        var tryStart = ((CilInstructionLabel)handler.TryStart!).Instruction!;
        var tryIndex = body.Instructions
            .Select((ins, index) => (ins, index))
            .First(pair => ReferenceEquals(pair.ins, tryStart)).index;
        Assert.True(tryIndex > 0);
        var trampoline = body.Instructions[tryIndex - 1];
        Assert.Equal(CilCode.Nop, trampoline.OpCode.Code);
        var branch = body.Instructions.First(
            i => i.OpCode.Code == CilCode.Brtrue);
        Assert.Same(trampoline,
            ((CilInstructionLabel)branch.Operand!).Instruction);
    }

    // Pre-lift viability on the natural graph: a clause whose ranges
    // straddle natural blocks is viable and needs leaders; an indexed
    // parent-slot store declines on buffer identity before any splitting;
    // entry into the middle of a range from a predecessor containing a
    // call is not viable, so leaders never perturb its lifting.
    [Fact]
    public void ViabilityAssessesClausesOnNaturalGraph()
    {
        const ulong imageBase = 0x180000000;
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        HandlerRegionInput Input(HandlerOp op, uint start, uint end, uint cont) => new(
            new HandlerEmissionPlan("none", [op], [(start, end)], cont, null, "mov-rdx", 0),
            new X64CatchClause(0x2000, 0x20, 0x3000, 0, [cont]),
            corlib.Object);
        BlockGraph Graph(byte[] code)
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), imageBase + 0x1000);
            var instructions = new List<Instruction>();
            while (decoder.IP < imageBase + 0x1000 + (ulong)code.Length)
            {
                decoder.Decode(out var ins);
                instructions.Add(ins);
            }
            var image = new TestImage(imageBase);
            var registration = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(instructions, registration);
        }

        var inc = new HandlerOp("inc-slot", 0x30, 4, 0, Register.None, Register.None);
        var straddling = HandlerRegionEmitter.AssessViability(
            Graph([0x90, 0x90, 0x90, 0xC3]),
            [Input(inc, 0x1001, 0x1003, 0x1003)], imageBase);
        Assert.True(straddling[0].Viable, straddling[0].Reason);
        Assert.True(straddling[0].NeedsLeaders);

        var indexed = new HandlerOp("store-indexed-slot-reg", 0x40, 8, 8,
            Register.RCX, Register.RAX);
        var indexedResult = HandlerRegionEmitter.AssessViability(
            Graph([0x90, 0x90, 0x90, 0xC3]),
            [Input(indexed, 0x1001, 0x1003, 0x1003)], imageBase);
        Assert.False(indexedResult[0].Viable);
        Assert.Equal("indexed-slot-buffer-identity", indexedResult[0].Reason);

        // call next; je mid-range; nop; nop; nop(mid); nop; ret.
        var throwing = HandlerRegionEmitter.AssessViability(
            Graph([0xE8, 0x00, 0x00, 0x00, 0x00, 0x74, 0x02,
                0x90, 0x90, 0x90, 0x90, 0xC3]),
            [Input(inc, 0x1007, 0x100B, 0x100B)], imageBase);
        Assert.False(throwing[0].Viable);
        Assert.Equal("entry-mid-range-throwing", throwing[0].Reason);
    }

    private sealed class TestImage(ulong imageBase) : IBinaryImage
    {
        public string Path => "synthetic.bin";
        public BinaryFormat Format => BinaryFormat.PE;
        public CpuArchitecture Architecture => CpuArchitecture.X64;
        public bool Is64Bit => true;
        public ulong ImageBase => imageBase;
        public IReadOnlyList<BinarySection> Sections => [];
        public ReadOnlyMemory<byte> Data => ReadOnlyMemory<byte>.Empty;
        public bool TryRvaToFileOffset(ulong rva, out long fileOffset) { fileOffset = 0; return false; }
        public bool TryFileOffsetToRva(long fileOffset, out ulong rva) { rva = 0; return false; }
        public void Dispose() { }
    }
}
