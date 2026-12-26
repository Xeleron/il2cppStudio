using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Cover for the x64 lift rules that make a spilled argument resolvable at a join: the callee-save prologue/epilogue
/// classifier, the entry-frame home-slot carry-over, and its iterator carve-out. These are export-verified through the
/// export, but the rules themselves are invisible to the transform tests, so each is pinned here.
/// </summary>
public sealed class LifterStateTests
{
    private static (RegisterTracker Regs, ArgExpr Arg, ArgExpr OtherArg) NewTracker()
    {
        var module = new ModuleDefinition("LifterState", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var type = new TypeDefinition("Fixture", "Sample", TypeAttributes.Public, corlib.Object.Type);
        var method = new MethodDefinition("Read",
            MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
            MethodSignature.CreateStatic(corlib.Void, 0, [corlib.Object, corlib.Int32]));
        method.ParameterDefinitions.Add(new ParameterDefinition(1, "this", 0));
        method.ParameterDefinitions.Add(new ParameterDefinition(2, "count", 0));
        type.Methods.Add(method);
        module.TopLevelTypes.Add(type);
        var regs = new RegisterTracker(new CilMethodBody(), corlib);
        return (regs, new ArgExpr(method.Parameters[0], corlib.Object), new ArgExpr(method.Parameters[1], corlib.Int32));
    }

    private static NativeBlock NewBlock() => new() { Start = 0, End = 1, Va = 0x1000 };

    /// <summary>Decodes one instruction from raw bytes so the classifier is fed real Iced state.</summary>
    private static Instruction Decode(params byte[] code)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        var instruction = new Instruction();
        decoder.Decode(out instruction);
        return instruction;
    }

    [Fact]
    public void PrologueSaveAndEpilogueRestore_AreRecognised()
    {
        // mov [rsp+8], rbx
        Assert.True(CalleeSaveElision.TryMatch(Decode(0x48, 0x89, 0x5C, 0x24, 0x08), out var saved, out var isStore));
        Assert.Equal(Register.RBX, saved);
        Assert.True(isStore);

        // mov rbx, [rsp+70h]  — the epilogue load, 0x68 below the entry RSP once the frame is accounted for
        Assert.True(CalleeSaveElision.TryMatch(Decode(0x48, 0x8B, 0x5C, 0x24, 0x70), out var restored, out isStore));
        Assert.Equal(Register.RBX, restored);
        Assert.False(isStore);
    }

    [Fact]
    public void PrologueClassifier_RejectsWhatIsNotARegisterSave()
    {
        // mov [rsp+10h], eax — a 4-byte temporary spill, not a callee-saved register
        Assert.False(CalleeSaveElision.TryMatch(Decode(0x89, 0x44, 0x24, 0x10), out _, out _));

        // mov [rax+rcx+8], rbx — indexed, so not a simple frame slot
        Assert.False(CalleeSaveElision.TryMatch(Decode(0x48, 0x89, 0x5C, 0x08, 0x08), out _, out _));

        // add rsp, 8 — a frame adjustment, not a move
        Assert.False(CalleeSaveElision.TryMatch(Decode(0x48, 0x83, 0xC4, 0x08), out _, out _));
    }

    [Fact]
    public void SaveSlot_IsTheEntryFrameShadowSpaceOnly()
    {
        Assert.True(CalleeSaveElision.IsSaveSlot(0x8));
        Assert.True(CalleeSaveElision.IsSaveSlot(0x20));
        Assert.True(CalleeSaveElision.IsSaveSlot(0x27));
        // Incoming stack arguments start here, so they are values, not saves.
        Assert.False(CalleeSaveElision.IsSaveSlot(0x28));
        Assert.False(CalleeSaveElision.IsSaveSlot(0x7));
        // Frame-local slots are path dependent.
        Assert.False(CalleeSaveElision.IsSaveSlot(-0x8));
    }

    [Fact]
    public void CalleeSaveRegistry_IsScopedBySlotAndRegister()
    {
        var (regs, _, _) = NewTracker();
        regs.NoteCalleeSave(0x8, Register.RBX);

        Assert.True(regs.IsCalleeSaveRestore(0x8, Register.RBX));
        // A sub-register names the same save.
        Assert.True(regs.IsCalleeSaveRestore(0x8, Register.EBX));
        Assert.False(regs.IsCalleeSaveRestore(0x10, Register.RBX));
        Assert.False(regs.IsCalleeSaveRestore(0x8, Register.RSI));
    }

    [Fact]
    public void SpilledArguments_SurviveAJoinWithoutPredecessorRecord()
    {
        var (regs, thisArg, countArg) = NewTracker();
        regs.SetSlot(0x8, thisArg);
        regs.SetSlot(0x10, countArg);

        // Reached without a predecessor record: a jump-table target or a shared epilogue.
        regs.EnterBlock(NewBlock(), isEntry: false);

        Assert.Same(thisArg, regs.GetSlot(0x8));
        Assert.Same(countArg, regs.GetSlot(0x10));
    }

    [Fact]
    public void TemporariesAndFrameLocals_AreDroppedAtTheSameJoin()
    {
        var (regs, thisArg, _) = NewTracker();
        regs.SetSlot(0x8, thisArg);
        regs.SetSlot(-0x8, thisArg);                       // frame-local slot, path dependent
        regs.SetSlot(0x18, new ConstExpr(0x2A, ValueKind.I4)); // scratch use of the home area

        regs.EnterBlock(NewBlock(), isEntry: false);

        Assert.Same(thisArg, regs.GetSlot(0x8));
        Assert.Null(regs.GetSlot(-0x8));
        Assert.Null(regs.GetSlot(0x18));
    }

    [Fact]
    public void IteratorMoveNext_KeepsNoHomeSlots()
    {
        var (regs, thisArg, _) = NewTracker();
        regs.KeepHomeSlotsEnabled = false;
        regs.SetSlot(0x8, thisArg);

        regs.EnterBlock(NewBlock(), isEntry: false);

        // The coroutine pass rebuilds these bodies from their dispatch shape; a resolved `this` there breaks it.
        Assert.Null(regs.GetSlot(0x8));
    }

    [Fact]
    public void ReferenceSlotValues_AreUnifiedByPhiAtJoin()
    {
        // A reference slot assigned on one predecessor (allocation) and null on the other must
        // survive the join as a phi local instead of being dropped to a default read.
        var (regs, listLocal, join) = PhiScenario();

        var phi = Assert.IsType<LocalExpr>(regs.GetSlot(24));

        Assert.NotSame(listLocal, phi.Local);
        Assert.True(SignatureComparer.Default.Equals(phi.Local.VariableType, listLocal.VariableType));
    }

    [Fact]
    public void ReferenceSlotValues_StayDroppedInIteratorBodies()
    {
        // Same join inside an iterator MoveNext: the carve-out keeps the lifted shape untouched.
        var (regs, _, _) = PhiScenario(keepHomeSlots: false);

        Assert.Null(regs.GetSlot(24));
    }

    [Fact]
    public void MutableStackSlotReuse_RequiresTypeIdentityAcrossPaths()
    {
        var module = new ModuleDefinition("SlotIdentity", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var regs = new RegisterTracker(new CilMethodBody(), module.CorLibTypeFactory);
        var slots = new StructSlotTable(regs);
        var originalAssembly = new AssemblyReference("Storage", new Version(1, 0));
        var otherAssembly = new AssemblyReference("OtherStorage", new Version(1, 0));
        TypeSignature Payload(AssemblyReference scope) =>
            new TypeReference(module, scope, "Widget", "Payload").ToTypeSignature(isValueType: true);

        var original = slots.GetOrCreate(-16, Payload(originalAssembly), 8, isMutableLvalue: true);
        slots.EnterBlock(NewBlock(), isEntry: false);
        Assert.NotSame(original, slots.GetOrCreate(-16, Payload(otherAssembly), 8, isMutableLvalue: true));
        slots.EnterBlock(NewBlock(), isEntry: false);
        Assert.Same(original, slots.GetOrCreate(-16, Payload(originalAssembly), 8, isMutableLvalue: true));
    }

    [Theory]
    [InlineData(true, false, true)]
    [InlineData(false, false, false)]
    [InlineData(true, true, false)]
    public void DeferredMethodInfoRequiresEveryExitToPreserveTheEntryValue(bool restored, bool inlined, bool valid)
    {
        var (regs, _, _) = NewTracker();
        regs.AllowDeferredJoins = true;
        var (ctx, _) = NewEmitContext(out _);
        var entry = NewBlock();
        var join = NewBlock();
        var backedge = NewBlock();
        join.Predecessors.AddRange([entry, backedge]);
        join.Successors.Add(backedge);
        backedge.Predecessors.Add(join);
        entry.LiveOut.Add(Register.R13);
        join.LiveIn.Add(Register.R13);
        backedge.LiveOut.Add(Register.R13);
        backedge.Def.Add(Register.R13);
        var methodInfo = new MarkerExpr(MarkerKind.MethodInfo, 1, "entry") { IsEntryMethodInfo = true };

        regs.Set(Register.R13, methodInfo);
        regs.SetSlot(16, methodInfo);
        regs.SpillLiveOut(ctx, entry);
        regs.EnterBlock(join, isEntry: false);

        Assert.Same(methodInfo, regs.Get(Register.R13));
        Assert.Same(methodInfo, regs.GetSlot(16));
        regs.SpillLiveOut(ctx, join);
        regs.EnterBlock(backedge, isEntry: false);
        if (restored)
            regs.Set(Register.R13, regs.GetSlot(16)!);
        else
        {
            regs.Set(Register.R13, new ConstExpr(0, ValueKind.I8));
            regs.ClearSlot(16);
        }
        if (inlined) regs.NoteInlineEdge(NewBlock(), backedge);
        regs.SpillLiveOut(ctx, backedge);

        var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
        Assert.Equal(valid, regs.ValidateDeferredJoins(rejected: rejected));
        Assert.Equal(!valid, rejected.Contains(new(join.Va, Register.R13)));
        Assert.Equal(!restored, rejected.Contains(new(join.Va, Register.None, 16)));
    }

    [Theory]
    [InlineData(false, false, true)]
    [InlineData(true, false, false)]
    [InlineData(false, true, false)]
    public void NonEntryMarkerSurvivesUnliftedJoinOnlyWhenEveryKnownExitAgrees(bool unliftedDefines, bool disagree, bool keeps)
    {
        var (regs, _, _) = NewTracker();
        var (ctx, _) = NewEmitContext(out _);
        var start = new NativeBlock { Start = 0, End = 1, Va = 0x1100 };
        var exited = new NativeBlock { Start = 0, End = 1, Va = 0x1200 };
        var otherExited = new NativeBlock { Start = 0, End = 1, Va = 0x1300 };
        var unlifted = new NativeBlock { Start = 0, End = 1, Va = 0x1400 };
        var join = new NativeBlock { Start = 0, End = 1, Va = 0x1500 };
        start.Successors.Add(exited);
        exited.Predecessors.Add(start);
        exited.Successors.Add(join);
        join.Predecessors.Add(exited);
        if (disagree)
        {
            start.Successors.Add(otherExited);
            otherExited.Predecessors.Add(start);
            otherExited.Successors.Add(join);
            join.Predecessors.Add(otherExited);
        }
        start.Successors.Add(unlifted);
        unlifted.Predecessors.Add(start);
        unlifted.Successors.Add(join);
        join.Predecessors.Add(unlifted);
        if (unliftedDefines) unlifted.Def.Add(Register.R13);
        join.LiveIn.Add(Register.R13);
        var marker = new MarkerExpr(MarkerKind.StaticFields, 0, "Entry StaticFields");
        start.LiveOut.Add(Register.R13);
        regs.Set(Register.R13, marker);
        regs.SpillLiveOut(ctx, start);

        exited.LiveIn.Add(Register.R13);
        exited.LiveOut.Add(Register.R13);
        regs.EnterBlock(exited, isEntry: false);
        Assert.Same(marker, regs.Get(Register.R13));
        regs.SpillLiveOut(ctx, exited);

        if (disagree)
        {
            otherExited.LiveIn.Add(Register.R13);
            otherExited.LiveOut.Add(Register.R13);
            regs.EnterBlock(otherExited, isEntry: false);
            regs.Set(Register.R13, new MarkerExpr(MarkerKind.StaticFields, 1, "Other StaticFields"));
            regs.SpillLiveOut(ctx, otherExited);
        }

        regs.EnterBlock(join, isEntry: false);
        if (keeps) Assert.Same(marker, regs.Get(Register.R13));
        else Assert.IsNotType<MarkerExpr>(regs.Get(Register.R13));
    }

    [Fact]
    public void UnliftedDefinitionProofRestoresMarkerWhenItMatches()
    {
        var (regs, _, _) = NewTracker();
        var (ctx, _) = NewEmitContext(out _);
        var start = new NativeBlock { Start = 0, End = 1, Va = 0x1100 };
        var exited = new NativeBlock { Start = 0, End = 1, Va = 0x1200 };
        var unlifted = new NativeBlock { Start = 0, End = 1, Va = 0x1400 };
        var join = new NativeBlock { Start = 0, End = 1, Va = 0x1500 };
        start.Successors.AddRange([exited, unlifted]);
        exited.Predecessors.Add(start);
        unlifted.Predecessors.Add(start);
        exited.Successors.Add(join);
        unlifted.Successors.Add(join);
        join.Predecessors.AddRange([exited, unlifted]);
        unlifted.Def.Add(Register.R13);
        join.LiveIn.Add(Register.R13);
        var marker = new MarkerExpr(MarkerKind.StaticFields, 0, "Entry StaticFields");
        start.LiveOut.Add(Register.R13);
        regs.Set(Register.R13, marker);
        regs.SpillLiveOut(ctx, start);
        exited.LiveIn.Add(Register.R13);
        exited.LiveOut.Add(Register.R13);
        regs.EnterBlock(exited, isEntry: false);
        regs.SpillLiveOut(ctx, exited);
        regs.UnliftedDefinitionMatches = (block, register, first) =>
            block == unlifted && register == Register.R13 && ReferenceEquals(first, marker);
        regs.EnterBlock(join, isEntry: false);
        Assert.Same(marker, regs.Get(Register.R13));
    }

    [Fact]
    public void ExcludingOneDeferredJoinRetainsIndependentEntrySlot()
    {
        ArgumentLocations.Abi = NativeAbi.Win64;
        var (ctx, _) = NewEmitContext(out var module);
        var entry = NewBlock();
        var join = NewBlock();
        var backedge = NewBlock();
        join.Predecessors.AddRange([entry, backedge]);
        join.Successors.Add(backedge);
        var regs = new RegisterTracker(new CilMethodBody(), module.CorLibTypeFactory)
        {
            AllowDeferredJoins = true,
            ExcludedDeferredJoins = new HashSet<RegisterTracker.DeferredJoinSite> { new(join.Va, Register.None, 16) },
        };
        var methodInfo = new MarkerExpr(MarkerKind.MethodInfo, 1, "entry") { IsEntryMethodInfo = true };
        regs.SetSlot(16, methodInfo);
        regs.SetSlot(24, methodInfo);
        regs.SpillLiveOut(ctx, entry);
        regs.EnterBlock(join, isEntry: false);

        Assert.Null(regs.GetSlot(16));
        Assert.Same(methodInfo, regs.GetSlot(24));
    }

    private static (RegisterTracker Regs, CilLocalVariable ListLocal, NativeBlock Join) PhiScenario(bool keepHomeSlots = true)
    {
        var module = new ModuleDefinition("Phi", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var listRef = new TypeReference(module, corlib.CorLibScope, "System.Collections.Generic", "List`1");
        var listType = new GenericInstanceTypeSignature(listRef, false, new TypeSignature[] { corlib.Int32 });
        var regs = new RegisterTracker(new CilMethodBody(), corlib) { KeepHomeSlotsEnabled = keepHomeSlots };
        var listLocal = regs.NewLocal(listType);

        var predA = NewBlock();
        var predB = NewBlock();
        var join = NewBlock();
        predA.Successors.Add(join);
        predB.Successors.Add(join);
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.SetSlot(24, new LocalExpr(listLocal));
        var (ctxA, _) = NewEmitContext(out _);
        regs.SpillLiveOut(ctxA, predA);

        regs.SetSlot(24, new ConstExpr(0, ValueKind.I4));
        var (ctxB, _) = NewEmitContext(out _);
        regs.SpillLiveOut(ctxB, predB);

        regs.EnterBlock(join, isEntry: false);
        return (regs, listLocal, join);
    }

    /// <summary>An emit context over a bare module; only the methods the conversion paths name are fabricated.</summary>
    private static (EmitContext Ctx, CilInstructionCollection Il) NewEmitContext(out ModuleDefinition module)
    {
        module = new ModuleDefinition("EmitAs", KnownCorLibs.SystemRuntime_v8_0_0_0);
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
        return (new EmitContext(il, module, intrinsics), il);
    }

    [Fact]
    public void FloatZeroToAReferenceTargetEmitsLdnull()
    {
        // Native code zeroes a reference-sized slot through XMM (`xorps` + `movsd`), so the value arrives as a
        // float zero; a reference field must read as null, not `Reinterpret<…>(0f)`.
        var (ctx, il) = NewEmitContext(out var module);

        Expr.EmitAs(ctx, new FloatExpr(0, true), module.CorLibTypeFactory.String);

        Assert.Single(il);
        Assert.Equal(CilCode.Ldnull, il[0].OpCode.Code);
    }

    [Fact]
    public void NegativeFloatZeroToAReferenceTargetKeepsTheReinterpret()
    {
        // -0f compares equal to 0f but its sign bit is set: those bits are not a null pointer.
        var (ctx, il) = NewEmitContext(out var module);

        Expr.EmitAs(ctx, new FloatExpr(-0.0, true), module.CorLibTypeFactory.String);

        Assert.Contains(il, i => i.OpCode.Code == CilCode.Call);
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Ldnull);
    }

    [Fact]
    public void UnresolvedLocalAddressesAreNamedByVariableIndex()
    {
        // `*(LocalExpr + 0x8)` named nothing; the address form carries the variable index so the same local
        // reads the same way at every site of a method.
        var (_, _) = NewEmitContext(out var module);
        var body = new CilMethodBody();
        var first = new CilLocalVariable(module.CorLibTypeFactory.String);
        body.LocalVariables.Add(first);
        var second = new CilLocalVariable(module.CorLibTypeFactory.Int32);
        body.LocalVariables.Add(second);

        Assert.Equal("V_0", new LocalExpr(first).DescribeAddress());
        Assert.Equal("V_1", new LocalExpr(second).DescribeAddress());
        var binary = new BinaryExpr(CilOpCodes.Add, new LocalExpr(first), new ConstExpr(8, ValueKind.I8), ValueKind.I8);
        Assert.Equal("(add V_0, 0x8)", binary.DescribeAddress());
    }

    [Fact]
    public void StackSlotStore_SnapshotsScalarReferencingRegisterSpillLocal()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var slots = new StructSlotTable(regs);
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var writer = new OperandWriter(regs, slots, mem);
        var spill = regs.SpillLocalFor(Iced.Intel.Register.RSI, module.CorLibTypeFactory.Int32);
        var conv = new ConvExpr(new LocalExpr(spill), module.CorLibTypeFactory.Int64);

        var mov = Iced.Intel.Instruction.Create(
            Iced.Intel.Code.Mov_rm64_r64,
            new Iced.Intel.MemoryOperand(Iced.Intel.Register.RSP, 0x70),
            Iced.Intel.Register.R15);
        writer.Write(ctx, mov, conv);

        var slotVal = Assert.IsType<LocalExpr>(regs.GetSlot(0x70));
        Assert.NotSame(spill, slotVal.Local);
        Assert.Equal(CilCode.Stloc, il[^1].OpCode.Code);
        Assert.Same(slotVal.Local, il[^1].Operand);
        Assert.Contains(il, i => i.OpCode.Code == CilCode.Ldloc && ReferenceEquals(i.Operand, spill));
    }

    [Fact]
    public void StackSlotStore_LeavesNonSpillLocalWithoutSnapshotCopy()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var slots = new StructSlotTable(regs);
        var mem = new MemoryResolver(null!, null!, null!, null!, null!, module, [], pointerSize: 8);
        var writer = new OperandWriter(regs, slots, mem);
        var nonSpill = regs.NewLocal(module.CorLibTypeFactory.Int64);

        var mov = Iced.Intel.Instruction.Create(
            Iced.Intel.Code.Mov_rm64_r64,
            new Iced.Intel.MemoryOperand(Iced.Intel.Register.RSP, 0x70),
            Iced.Intel.Register.R15);
        writer.Write(ctx, mov, new LocalExpr(nonSpill));

        var slotVal = Assert.IsType<LocalExpr>(regs.GetSlot(0x70));
        Assert.Same(nonSpill, slotVal.Local);
        Assert.Empty(il);
    }

    [Fact]
    public void UnreachablePredecessor_DoesNotPoisonReachableFrameSlot()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var livePred = new NativeBlock { Va = 0x1000, IsEntryReachable = true };
        var deadPred = new NativeBlock { Va = 0x1010, IsEntryReachable = false };
        var join = new NativeBlock { Va = 0x1020, IsEntryReachable = true };
        join.Predecessors.Add(livePred);
        join.Predecessors.Add(deadPred);

        regs.EnterBlock(livePred, isEntry: true);
        regs.SetSlot(0x58, new StackAddrPlaceholder(0x48), 8);
        regs.SpillLiveOut(ctx, livePred);

        regs.EnterBlock(deadPred, isEntry: false);
        regs.SpillLiveOut(ctx, deadPred);

        regs.EnterBlock(join, isEntry: false);
        var kept = Assert.IsType<StackAddrPlaceholder>(regs.GetSlot(0x58));
        Assert.Equal(0x48, kept.Key);
    }

    [Fact]
    public void ReachableEmptyPredecessor_DropsFrameSlotAtJoin()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var predA = new NativeBlock { Va = 0x1000, IsEntryReachable = true };
        var predB = new NativeBlock { Va = 0x1010, IsEntryReachable = true };
        var join = new NativeBlock { Va = 0x1020, IsEntryReachable = true };
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.EnterBlock(predA, isEntry: true);
        regs.SetSlot(0x58, new StackAddrPlaceholder(0x48), 8);
        regs.SpillLiveOut(ctx, predA);

        regs.EnterBlock(predB, isEntry: false);
        regs.SpillLiveOut(ctx, predB);

        regs.EnterBlock(join, isEntry: false);
        Assert.Null(regs.GetSlot(0x58));
    }

    [Fact]
    public void PendingNewObj_MergesAcrossSharedTail()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var typeDef = new TypeDefinition("Test", "Node", TypeAttributes.Public | TypeAttributes.Class, module.CorLibTypeFactory.Object.ToTypeDefOrRef());
        var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        typeDef.Methods.Add(ctor);
        module.TopLevelTypes.Add(typeDef);
        var sig = typeDef.ToTypeSignature();

        var predA = new NativeBlock { Va = 0x1000 };
        var predB = new NativeBlock { Va = 0x1010 };
        var join = new NativeBlock { Va = 0x1020 };
        predA.LiveOut.Add(Iced.Intel.Register.R13);
        predB.LiveOut.Add(Iced.Intel.Register.R13);
        join.LiveIn.Add(Iced.Intel.Register.R13);
        predA.Successors.Add(join);
        predB.Successors.Add(join);
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.EnterBlock(predA, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new NewObjExpr(sig, typeDef, regs));
        regs.SpillLiveOut(ctx, predA);

        regs.EnterBlock(predB, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new NewObjExpr(sig, typeDef, regs));
        regs.SpillLiveOut(ctx, predB);

        Assert.Empty(il);
        regs.EnterBlock(join, isEntry: false);
        var merged = Assert.IsType<NewObjExpr>(regs.Get(Iced.Intel.Register.R13));
        Assert.False(merged.IsMaterialized);
        Assert.Empty(il);
    }

    [Fact]
    public void PendingNewObj_MixedWithNullMaterializesAtPredecessorExit()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var typeDef = new TypeDefinition("Test", "Node", TypeAttributes.Public | TypeAttributes.Class, module.CorLibTypeFactory.Object.ToTypeDefOrRef());
        var ctor = new MethodDefinition(".ctor", MethodAttributes.Public | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(module.CorLibTypeFactory.Void));
        typeDef.Methods.Add(ctor);
        module.TopLevelTypes.Add(typeDef);
        var sig = typeDef.ToTypeSignature();

        var predA = new NativeBlock { Va = 0x1000 };
        var predB = new NativeBlock { Va = 0x1010 };
        var join = new NativeBlock { Va = 0x1020 };
        predA.LiveOut.Add(Iced.Intel.Register.R13);
        predB.LiveOut.Add(Iced.Intel.Register.R13);
        join.LiveIn.Add(Iced.Intel.Register.R13);
        predA.Successors.Add(join);
        predB.Successors.Add(join);
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.EnterBlock(predA, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new NewObjExpr(sig, typeDef, regs));
        regs.SpillLiveOut(ctx, predA);

        regs.EnterBlock(predB, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new ConstExpr(0, ValueKind.I4));
        regs.SpillLiveOut(ctx, predB);

        regs.EnterBlock(join, isEntry: false);
        Assert.IsType<LocalExpr>(regs.Get(Iced.Intel.Register.R13));
        // The pending allocation materializes uninitialized; no constructor is recreated.
        Assert.Contains(il, i => i.Operand?.ToString()?.Contains("GetUninitializedObject") == true);
        Assert.DoesNotContain(il, i => i.OpCode.Code == CilCode.Newobj);
    }

    [Fact]
    public void DeferredZeroJoin_InfersReferenceTypeOnConflict()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var body = il.Owner;
        var regs = new RegisterTracker(body, module.CorLibTypeFactory) { AllowDeferredJoins = true };
        var preheader = new NativeBlock { Va = 0x1000 };
        var header = new NativeBlock { Va = 0x1010 };
        var latch = new NativeBlock { Va = 0x1020 };
        preheader.LiveOut.Add(Iced.Intel.Register.R13);
        header.LiveIn.Add(Iced.Intel.Register.R13);
        latch.Def.Add(Iced.Intel.Register.R13);
        latch.LiveOut.Add(Iced.Intel.Register.R13);
        header.Predecessors.Add(preheader);
        header.Predecessors.Add(latch);

        regs.EnterBlock(preheader, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new ConstExpr(0, ValueKind.I4));
        regs.SpillLiveOut(ctx, preheader);

        regs.EnterBlock(header, isEntry: false);
        regs.EnterBlock(latch, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.String)));
        regs.SpillLiveOut(ctx, latch);

        var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
        var inferred = new Dictionary<RegisterTracker.DeferredJoinSite, TypeSignature>();
        Assert.False(regs.ValidateDeferredJoins(null, rejected, inferred));
        var site = new RegisterTracker.DeferredJoinSite(header.Va, Iced.Intel.Register.R13);
        Assert.Contains(site, rejected);
        Assert.True(SignatureComparer.Default.Equals(module.CorLibTypeFactory.String, inferred[site]));

        var retryRegs = new RegisterTracker(new CilMethodBody(), module.CorLibTypeFactory)
        {
            AllowDeferredJoins = true,
            ExcludedDeferredJoins = rejected,
            PreferredJoinTypes = inferred,
        };
        var rCtx = new EmitContext(new CilInstructionCollection(new CilMethodBody()), module, ctx.Intrinsics);
        retryRegs.EnterBlock(preheader, isEntry: true);
        retryRegs.Set(Iced.Intel.Register.R13, new ConstExpr(0, ValueKind.I4));
        retryRegs.SpillLiveOut(rCtx, preheader);
        retryRegs.EnterBlock(header, isEntry: false);
        var headerVal = Assert.IsType<LocalExpr>(retryRegs.Get(Iced.Intel.Register.R13));
        Assert.True(SignatureComparer.Default.Equals(module.CorLibTypeFactory.String, headerVal.Local.VariableType));
    }

    [Fact]
    public void InlineEdgeSnapshot_SatisfiesDeferredJoinAndRejectsDisagreement()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory) { AllowDeferredJoins = true };
        var predA = new NativeBlock { Va = 0x2000 };
        var predB = new NativeBlock { Va = 0x2010 };
        var join = new NativeBlock { Va = 0x2020 };
        predA.LiveOut.Add(Iced.Intel.Register.RDX);
        predB.Def.Add(Iced.Intel.Register.RDX);
        predB.LiveOut.Add(Iced.Intel.Register.RDX);
        join.LiveIn.Add(Iced.Intel.Register.RDX);
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.EnterBlock(predA, isEntry: true);
        regs.Set(Iced.Intel.Register.RDX, new ConstExpr(3, ValueKind.I4));
        regs.SpillLiveOut(ctx, predA);

        regs.EnterBlock(join, isEntry: false);
        Assert.Equal(3, Assert.IsType<ConstExpr>(regs.Get(Iced.Intel.Register.RDX)).Value);

        regs.EnterBlock(predB, isEntry: true);
        regs.Set(Iced.Intel.Register.RDX, new ConstExpr(3, ValueKind.I4));
        regs.NoteInlineEdge(predB, join);
        Assert.True(regs.ValidateDeferredJoins());

        // Disagreeing inline edge must be rejected.
        regs.Set(Iced.Intel.Register.RDX, new ConstExpr(9, ValueKind.I4));
        regs.NoteInlineEdge(predB, join);
        Assert.False(regs.ValidateDeferredJoins());
    }

    [Fact]
    public void DeferredNewObjJoin_MergesMatchingAndRejectsDisagreement()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory) { AllowDeferredJoins = true };
        var typeA = new TypeDefinition("Test", "CmdA", TypeAttributes.Public | TypeAttributes.Class, module.CorLibTypeFactory.Object.ToTypeDefOrRef());
        var typeB = new TypeDefinition("Test", "CmdB", TypeAttributes.Public | TypeAttributes.Class, module.CorLibTypeFactory.Object.ToTypeDefOrRef());
        module.TopLevelTypes.Add(typeA);
        module.TopLevelTypes.Add(typeB);

        var predA = new NativeBlock { Va = 0x3000 };
        var predB = new NativeBlock { Va = 0x3010 };
        var join = new NativeBlock { Va = 0x3020 };
        predA.LiveOut.Add(Iced.Intel.Register.R13);
        predB.LiveOut.Add(Iced.Intel.Register.R13);
        join.LiveIn.Add(Iced.Intel.Register.R13);
        join.Predecessors.Add(predA);
        join.Predecessors.Add(predB);

        regs.EnterBlock(predA, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new NewObjExpr(typeA.ToTypeSignature(), typeA, regs));
        regs.SpillLiveOut(ctx, predA);

        regs.EnterBlock(join, isEntry: false);
        Assert.IsType<NewObjExpr>(regs.Get(Iced.Intel.Register.R13));

        regs.EnterBlock(predB, isEntry: true);
        regs.Set(Iced.Intel.Register.R13, new NewObjExpr(typeA.ToTypeSignature(), typeA, regs));
        regs.SpillLiveOut(ctx, predB);
        Assert.True(regs.ValidateDeferredJoins());

        // Different constructed type on the second predecessor must fail validation.
        regs.Set(Iced.Intel.Register.R13, new NewObjExpr(typeB.ToTypeSignature(), typeB, regs));
        regs.SpillLiveOut(ctx, predB);
        Assert.False(regs.ValidateDeferredJoins());
    }

    [Fact]
    public void UnreachableLandingPad_DoesNotOverwriteInlinedCleanupAddress()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory) { AllowDeferredJoins = true };
        var reachablePred = new NativeBlock { Va = 0x4000, IsEntryReachable = true };
        var unreachablePred = new NativeBlock { Va = 0x4010, IsEntryReachable = false };
        var cleanup = new NativeBlock { Va = 0x4020, IsEntryReachable = true };
        reachablePred.LiveOut.Add(Iced.Intel.Register.RDI);
        unreachablePred.LiveOut.Add(Iced.Intel.Register.RDI);
        cleanup.LiveIn.Add(Iced.Intel.Register.RDI);
        cleanup.LiveOut.Add(Iced.Intel.Register.RDI);
        cleanup.Predecessors.Add(reachablePred);
        cleanup.Predecessors.Add(unreachablePred);

        var addr = new StackAddrPlaceholder(-0xB0);
        regs.EnterBlock(reachablePred, isEntry: true);
        regs.Set(Iced.Intel.Register.RDI, addr);
        regs.NoteInlineEdge(reachablePred, cleanup);
        regs.SpillLiveOut(ctx, cleanup);

        regs.EnterBlock(unreachablePred, isEntry: false);
        regs.Set(Iced.Intel.Register.RDI, new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Int64)));
        regs.SpillLiveOut(ctx, unreachablePred);

        regs.EnterBlock(cleanup, isEntry: false);
        Assert.Same(addr, regs.Get(Iced.Intel.Register.RDI));
    }

    [Fact]
    public void ArrayElementExpr_DescribeAddress_FormatsNested()
    {
        var (_, il) = NewEmitContext(out var module);
        var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory);
        var arr = new LocalExpr(regs.NewLocal(new SzArrayTypeSignature(module.CorLibTypeFactory.Int32)));
        var idx = new ConstExpr(2, ValueKind.I4);
        var elem = new ArrayElementExpr(arr, idx, module.CorLibTypeFactory.Int32);
        Assert.Equal($"{arr.DescribeAddress()}[{idx.DescribeAddress()}]", elem.DescribeAddress());
    }

    [Fact]
    public void UnboxExpr_DescribeAddress_AndStructuralEquality()
    {
        var (_, il) = NewEmitContext(out var module);
        var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory);
        var objA = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Object));
        var objB = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Object));
        var unboxIntA = new UnboxExpr(objA, module.CorLibTypeFactory.Int32);
        var unboxIntA2 = new UnboxExpr(objA, module.CorLibTypeFactory.Int32);
        var unboxLongA = new UnboxExpr(objA, module.CorLibTypeFactory.Int64);
        var unboxIntB = new UnboxExpr(objB, module.CorLibTypeFactory.Int32);

        Assert.Equal($"unbox({objA.DescribeAddress()}, Int32)", unboxIntA.DescribeAddress());
        Assert.True(RegisterTracker.AreStructurallyEqual(unboxIntA, unboxIntA2));
        Assert.False(RegisterTracker.AreStructurallyEqual(unboxIntA, unboxLongA));
        Assert.False(RegisterTracker.AreStructurallyEqual(unboxIntA, unboxIntB));
    }

    [Fact]
    public void ProvenBoxType_MatchesSpillOrigin_AndClearsOnMultiPredJoin()
    {
        var (ctx, il) = NewEmitContext(out var module);
        var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory);
        var guard = new NativeBlock { Va = 0x5000 };
        var fallthrough = new NativeBlock { Va = 0x5010 };
        var join = new NativeBlock { Va = 0x5020 };
        var other = new NativeBlock { Va = 0x5030 };
        fallthrough.Predecessors.Add(guard);
        join.Predecessors.Add(fallthrough);
        join.Predecessors.Add(other);

        var obj = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Object));
        regs.EnterBlock(guard, isEntry: true);
        regs.Set(Iced.Intel.Register.RAX, obj);
        regs.RecordProvenBoxType(fallthrough, obj, 42);
        Assert.True(regs.TryGetProvenBoxType(obj, out var td));
        Assert.Equal(42, td);

        // Single-predecessor fallthrough inherits proven box type.
        regs.SpillLiveOut(ctx, guard);
        regs.EnterBlock(fallthrough, isEntry: false);
        Assert.True(regs.TryGetProvenBoxType(obj, out var fallthroughTd));
        Assert.Equal(42, fallthroughTd);

        // Multi-predecessor join must not retain a single predecessor's proven box type.
        regs.RecordProvenBoxType(join, obj, 42);
        regs.EnterBlock(join, isEntry: false);
        Assert.False(regs.TryGetProvenBoxType(obj, out _));
    }

    [Fact]
    public void RestoreSlots_PreservesUniformPhiWidth_AndRejectsDeferredMismatch()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (ctx, il) = NewEmitContext(out var module);
            var regs = new RegisterTracker(il.Owner, module.CorLibTypeFactory) { AllowDeferredJoins = true };
            var predA = new NativeBlock { Va = 0x6000 };
            var predB = new NativeBlock { Va = 0x6010 };
            var join = new NativeBlock { Va = 0x6020 };
            join.Predecessors.Add(predA);
            join.Predecessors.Add(predB);

            const long key = 0x20;
            var valA = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Int32));
            var valB = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Int32));
            var valBad = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Int64));

            regs.EnterBlock(predA, isEntry: true);
            regs.SetSlot(key, valA, width: 2);
            regs.SpillLiveOut(ctx, predA);

            regs.EnterBlock(join, isEntry: false);
            Assert.Equal(2, regs.GetSlotWidth(key));

            // Matching width and kind validates cleanly.
            regs.EnterBlock(predB, isEntry: true);
            regs.SetSlot(key, valB, width: 2);
            regs.SpillLiveOut(ctx, predB);
            Assert.True(regs.ValidateDeferredJoins());

            // Mismatched width on second predecessor must fail validation (SaveSlots is write-once per block).
            var (badCtx, badIl) = NewEmitContext(out var badModule);
            var badRegs = new RegisterTracker(badIl.Owner, badModule.CorLibTypeFactory) { AllowDeferredJoins = true };
            var badPredA = new NativeBlock { Va = 0x6100 };
            var badPredB = new NativeBlock { Va = 0x6110 };
            var badJoin = new NativeBlock { Va = 0x6120 };
            badJoin.Predecessors.Add(badPredA);
            badJoin.Predecessors.Add(badPredB);
            badRegs.EnterBlock(badPredA, isEntry: true);
            badRegs.SetSlot(key, new LocalExpr(badRegs.NewLocal(badModule.CorLibTypeFactory.Int32)), width: 2);
            badRegs.SpillLiveOut(badCtx, badPredA);
            badRegs.EnterBlock(badJoin, isEntry: false);
            Assert.Equal(2, badRegs.GetSlotWidth(key));
            badRegs.EnterBlock(badPredB, isEntry: true);
            badRegs.SetSlot(key, new LocalExpr(badRegs.NewLocal(badModule.CorLibTypeFactory.Int64)), width: 8);
            badRegs.SpillLiveOut(badCtx, badPredB);
            Assert.False(badRegs.ValidateDeferredJoins());
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void GuardNarrowing_SuccessEdgeGivesTypedView_JoinDeclines()
    {
        var (regs, arg, _) = NewTracker();
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var guard = NewBlock();
        var success = NewBlock();
        success.Predecessors.Add(guard);
        regs.EnterBlock(guard, isEntry: true);
        regs.RecordNarrowedType(success, arg, module.CorLibTypeFactory.String);
        // Not yet on the success edge: no view in the guard block itself.
        Assert.Null(regs.NarrowedView(arg));
        regs.EnterBlock(success, isEntry: false);
        var view = Assert.IsType<IsInstExpr>(regs.NarrowedView(arg));
        Assert.Equal("System.String", view.Type.FullName);

        // A join with an unguarded predecessor drops the narrowing.
        var (regs2, arg2, _) = NewTracker();
        var guard2 = NewBlock();
        var join = NewBlock();
        join.Predecessors.Add(guard2);
        join.Predecessors.Add(NewBlock());
        regs2.EnterBlock(guard2, isEntry: true);
        regs2.RecordNarrowedType(join, arg2, module.CorLibTypeFactory.String);
        regs2.EnterBlock(join, isEntry: false);
        Assert.Null(regs2.NarrowedView(arg2));
    }

    [Fact]
    public void GuardNarrowing_JoinMeetRequiresEveryPredecessorProof()
    {
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;

        // Both arms carry the narrowing to the join: the meet survives.
        var (regs, arg, _) = NewTracker();
        var guard = NewBlock();
        var armA = NewBlock();
        armA.Predecessors.Add(guard);
        var armB = NewBlock();
        armB.Predecessors.Add(guard);
        var join = NewBlock();
        join.Predecessors.Add(armA);
        join.Predecessors.Add(armB);
        regs.EnterBlock(guard, isEntry: true);
        regs.RecordNarrowedType(armA, arg, corlib.String);
        regs.RecordNarrowedType(armB, arg, corlib.String);
        regs.EnterBlock(armA, isEntry: false);
        regs.EnterBlock(armB, isEntry: false);
        regs.EnterBlock(join, isEntry: false);
        Assert.NotNull(regs.NarrowedView(arg));

        // One arm is the guard's success edge straight into the join and
        // the other arm carries the same narrowing in its exit snapshot.
        var (regs2, arg2, _) = NewTracker();
        var guard2 = NewBlock();
        var arm2 = NewBlock();
        arm2.Predecessors.Add(guard2);
        var join2 = NewBlock();
        join2.Predecessors.Add(guard2);
        join2.Predecessors.Add(arm2);
        regs2.EnterBlock(guard2, isEntry: true);
        regs2.RecordNarrowedType(join2, arg2, corlib.String);
        regs2.RecordNarrowedType(arm2, arg2, corlib.String);
        regs2.EnterBlock(arm2, isEntry: false);
        regs2.EnterBlock(join2, isEntry: false);
        Assert.NotNull(regs2.NarrowedView(arg2));

        // A predecessor that has not been lifted yet proves nothing: the
        // meet declines even though the lifted arm carries the narrowing.
        var (regs3, arg3, _) = NewTracker();
        var guard3 = NewBlock();
        var arm3 = NewBlock();
        arm3.Predecessors.Add(guard3);
        var join3 = NewBlock();
        join3.Predecessors.Add(arm3);
        join3.Predecessors.Add(NewBlock());
        regs3.EnterBlock(guard3, isEntry: true);
        regs3.RecordNarrowedType(arm3, arg3, corlib.String);
        regs3.EnterBlock(arm3, isEntry: false);
        regs3.EnterBlock(join3, isEntry: false);
        Assert.Null(regs3.NarrowedView(arg3));
    }

    [Fact]
    public void GuardNarrowing_EdgeDominanceSurvivesUnliftedBackEdge()
    {
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;

        // Every entry path to the join traverses the guard success edge;
        // the loop back edge inside the guarded region is unlifted when
        // the join is entered, so the snapshot meet declines but the
        // dominance proof carries the argument narrowing.
        var (regs, arg, _) = NewTracker();
        var entry = NewBlock();
        var guard = NewBlock();
        var arm = NewBlock();
        var exit = NewBlock();
        var join = NewBlock();
        var backedge = NewBlock();
        entry.Successors.Add(guard);
        guard.Successors.Add(arm);
        guard.Successors.Add(exit);
        arm.Successors.Add(join);
        join.Successors.Add(backedge);
        backedge.Successors.Add(join);
        guard.Predecessors.Add(entry);
        arm.Predecessors.Add(guard);
        exit.Predecessors.Add(guard);
        join.Predecessors.Add(arm);
        join.Predecessors.Add(backedge);
        backedge.Predecessors.Add(join);
        regs.EnterBlock(entry, isEntry: true);
        regs.EnterBlock(guard, isEntry: false);
        regs.RecordNarrowedType(arm, arg, corlib.String);
        regs.EnterBlock(arm, isEntry: false);
        regs.EnterBlock(join, isEntry: false);
        Assert.NotNull(regs.NarrowedView(arg));

        // A bypass path from the entry straight to the join breaks edge
        // dominance: the narrowing declines.
        var (regs2, arg2, _) = NewTracker();
        var entry2 = NewBlock();
        var guard2 = NewBlock();
        var arm2 = NewBlock();
        var join2 = NewBlock();
        entry2.Successors.Add(guard2);
        entry2.Successors.Add(join2);
        guard2.Successors.Add(arm2);
        arm2.Successors.Add(join2);
        guard2.Predecessors.Add(entry2);
        arm2.Predecessors.Add(guard2);
        join2.Predecessors.Add(arm2);
        join2.Predecessors.Add(entry2);
        regs2.EnterBlock(entry2, isEntry: true);
        regs2.EnterBlock(guard2, isEntry: false);
        regs2.RecordNarrowedType(arm2, arg2, corlib.String);
        regs2.EnterBlock(arm2, isEntry: false);
        regs2.EnterBlock(join2, isEntry: false);
        Assert.Null(regs2.NarrowedView(arg2));

        // A local identity under the same dominating edge declines: the
        // local may be stored a different value inside the region, and
        // dominance alone does not prove otherwise.
        var (regs3, _, _) = NewTracker();
        var local = new LocalExpr(regs3.NewLocal(corlib.Object));
        var entry3 = NewBlock();
        var guard3 = NewBlock();
        var arm3 = NewBlock();
        var join3 = NewBlock();
        var backedge3 = NewBlock();
        entry3.Successors.Add(guard3);
        guard3.Successors.Add(arm3);
        arm3.Successors.Add(join3);
        join3.Successors.Add(backedge3);
        backedge3.Successors.Add(join3);
        guard3.Predecessors.Add(entry3);
        arm3.Predecessors.Add(guard3);
        join3.Predecessors.Add(arm3);
        join3.Predecessors.Add(backedge3);
        backedge3.Predecessors.Add(join3);
        regs3.EnterBlock(entry3, isEntry: true);
        regs3.EnterBlock(guard3, isEntry: false);
        regs3.RecordNarrowedType(arm3, local, corlib.String);
        regs3.EnterBlock(arm3, isEntry: false);
        regs3.EnterBlock(join3, isEntry: false);
        Assert.Null(regs3.NarrowedView(local));
    }

    [Fact]
    public void GuardNarrowing_LocalDominanceTentativeValidatesNoStore()
    {
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // Loop join inside the guarded region: the back edge is unlifted
            // at join entry, so the local narrowing is tentative and only
            // the post-lift no-store validation proves it.
            var (regs, _, _) = NewTracker();
            regs.AllowDeferredJoins = true;
            var local = new LocalExpr(regs.NewLocal(corlib.Object));
            var entry = NewBlock(); var guard = NewBlock(); var arm = NewBlock();
            var exit = NewBlock(); var join = NewBlock(); var backedge = NewBlock();
            entry.Successors.Add(guard);
            guard.Successors.Add(arm); guard.Successors.Add(exit);
            arm.Successors.Add(join);
            join.Successors.Add(backedge);
            backedge.Successors.Add(join);
            guard.Predecessors.Add(entry);
            arm.Predecessors.Add(guard); exit.Predecessors.Add(guard);
            join.Predecessors.Add(arm); join.Predecessors.Add(backedge);
            backedge.Predecessors.Add(join);
            regs.EnterBlock(entry, isEntry: true);
            regs.EnterBlock(guard, isEntry: false);
            regs.RecordNarrowedType(arm, local, corlib.String);
            regs.EnterBlock(arm, isEntry: false);
            regs.EnterBlock(join, isEntry: false);
            Assert.NotNull(regs.NarrowedView(local));
            // Store analysis over the guarded region proves the narrowing
            // without predecessor snapshots: the only success-to-join path
            // not passing the join is the arm, which stores nothing.
            Assert.True(regs.ValidateDeferredJoins());
            regs.EnterBlock(backedge, isEntry: false);
            var after = NewBlock();
            after.Predecessors.Add(backedge);
            regs.EnterBlock(after, isEntry: false);
            Assert.True(regs.ValidateDeferredJoins());

            // A phi store into the local anywhere in the body breaks the
            // no-store proof: validation rejects and names the site.
            var (regs2, _, _) = NewTracker();
            regs2.AllowDeferredJoins = true;
            var local2 = new LocalExpr(regs2.NewLocal(corlib.Object));
            var entry2 = NewBlock(); var guard2 = NewBlock(); var arm2 = NewBlock();
            var join2 = NewBlock(); var backedge2 = NewBlock();
            entry2.Successors.Add(guard2);
            guard2.Successors.Add(arm2); guard2.Successors.Add(NewBlock());
            arm2.Successors.Add(join2);
            join2.Successors.Add(backedge2);
            backedge2.Successors.Add(join2);
            guard2.Predecessors.Add(entry2);
            arm2.Predecessors.Add(guard2);
            join2.Predecessors.Add(arm2); join2.Predecessors.Add(backedge2);
            backedge2.Predecessors.Add(join2);
            regs2.EnterBlock(entry2, isEntry: true);
            regs2.EnterBlock(guard2, isEntry: false);
            regs2.RecordNarrowedType(arm2, local2, corlib.String);
            regs2.EnterBlock(arm2, isEntry: false);
            regs2.EnterBlock(join2, isEntry: false);
            Assert.NotNull(regs2.NarrowedView(local2));
            regs2.EnterBlock(backedge2, isEntry: false);
            var after2 = NewBlock();
            after2.Predecessors.Add(backedge2);
            regs2.EnterBlock(after2, isEntry: false);
            regs2.NotePhiStore(local2.Local);
            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.False(regs2.ValidateDeferredJoins(rejected: rejected));
            Assert.Single(rejected);
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }

    [Fact]
    public void TailFrame_StackArgumentSitsOneSlotHigherThanAtACall()
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var (regs, _, _) = NewTracker();
            var value = new ConstExpr(7, ValueKind.I4);
            // Written where a tail jump's target reads position 4: the
            // return address still occupies [rsp], so [rsp+0x28], one slot
            // above the [rsp+0x20] a call instruction would use.
            regs.SetSlot(0x28, value);
            Assert.IsType<NativeExpr>(ArgumentLocations.Read(regs, 4, isFloat: false));
            regs.RspDelta = -8;
            Assert.Same(value, ArgumentLocations.Read(regs, 4, isFloat: false));
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }

    [Fact]
    public void GuardNarrowing_LocalDominanceValidatesByStoreAnalysis()
    {
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            // The back-edge predecessor is unlifted when the join is
            // entered, so the snapshot meet declines. Edge dominance plus
            // a no-killing-store proof over the region still proves it;
            // predecessor snapshots are not required at validation.
            (RegisterTracker Regs, LocalExpr Local, NativeBlock Backedge) Setup(bool killInArm = false)
            {
                var (regs, otherArg, _) = NewTracker();
                regs.AllowDeferredJoins = true;
                var local = new LocalExpr(regs.NewLocal(corlib.Object));
                var entry = NewBlock(); var guard = NewBlock(); var arm = NewBlock();
                var exit = NewBlock(); var join = NewBlock(); var backedge = NewBlock();
                entry.Successors.Add(guard);
                guard.Successors.Add(arm); guard.Successors.Add(exit);
                arm.Successors.Add(join);
                join.Successors.Add(backedge);
                backedge.Successors.Add(join);
                guard.Predecessors.Add(entry);
                arm.Predecessors.Add(guard); exit.Predecessors.Add(guard);
                join.Predecessors.Add(arm); join.Predecessors.Add(backedge);
                backedge.Predecessors.Add(join);
                regs.EnterBlock(entry, isEntry: true);
                regs.EnterBlock(guard, isEntry: false);
                regs.RecordNarrowedType(arm, local, corlib.String);
                regs.EnterBlock(arm, isEntry: false);
                if (killInArm)
                {
                    // Overwriting the local's stack slot inside the region
                    // reseats it without a spill store.
                    regs.SetSlot(0x8, local);
                    regs.SetSlot(0x8, otherArg);
                }
                regs.EnterBlock(join, isEntry: false);
                Assert.NotNull(regs.NarrowedView(local));
                return (regs, local, backedge);
            }

            var (regs, _, backedge) = Setup();
            regs.EnterBlock(backedge, isEntry: false);
            var after = NewBlock();
            after.Predecessors.Add(backedge);
            regs.EnterBlock(after, isEntry: false);
            Assert.True(regs.ValidateDeferredJoins());

            var (regs2, _, backedge2) = Setup(killInArm: true);
            regs2.EnterBlock(backedge2, isEntry: false);
            var after2 = NewBlock();
            after2.Predecessors.Add(backedge2);
            regs2.EnterBlock(after2, isEntry: false);
            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.False(regs2.ValidateDeferredJoins(rejected: rejected));
            Assert.Single(rejected);
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }

    [Fact]
    public void GuardNarrowing_FieldReloadClearsAtCall_ValueIdentitySurvives()
    {
        var (regs, arg, _) = NewTracker();
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var corlib = module.CorLibTypeFactory;
        var field = new FieldDefinition("Value", FieldAttributes.Public, new FieldSignature(corlib.Object));
        var reload = new FieldExpr(arg, field, corlib.Object);
        var guard = NewBlock();
        var success = NewBlock();
        success.Predecessors.Add(guard);
        regs.EnterBlock(guard, isEntry: true);
        regs.RecordNarrowedType(success, reload, corlib.String);
        regs.RecordNarrowedType(success, arg, corlib.String);
        regs.EnterBlock(success, isEntry: false);
        Assert.NotNull(regs.NarrowedView(reload));
        Assert.NotNull(regs.NarrowedView(arg));
        regs.ClobberVolatiles([]);
        // The field may have been mutated by the call; the argument value cannot.
        Assert.Null(regs.NarrowedView(reload));
        Assert.NotNull(regs.NarrowedView(arg));
    }

    [Fact]
    public void GuardNarrowing_InheritsThroughSinglePredecessorChain()
    {
        var (regs, arg, _) = NewTracker();
        var module = new ModuleDefinition("Narrowing", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var guard = NewBlock();
        var success = NewBlock();
        success.Predecessors.Add(guard);
        var next = NewBlock();
        next.Predecessors.Add(success);
        regs.EnterBlock(guard, isEntry: true);
        regs.RecordNarrowedType(success, arg, module.CorLibTypeFactory.String);
        regs.EnterBlock(success, isEntry: false);
        Assert.NotNull(regs.NarrowedView(arg));
        regs.EnterBlock(next, isEntry: false);
        Assert.NotNull(regs.NarrowedView(arg));
    }

    private static MemoryResolver NewResolver(ModuleDefinition module)
        => new(null!, null!, null!, null!, null!, module, [], pointerSize: 8);

    private static BinaryExpr Bin(CilOpCode op, Expr left, Expr right)
        => new(op, left, right, ValueKind.I8);

    [Fact]
    public void AffineElement_StrengthReducedEntryIndexResolves()
    {
        var (regs, _, _) = NewTracker();
        var module = new ModuleDefinition("Affine", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var mem = NewResolver(module);
        var entry = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Int32));
        // (i + 2) + (i + 2) * 2 = 3i + 6; scale 8 -> stride 24, field at 16.
        var shifted = Bin(CilOpCodes.Add, entry, new ConstExpr(2, ValueKind.I8));
        var index = Bin(CilOpCodes.Add, shifted,
            Bin(CilOpCodes.Mul, shifted, new ConstExpr(2, ValueKind.I8)));
        Assert.True(mem.TryAffineElement(index, scale: 8, disp: 0, elemSize: 24, size: 8,
            out var elemIndex, out var fieldOffset));
        Assert.Same(entry.Local, Assert.IsType<LocalExpr>(elemIndex).Local);
        Assert.Equal(16, fieldOffset);
    }

    [Fact]
    public void AffineElement_DeclinesWrongStrideSecondAtomAndNarrowing()
    {
        var (regs, _, other) = NewTracker();
        var module = new ModuleDefinition("Affine", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var mem = NewResolver(module);
        var entry = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Int32));
        var triple = Bin(CilOpCodes.Mul, entry, new ConstExpr(3, ValueKind.I8));
        // Stride mismatch: 3 * 8 != 20.
        Assert.False(mem.TryAffineElement(triple, 8, 0, 20, 4, out _, out _));
        // Field offset outside the element.
        Assert.False(mem.TryAffineElement(triple, 8, 64, 24, 4, out _, out _));
        // Two distinct atoms.
        var twoAtoms = Bin(CilOpCodes.Add,
            Bin(CilOpCodes.Mul, entry, new ConstExpr(2, ValueKind.I8)), other);
        Assert.False(mem.TryAffineElement(twoAtoms, 8, 32, 24, 4, out _, out _));
        // Narrowing conversion truncates the affine value.
        var narrowed = new ConvExpr(triple, module.CorLibTypeFactory.Int32);
        Assert.False(mem.TryAffineElement(narrowed, 8, 32, 24, 4, out _, out _));
    }

    [Fact]
    public void AffineElement_ConstantByteOffsetResolvesElement()
    {
        var module = new ModuleDefinition("Affine", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var mem = NewResolver(module);
        Assert.True(mem.TryAffineElement(new ConstExpr(32, ValueKind.I4), scale: 1, disp: 4,
            elemSize: 8, size: 4, out var elemIndex, out var fieldOffset));
        Assert.Equal(0, Assert.IsType<ConstExpr>(elemIndex).Value);
        Assert.Equal(4, fieldOffset);
    }

    // A predecessor-less (handler) block reading a frame slot whose only
    // tracked write stored a reference local recovers that local,
    // tentatively: post-lift validation proves no overlapping write,
    // clear, address-taken use or aliasing store changed the slot and
    // the local was stored exactly once (short-form store included).
    [Theory]
    [InlineData(false, false, true)]
    [InlineData(true, false, false)]
    [InlineData(false, true, false)]
    public void SingleWriteSlotRecovery_ValidatesOnlyWithoutOverlapOrAddressTaken(
        bool overlappingWrite, bool addressTaken, bool valid)
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = new ModuleDefinition("OrphanSlot", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory) { AllowDeferredJoins = true };
            var local = regs.NewLocal(module.CorLibTypeFactory.Object);
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldnull));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Stloc_S, local));

            var writeBlock = new NativeBlock { Va = 0x4000 };
            writeBlock.Successors.Add(new NativeBlock { Va = 0x4010 });
            regs.EnterBlock(writeBlock, isEntry: true);
            regs.SetSlot(-32, new LocalExpr(local), width: 8);
            // Inner plumbing clear from the slot's own store is not an overwrite.
            regs.ClearSlot(-31, "wide-inner");

            var handler = new NativeBlock { Va = 0x4020 };
            regs.EnterBlock(handler, isEntry: false);
            var recovered = Assert.IsType<LocalExpr>(regs.TryRecoverSingleWriteSlot(-32, size: 8));
            Assert.Same(local, recovered.Local);

            if (overlappingWrite)
                regs.SetSlot(-32, new ConstExpr(0, ValueKind.I8), width: 8);
            if (addressTaken)
                regs.NoteSlotAddressTaken(-32);

            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.Equal(valid, regs.ValidateDeferredJoins(rejected: rejected));
            Assert.Equal(!valid,
                rejected.Contains(new(handler.Va, Register.None, -32)));
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }

    // A chunk-bound copy local is the slot's place: field stores may
    // mutate it, and each bind is a fresh local so sibling paths
    // cannot alias one another's copy.
    [Fact]
    public void BindCopy_IsFreshMutablePlace()
    {
        var module = new ModuleDefinition("BindCopy", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var regs = new RegisterTracker(new CilMethodBody(), module.CorLibTypeFactory);
        var slots = new StructSlotTable(regs);
        var payload = new TypeReference(module,
            new AssemblyReference("Storage", new Version(1, 0)), "Widget", "Payload")
            .ToTypeSignature(isValueType: true);

        var first = slots.BindCopy(-48, payload, 16);
        Assert.True(slots.TryFind(-36, out var found, out var offset, out var mutable));
        Assert.Same(first, found);
        Assert.Equal(12, offset);
        Assert.True(mutable);
        Assert.NotSame(first, slots.BindCopy(-48, payload, 16));
    }

    // Place-typed extension: a 16-byte struct slot written once as a
    // chunk and bound to a struct local recovers at field width in a
    // later block whose merge dropped the slot. The bound local is the
    // witness, so re-seating the chunk's source local afterwards does
    // not invalidate it; mutating the bound local, an overlapping
    // write, or taking the slot's address does.
    [Theory]
    [InlineData("clean", true)]
    [InlineData("bound-mutated", false)]
    [InlineData("overlap-write", false)]
    [InlineData("address-taken", false)]
    [InlineData("struct-field-clear", false)]
    public void ChunkSlotRecovery_ValidatesOnlyWithoutMutationOrOverlap(string mutation, bool valid)
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = new ModuleDefinition("ChunkSlot", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var payload = new TypeReference(module,
                new AssemblyReference("Storage", new Version(1, 0)), "Widget", "Payload")
                .ToTypeSignature(isValueType: true);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory) { AllowDeferredJoins = true };
            var source = regs.NewLocal(payload);
            var bound = regs.NewLocal(payload);
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldloca, source));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Initobj, payload.ToTypeDefOrRef()));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldloc, source));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Stloc, bound));

            var writeBlock = new NativeBlock { Va = 0x4000 };
            writeBlock.Successors.Add(new NativeBlock { Va = 0x4010 });
            regs.EnterBlock(writeBlock, isEntry: true);
            regs.SetSlot(-48, new StructChunkExpr(new LocalExpr(source), 0, 16), width: 16);
            for (var off = 0; off < 16; off++) regs.ClearSlot(-48 + off, "chunk-bind");
            regs.NoteChunkBind(-48, bound, 16);
            // The source local is re-seated after the bind copy; the
            // bound place still holds the slot's bytes.
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldloca, source));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Initobj, payload.ToTypeDefOrRef()));

            var handler = new NativeBlock { Va = 0x4020 };
            regs.EnterBlock(handler, isEntry: false);
            var recovered = Assert.IsType<RegisterTracker.RecoveredSlotExpr>(
                regs.TryRecoverSingleWriteSlot(-44, size: 4));
            Assert.Equal(4, recovered.Offset);
            Assert.Same(bound, Assert.IsType<LocalExpr>(recovered.Place).Local);

            switch (mutation)
            {
                case "bound-mutated":
                    body.Instructions.Add(new CilInstruction(CilOpCodes.Ldloca, bound));
                    body.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_R4, 1f));
                    body.Instructions.Add(new CilInstruction(CilOpCodes.Stfld,
                        new MemberReference(payload.ToTypeDefOrRef(), "Field",
                            new FieldSignature(module.CorLibTypeFactory.Single))));
                    break;
                case "overlap-write":
                    regs.SetSlot(-44, new ConstExpr(0, ValueKind.I4), width: 4);
                    break;
                case "address-taken":
                    regs.NoteSlotAddressTaken(-48);
                    break;
                case "struct-field-clear":
                    regs.ClearSlot(-44, "struct-field");
                    break;
            }

            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.Equal(valid, regs.ValidateDeferredJoins(rejected: rejected));
            Assert.Equal(!valid, rejected.Contains(new(handler.Va, Register.None, -44)));
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }

    // An unbound chunk recovers whole only while its source local is
    // stored once and never mutated through its address; reads the
    // proof cannot name (never-written, home slot, sub-read of a
    // reference slot) decline outright.
    [Theory]
    [InlineData(false, true)]
    [InlineData(true, false)]
    public void UnboundChunkSlotRecovery_RequiresUnmutatedSource(bool mutated, bool valid)
    {
        var prevAbi = ArgumentLocations.Abi;
        ArgumentLocations.Abi = NativeAbi.Win64;
        try
        {
            var module = new ModuleDefinition("ChunkSlot", KnownCorLibs.SystemRuntime_v8_0_0_0);
            var payload = new TypeReference(module,
                new AssemblyReference("Storage", new Version(1, 0)), "Widget", "Payload")
                .ToTypeSignature(isValueType: true);
            var body = new CilMethodBody();
            var regs = new RegisterTracker(body, module.CorLibTypeFactory) { AllowDeferredJoins = true };
            var source = regs.NewLocal(payload);
            // One whole-value store seats the source local.
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldloc, source));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Stloc, source));
            if (mutated)
            {
                body.Instructions.Add(new CilInstruction(CilOpCodes.Ldloca, source));
                body.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_R4, 1f));
                body.Instructions.Add(new CilInstruction(CilOpCodes.Stfld,
                    new MemberReference(payload.ToTypeDefOrRef(), "Field",
                        new FieldSignature(module.CorLibTypeFactory.Single))));
            }

            var writeBlock = new NativeBlock { Va = 0x4000 };
            writeBlock.Successors.Add(new NativeBlock { Va = 0x4010 });
            regs.EnterBlock(writeBlock, isEntry: true);
            regs.SetSlot(-48, new StructChunkExpr(new LocalExpr(source), 0, 16), width: 16);
            regs.SetSlot(-32, new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Object)), width: 8);

            var handler = new NativeBlock { Va = 0x4020 };
            regs.EnterBlock(handler, isEntry: false);
            Assert.IsType<StructChunkExpr>(regs.TryRecoverSingleWriteSlot(-48, size: 16));
            Assert.Null(regs.TryRecoverSingleWriteSlot(-64, size: 4));
            Assert.Null(regs.TryRecoverSingleWriteSlot(8, size: 8));
            Assert.Null(regs.TryRecoverSingleWriteSlot(-28, size: 4));

            var rejected = new HashSet<RegisterTracker.DeferredJoinSite>();
            Assert.Equal(valid, regs.ValidateDeferredJoins(rejected: rejected));
        }
        finally { ArgumentLocations.Abi = prevAbi; }
    }
}
