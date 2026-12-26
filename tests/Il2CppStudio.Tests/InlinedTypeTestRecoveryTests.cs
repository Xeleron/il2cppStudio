using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Registration;
using static Iced.Intel.AssemblerRegisters;

namespace Il2CppStudio.Tests;

public sealed class InlinedTypeTestRecoveryTests
{
    private const ulong BaseVa = 0x180001000;
    private const ulong TypeInfoVa = 0x180100000;

    private static void MovTypeInfo(Assembler a, Register reg) =>
        a.AddInstruction(Instruction.Create(Code.Mov_r64_rm64, reg, new MemoryOperand(Register.RIP, (long)TypeInfoVa)));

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

    private static BlockGraph MakeGraph(
        IReadOnlyList<Instruction> ins,
        Func<ulong, MetadataUsage?>? tryGetUsage = null)
    {
        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var image = new TestImage();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            return new BlockGraph(ins, reg, tryGetUsage: tryGetUsage ?? (va =>
                va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 42) : null));
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    private static int FindMnemonic(IReadOnlyList<Instruction> ins, Mnemonic m)
    {
        for (var i = 0; i < ins.Count; i++)
            if (ins[i].Mnemonic == m) return i;
        return -1;
    }

    [Fact]
    public void InlinedTypeTestRecovery_DirectFailBranch_MatchAndNegatives()
    {
        // Positive: matches direct-fail with clobbered Robj (RAX) captured at mov r9, [rax].
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rax]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(edx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rdx * 8 - 8], r8);
            a.jne(fail);
            a.mov(eax, 1);
            a.Label(ref fail);
            a.ret();
        });

        var graph = MakeGraph(ins);
        var jbIdx = FindMnemonic(ins, Mnemonic.Jb);
        var jneIdx = FindMnemonic(ins, Mnemonic.Jne);
        Assert.Contains(jbIdx, graph.Elided);
        Assert.True(graph.TypeTestBranches.TryGetValue(jneIdx, out var ttb));
        Assert.Equal(Register.RAX, ttb.Object);
        Assert.False(ttb.BranchOnSuccess);
        Assert.Equal(0, ttb.CaptureIndex);
        Assert.Equal(Register.RAX, graph.TypeTestCaptures[0]);

        // Negative: wrong depth offset (0x131).
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x131]);
            a.cmp(__byte_ptr[r9 + 0x131], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);

        // Negative: wrong hierarchy offset (0xC0).
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC0]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);

        // Negative: wrong index scale (4).
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 4 - 8], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);

        // Negative: wrong displacement (0 instead of -8).
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);

        // Negative: non-TypeInfo usage.
        Assert.Empty(MakeGraph(ins, va =>
            va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.MethodRef, 42) : null).TypeTestBranches);

        // Negative: mismatched fail targets.
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail1 = a.CreateLabel();
            var fail2 = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail1);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail2);
            a.Label(ref fail1);
            a.nop();
            a.Label(ref fail2);
            a.ret();
        })).TypeTestBranches);

        // Negative: intervening write to objReg between klass load and core.
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            a.mov(rdx, rcx);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);

        // Negative: exact-class cmp [obj], TypeInfo.
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            MovTypeInfo(a, Register.R8);
            a.cmp(__qword_ptr[rdx], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);
    }

    [Fact]
    public void InlinedTypeTestRecovery_SuccessBranch_MatchAndNegatives()
    {
        // Positive: hoisted mov TypeInfo before null-check branch, je success with fail fallthrough.
        var ins = Assemble(a =>
        {
            var load = a.CreateLabel();
            var fail = a.CreateLabel();
            var succ = a.CreateLabel();
            var done = a.CreateLabel();
            MovTypeInfo(a, Register.RDX);
            a.test(r9, r9);
            a.jne(load);
            a.mov(r9, rsi);
            a.jmp(done);
            a.Label(ref load);
            a.mov(r8, __qword_ptr[r9]);
            a.movzx(eax, __byte_ptr[rdx + 0x130]);
            a.cmp(__byte_ptr[r8 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r8 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], rdx);
            a.je(succ);
            a.Label(ref fail);
            a.mov(r12d, esi);
            a.Label(ref succ);
            a.test(r12d, r12d);
            a.cmovne(rsi, r9);
            a.Label(ref done);
            a.ret();
        });

        var graph = MakeGraph(ins);
        var jbIdx = FindMnemonic(ins, Mnemonic.Jb);
        var jeIdx = FindMnemonic(ins, Mnemonic.Je);
        Assert.Contains(jbIdx, graph.Elided);
        Assert.True(graph.TypeTestBranches.TryGetValue(jeIdx, out var ttb));
        Assert.True(ttb.BranchOnSuccess);
        Assert.Equal(Register.R9, ttb.Object);
        Assert.Equal(-1, ttb.CaptureIndex);

        // Negative: je fallthrough does not equal jb failTarget.
        var bad = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var succ = a.CreateLabel();
            MovTypeInfo(a, Register.RDX);
            a.mov(r8, __qword_ptr[r9]);
            a.movzx(eax, __byte_ptr[rdx + 0x130]);
            a.cmp(__byte_ptr[r8 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r8 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], rdx);
            a.je(succ);
            a.nop();
            a.Label(ref fail);
            a.mov(r12d, esi);
            a.Label(ref succ);
            a.ret();
        });
        Assert.Empty(MakeGraph(bad).TypeTestBranches);
    }

    [Fact]
    public void InlinedTypeTestRecovery_CmovDiamond_FoldsToTypedIsInst()
    {
        // Positive: proven zeroReg (ebx), mov eax,1, je succ, fail mov eax,ebx, test eax, mov rdi,rbx, cmovne rdi,rdx.
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var succ = a.CreateLabel();
            a.xor(ebx, ebx);
            MovTypeInfo(a, Register.R8);
            a.mov(r9, __qword_ptr[rdx]);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.mov(eax, 1);
            a.je(succ);
            a.Label(ref fail);
            a.mov(eax, ebx);
            a.Label(ref succ);
            a.test(eax, eax);
            a.mov(rdi, rbx);
            a.cmovne(rdi, rdx);
            a.mov(rax, rdi);
            a.ret();
        });

        var graph = MakeGraph(ins);
        var cmovIdx = FindMnemonic(ins, Mnemonic.Cmovne);
        Assert.True(graph.TypeTestResults.TryGetValue(cmovIdx, out var ttr));
        Assert.Equal(Register.RDI, ttr.Destination);
        Assert.Equal(Register.RDX, ttr.Object);
        Assert.Equal(-1, ttr.CaptureIndex);
        Assert.Contains(cmovIdx - 1, graph.Elided);

        // Negative: zeroReg (rbx) not proven zero -> falls back to branch, not cmov fold.
        var unprovenZero = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var succ = a.CreateLabel();
            MovTypeInfo(a, Register.R8);
            a.mov(r9, __qword_ptr[rdx]);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.mov(eax, 1);
            a.je(succ);
            a.Label(ref fail);
            a.mov(eax, ebx);
            a.Label(ref succ);
            a.test(eax, eax);
            a.mov(rdi, rbx);
            a.cmovne(rdi, rdx);
            a.mov(rax, rdi);
            a.ret();
        });
        var unprovenGraph = MakeGraph(unprovenZero);
        Assert.Empty(unprovenGraph.TypeTestResults);
        Assert.Single(unprovenGraph.TypeTestBranches);

        // Negative: scratch reg (r8) read after cmov -> declines cmov fold.
        var liveScratch = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var succ = a.CreateLabel();
            a.xor(ebx, ebx);
            MovTypeInfo(a, Register.R8);
            a.mov(r9, __qword_ptr[rdx]);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.mov(eax, 1);
            a.je(succ);
            a.Label(ref fail);
            a.mov(eax, ebx);
            a.Label(ref succ);
            a.test(eax, eax);
            a.mov(rdi, rbx);
            a.cmovne(rdi, rdx);
            a.mov(rax, r8);
            a.ret();
        });
        Assert.Empty(MakeGraph(liveScratch).TypeTestResults);
    }

    [Fact]
    public void TypeHierarchyOffsets_FollowUnityMetadataVersions()
    {
        Assert.Equal(0xC8UL, MemoryResolver.TypeHierarchyOffset64For(29));
        Assert.Equal(0xC8UL, MemoryResolver.TypeHierarchyOffset64For(39));
        Assert.Equal(0xB0UL, MemoryResolver.TypeHierarchyOffset64For(107));
        Assert.Equal(0xA8UL, MemoryResolver.TypeHierarchyOffset64For(108));
        Assert.Equal(0xA8UL, MemoryResolver.TypeHierarchyOffset64For(112));

        Assert.Equal(0x130UL, MemoryResolver.TypeHierarchyDepthOffset64For(29, hasTypeObjectField: false));
        Assert.Equal(0x130UL, MemoryResolver.TypeHierarchyDepthOffset64For(107, hasTypeObjectField: false));
        Assert.Equal(0x128UL, MemoryResolver.TypeHierarchyDepthOffset64For(108, hasTypeObjectField: false));
        Assert.Equal(0x128UL, MemoryResolver.TypeHierarchyDepthOffset64For(112, hasTypeObjectField: false));
        Assert.Equal(0x130UL, MemoryResolver.TypeHierarchyDepthOffset64For(112, hasTypeObjectField: true));
    }

    [Fact]
    public void Recover_MatchesV108OffsetsOnlyWhenConfigured()
    {
        var insV108 = Assemble(a =>
        {
            var fail = a.CreateLabel();
            MovTypeInfo(a, Register.R8);
            a.mov(r9, __qword_ptr[rdx]);
            a.movzx(eax, __byte_ptr[r8 + 0x128]);
            a.cmp(__byte_ptr[r9 + 0x128], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xA8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.mov(rax, rdx);
            a.ret();
            a.Label(ref fail);
            a.xor(eax, eax);
            a.ret();
        });

        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.Win64;
            using var image = new TestImage();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            Func<ulong, MetadataUsage?> usage = va =>
                va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 42) : null;

            var wrongOffsets = new BlockGraph(insV108, reg, tryGetUsage: usage);
            Assert.Empty(wrongOffsets.TypeTestBranches);

            var v108Graph = new BlockGraph(insV108, reg, tryGetUsage: usage,
                typeHierarchyOffset: MemoryResolver.TypeHierarchyOffset64For(108),
                typeHierarchyDepthOffset: MemoryResolver.TypeHierarchyDepthOffset64For(108, hasTypeObjectField: false));
            Assert.Single(v108Graph.TypeTestBranches);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void Recover_MatchesSysVSequence()
    {
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            MovTypeInfo(a, Register.R8);
            a.mov(r9, __qword_ptr[rsi]);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.movzx(ecx, al);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.mov(rax, rsi);
            a.ret();
            a.Label(ref fail);
            a.xor(eax, eax);
            a.ret();
        });

        var prevAbi = ArgumentLocations.Abi;
        try
        {
            ArgumentLocations.Abi = NativeAbi.SysV;
            using var image = new TestImage();
            var reg = Il2CppRegistration.CreateEmptyForTest(new VirtualReader(image));
            var graph = new BlockGraph(ins, reg, tryGetUsage: va =>
                va == TypeInfoVa ? new MetadataUsage(va, MetadataUsageKind.TypeInfo, 42) : null);
            Assert.Single(graph.TypeTestBranches);
        }
        finally
        {
            ArgumentLocations.Abi = prevAbi;
        }
    }

    [Fact]
    public void InlinedTypeTestRecovery_HierarchyLoadBeforeIndexWidening_Matches()
    {
        // Swapped core: hierarchy load ahead of the depth widening.
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.mov(rcx, __qword_ptr[r9 + 0xC8]);
            a.movzx(edx, al);
            a.cmp(__qword_ptr[rcx + rdx * 8 - 8], r8);
            a.jne(fail);
            a.mov(eax, 1);
            a.Label(ref fail);
            a.ret();
        });
        var graph = MakeGraph(ins);
        var jneIdx = FindMnemonic(ins, Mnemonic.Jne);
        Assert.True(graph.TypeTestBranches.TryGetValue(jneIdx, out var ttb));
        Assert.Equal(Register.RDX, ttb.Object);
        Assert.False(ttb.BranchOnSuccess);

        // Negative: hierarchy load clobbers the depth register before the
        // widening reads it, so the index is not the target depth.
        Assert.Empty(MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(eax, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], al);
            a.jb(fail);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.movzx(edx, al);
            a.cmp(__qword_ptr[rax + rdx * 8 - 8], r8);
            a.jne(fail);
            a.Label(ref fail);
            a.ret();
        })).TypeTestBranches);
    }

    [Fact]
    public void InlinedTypeTestRecovery_DuplicatedCmovTails_ResultAndNegatives()
    {
        // Positive: jne-fail where both successors carry the same
        // flag/cmov tail, differing only in the flag constant.
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(ecx, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], cl);
            a.jb(fail);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.movzx(ecx, cl);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.xor(eax, eax);
            a.mov(cl, 1);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
            a.Label(ref fail);
            a.xor(eax, eax);
            a.xor(cl, cl);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
        });
        var graph = MakeGraph(ins);
        var cmovIdx = FindMnemonic(ins, Mnemonic.Cmovne);
        Assert.True(graph.TypeTestResults.TryGetValue(cmovIdx, out var result));
        Assert.Equal(Register.RAX, result.Destination);
        Assert.Equal(Register.RDX, result.Object);
        Assert.Empty(graph.TypeTestBranches);
        // Core, branch, and the fail tail are elided; only the result cmov
        // and the returns remain.
        Assert.Contains(FindMnemonic(ins, Mnemonic.Jne), graph.Elided);
        Assert.Contains(ins.Count - 2, graph.Elided);

        // Negative: fail tail sets the flag too (both paths would return
        // the object) — not an isinst result, branch form only.
        var bothSet = MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(ecx, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], cl);
            a.jb(fail);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.movzx(ecx, cl);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.xor(eax, eax);
            a.mov(cl, 1);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
            a.Label(ref fail);
            a.xor(eax, eax);
            a.mov(cl, 1);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
        }));
        Assert.Empty(bothSet.TypeTestResults);
        Assert.NotEmpty(bothSet.TypeTestBranches);

        // Negative: fail tail cmov source is a different register.
        var wrongSource = MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(ecx, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], cl);
            a.jb(fail);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.movzx(ecx, cl);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.xor(eax, eax);
            a.mov(cl, 1);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
            a.Label(ref fail);
            a.xor(eax, eax);
            a.xor(cl, cl);
            a.test(cl, cl);
            a.cmovne(rax, rbx);
            a.ret();
        }));
        Assert.Empty(wrongSource.TypeTestResults);
    }

    [Fact]
    public void InlinedTypeTestRecovery_JoinedCmovTail_ResultAndNegative()
    {
        // Positive: success sets the flag and jumps to the shared tail;
        // fail clears it and falls into the same tail.
        var ins = Assemble(a =>
        {
            var fail = a.CreateLabel();
            var join = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(ecx, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], cl);
            a.jb(fail);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.movzx(ecx, cl);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.mov(cl, 1);
            a.jmp(join);
            a.Label(ref fail);
            a.xor(cl, cl);
            a.Label(ref join);
            a.xor(eax, eax);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
        });
        var graph = MakeGraph(ins);
        var cmovIdx = FindMnemonic(ins, Mnemonic.Cmovne);
        Assert.True(graph.TypeTestResults.TryGetValue(cmovIdx, out var result));
        Assert.Equal(Register.RAX, result.Destination);
        Assert.Equal(Register.RDX, result.Object);
        Assert.Empty(graph.TypeTestBranches);

        // Negative: fail path also sets the flag.
        var bothSet = MakeGraph(Assemble(a =>
        {
            var fail = a.CreateLabel();
            var join = a.CreateLabel();
            a.mov(r9, __qword_ptr[rdx]);
            MovTypeInfo(a, Register.R8);
            a.movzx(ecx, __byte_ptr[r8 + 0x130]);
            a.cmp(__byte_ptr[r9 + 0x130], cl);
            a.jb(fail);
            a.mov(rax, __qword_ptr[r9 + 0xC8]);
            a.movzx(ecx, cl);
            a.cmp(__qword_ptr[rax + rcx * 8 - 8], r8);
            a.jne(fail);
            a.mov(cl, 1);
            a.jmp(join);
            a.Label(ref fail);
            a.mov(cl, 1);
            a.Label(ref join);
            a.xor(eax, eax);
            a.test(cl, cl);
            a.cmovne(rax, rdx);
            a.ret();
        }));
        Assert.Empty(bothSet.TypeTestResults);
        Assert.NotEmpty(bothSet.TypeTestBranches);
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
