using AsmArm64;
using Il2CppStudio.Core.Lifting.Arm64;
using Arm64Block = Il2CppStudio.Core.Lifting.Arm64.Arm64Block;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic ARM64 inlined hierarchy type-test shapes: hand-encoded
/// words only. The exact two-stage walk (depth compare, hierarchy
/// entry compare, one shared fail block) annotates; every deviation
/// declines so the native shape stays visible residue.
/// </summary>
public sealed class Arm64TypeTestTests
{
    private const long Depth = 0x130;
    private const long Hierarchy = 0xC8;
    private const uint Ret = 0xD65F03C0;

    // Header: ldr x8,[x20]; ldrb w10,[x8,#304]; ldrb w9,[x1,#304];
    // cmp w10,w9; b.lo fail(+0x20)
    private static readonly uint[] Header =
        [0xF9400288, 0x3944C10A, 0x3944C029, 0x6B09015F, 0x54000103];

    // Second: ldr x8,[x8,#200]; add x8,x8,x9,lsl #3; ldur x8,[x8,#-8];
    // cmp x8,x1; b.ne fail(+0xC)
    private static readonly uint[] Second =
        [0xF9406508, 0x8B090D08, 0xF85F8108, 0xEB01011F, 0x54000061];

    private static (List<Arm64Insn> Insns, List<Arm64Block> Blocks,
        Arm64Block Header, Arm64Block Second, Arm64Block Fail) Build(
        uint[]? header = null, uint[]? second = null, bool eqForm = false)
    {
        var words = (header ?? Header).Concat(second ?? Second)
            .Concat([Ret, Ret, Ret]).ToArray();
        var insns = words.Select((w, i) =>
            new Arm64Insn(0x1000UL + (ulong)(4 * i), Arm64Instruction.Decode(w))).ToList();
        var headerBlock = new Arm64Block(0, 0x1000) { End = 5 };
        var secondBlock = new Arm64Block(5, 0x1014) { End = 10 };
        // eqForm: fail code is the fallthrough after the walk and the
        // success block sits where the fail block otherwise would.
        var success = eqForm
            ? new Arm64Block(12, 0x1030) { End = 13 }
            : new Arm64Block(10, 0x1028) { End = 11 };
        var fail = eqForm
            ? new Arm64Block(10, 0x1028) { End = 11 }
            : new Arm64Block(12, 0x1030) { End = 13 };
        headerBlock.Successors.Add(fail);
        headerBlock.Successors.Add(secondBlock);
        secondBlock.Successors.Add(fail);
        secondBlock.Successors.Add(success);
        secondBlock.Predecessors.Add(headerBlock);
        fail.Predecessors.Add(headerBlock);
        fail.Predecessors.Add(secondBlock);
        success.Predecessors.Add(secondBlock);
        return (insns, [headerBlock, secondBlock, success, fail],
            headerBlock, secondBlock, fail);
    }

    [Fact]
    public void ExactHierarchyWalk_Annotates()
    {
        var (insns, blocks, header, second, fail) = Build();
        var tests = Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy);
        var test = Assert.Single(tests);
        Assert.Equal(20, test.ObjReg);
        Assert.Equal(1, test.TargetReg);
        Assert.Equal(8, test.KlassReg);
        Assert.Equal(0x1030UL, test.FailVa);
        Assert.Equal(4, test.HeaderBranchIdx);
        Assert.Equal(5, test.SecondStartIdx);
        Assert.Same(fail, test.FailBlock);
    }

    [Fact]
    public void DepthLoadsInEitherOrder_Annotate()
    {
        var header = (uint[])[0xF9400288, 0x3944C029, 0x3944C10A, 0x6B09015F, 0x54000103];
        var (insns, blocks, headerBlock, _, _) = Build(header: header);
        Assert.Single(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void SuccessBranchForm_Annotates()
    {
        // Header b.lo to the fallthrough fail block (+0x18); second
        // stage b.eq to the success block (+0xC).
        var header = (uint[])[0xF9400288, 0x3944C10A, 0x3944C029, 0x6B09015F, 0x540000C3];
        var second = (uint[])[0xF9406508, 0x8B090D08, 0xF85F8108, 0xEB01011F, 0x54000060];
        var (insns, blocks, _, _, fail) = Build(header, second, eqForm: true);
        var test = Assert.Single(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
        Assert.Same(fail, test.FailBlock);
        Assert.NotNull(test.SuccessBlock);
        Assert.Equal(0x1030UL, test.SuccessBlock!.Va);
    }

    [Fact]
    public void AddDestinationReusingDepthRegister_Annotates()
    {
        // add x9,x8,x9,lsl #3; ldur x9,[x9,#-8]; cmp x9,x1; b.ne fail
        var second = (uint[])[0xF9406508, 0x8B090D09, 0xF85F8129, 0xEB01013F, 0x54000061];
        var (insns, blocks, _, _, _) = Build(second: second);
        var test = Assert.Single(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
        Assert.Equal(9, test.HierReg);
    }

    [Fact]
    public void DifferentFailTargets_Decline()
    {
        // b.ne +0x10 instead of +0xC: the stages fail to different blocks.
        var second = (uint[])[0xF9406508, 0x8B090D08, 0xF85F8108, 0xEB01011F, 0x54000081];
        var (insns, blocks, header, _, _) = Build(second: second);
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void ReversedDepthCompare_Declines()
    {
        // cmp w9,w10: target depth against object depth is not the test.
        var header = (uint[])[0xF9400288, 0x3944C10A, 0x3944C029, 0x6B0A013F, 0x54000103];
        var (insns, blocks, headerBlock, _, _) = Build(header: header);
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void WrongHierarchyShift_Declines()
    {
        // add x8,x8,x9,lsl #2 indexes the wrong entry size.
        var second = (uint[])[0xF9406508, 0x8B090908, 0xF85F8108, 0xEB01011F, 0x54000061];
        var (insns, blocks, header, _, _) = Build(second: second);
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void LayoutOffsetMismatch_Declines()
    {
        var (insns, blocks, _, _, _) = Build();
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth + 8, Hierarchy));
        var (insns2, blocks2, _, _, _) = Build();
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns2, blocks2, Depth, Hierarchy + 8));
    }

    [Fact]
    public void ExtraPredecessorIntoSecondStage_Declines()
    {
        var (insns, blocks, header, second, fail) = Build();
        second.Predecessors.Add(fail);
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void LiveHierarchyRegisterAfterSecondStage_Annotates()
    {
        // The hierarchy register is the descriptor register: on the
        // success path it holds exactly the target descriptor, which
        // the translator restores, so a successor read is proven.
        var (insns, blocks, _, second, _) = Build();
        second.LiveOut.Add(8);
        Assert.Single(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void LiveDepthAfterSecondStage_Declines()
    {
        var (insns, blocks, _, second, _) = Build();
        second.LiveOut.Add(9); // target depth still read by a successor
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }

    [Fact]
    public void LiveScratchIntoFailBlock_Declines()
    {
        var (insns, blocks, header, _, fail) = Build();
        fail.LiveIn.Add(9); // target depth still read on the fail path
        Assert.Empty(Arm64TypeTestRecovery.Annotate(insns, blocks, Depth, Hierarchy));
    }
}
