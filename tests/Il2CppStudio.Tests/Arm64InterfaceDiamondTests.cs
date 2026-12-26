using AsmArm64;
using Il2CppStudio.Core.Lifting.Arm64;
using Arm64Block = Il2CppStudio.Core.Lifting.Arm64.Arm64Block;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic ARM64 interface-offset diamond shapes: hand-encoded words
/// only. The classic form (pair load at the call block head) and the
/// variant form (vtable-base add, interleaved GOT loads, pair load,
/// exact receiver restore, blr or tail br) collapse when every proof
/// leg holds; slot disagreement, an adjustor delta, a clobbered
/// receiver register, a missing restore, a cache-compare
/// prefix, and a call register that is not the pair's first lane all
/// decline so the native shape stays visible residue.
/// </summary>
public sealed class Arm64InterfaceDiamondTests
{
    private const uint Ret = 0xD65F03C0;

    // Header: ldrh w9,[x8,#304]; cbz w9,slow
    private static readonly uint[] Header = [0x79426109, 0x34000049];

    // Loop init: add x10,x8,#176; b loopHead
    private static readonly uint[] LoopInit = [0x9102C10A, 0x14000002];

    // Loop head: ldr x11,[x10]; cmp x11,x1; b.eq fast  (x1 = interface)
    private static readonly uint[] LoopHead = [0xF940014B, 0xEB01017F, 0x54000040];

    // Loop tail: add x10,x10,#16; subs w9,w9,#1; b.ne loopHead
    private static readonly uint[] LoopTail = [0x9100414A, 0x71000529, 0x54FFFFC1];

    // Fast (found): ldrsw x12,[x10,#8]; add x19,x8,x12; b call
    private static readonly uint[] Fast = [0xB980094C, 0x8B0C0113, 0x14000002];

    // Fast with slot byte offset folded in: ...; add x19,x19,#32; b call
    private static readonly uint[] FastSlot2 = [0xB980094C, 0x8B0C0113, 0x91008273, 0x14000002];

    // Slow: mov w2,#2; bl helper
    private static readonly uint[] SlowSlot2 = [0x52800042, 0x94000004];

    // Variant call: add x0,x19,#312; adrp x16,0; ldr x16,[x16];
    // ldp x17,x3,[x0]; mov x0,x20; mov x1,x21; blr x17; ret
    private static readonly uint[] VariantCall =
        [0x9104E260, 0x90000010, 0xF9400210, 0xA9400C11, 0xAA1403E0, 0xAA1503E1, 0xD63F0220, Ret];

    private static (List<Arm64Insn> Insns, List<Arm64Block> Blocks,
        Arm64Block Header, Arm64Block Call) Build(
        uint[]? slow = null, uint[]? fast = null, uint[]? call = null)
    {
        var parts = new[]
        {
            Header, slow ?? SlowSlot2, LoopInit, LoopHead,
            fast ?? FastSlot2, LoopTail, call ?? VariantCall,
        };
        var words = parts.SelectMany(p => p).ToArray();
        var insns = words.Select((w, i) =>
            new Arm64Insn(0x1000UL + (ulong)(4 * i), Arm64Instruction.Decode(w))).ToList();
        var blocks = new Arm64Block[parts.Length];
        var at = 0;
        for (var i = 0; i < parts.Length; i++)
        {
            blocks[i] = new Arm64Block(at, 0x1000UL + (ulong)(4 * at)) { End = at + parts[i].Length };
            at += parts[i].Length;
        }
        var (hdr, slowB, init, head, fastB, tail, callB) =
            (blocks[0], blocks[1], blocks[2], blocks[3], blocks[4], blocks[5], blocks[6]);
        hdr.Successors.Add(slowB);
        hdr.Successors.Add(init);
        slowB.Successors.Add(callB);
        init.Successors.Add(head);
        head.Successors.Add(fastB);
        head.Successors.Add(tail);
        fastB.Successors.Add(callB);
        tail.Successors.Add(head);
        tail.Successors.Add(slowB);
        return (insns, [.. blocks], hdr, callB);
    }

    private static Arm64InterfaceCall? Collapse(
        uint[]? slow = null, uint[]? fast = null, uint[]? call = null)
    {
        var (insns, blocks, hdr, callB) = Build(slow, fast, call);
        Arm64Lifter.CollapseInterfaceDiamonds(insns, blocks);
        if (callB.InterfaceCall is null)
        {
            // Declined: the header still branches to the slow path.
            Assert.Equal(2, hdr.Successors.Count);
            Assert.Null(hdr.InterfaceRedirect);
            return null;
        }
        Assert.Same(callB, Assert.Single(hdr.Successors));
        Assert.Same(callB, hdr.InterfaceRedirect);
        return callB.InterfaceCall;
    }

    [Fact]
    public void VariantDiamond_Blr_Collapses()
    {
        var ic = Collapse();
        Assert.NotNull(ic);
        Assert.Equal(1, ic.IfaceReg);
        Assert.Equal(2, ic.Slot);
        Assert.Equal(17, ic.CallReg);
        Assert.Equal(20, ic.ReceiverReg);
        Assert.False(ic.IsTail);
        Assert.NotEqual(0UL, ic.SkipAddVa);
        Assert.True(ic.SkipLdpVa > ic.SkipAddVa);
    }

    [Fact]
    public void VariantDiamond_TailBr_Collapses()
    {
        // Same variant ending in br x17 instead of blr x17; ret.
        var call = VariantCall[..^2].Concat([0xD61F0220u]).ToArray();
        var ic = Collapse(call: call);
        Assert.NotNull(ic);
        Assert.True(ic.IsTail);
        Assert.Equal(2, ic.Slot);
        Assert.Equal(20, ic.ReceiverReg);
    }

    [Fact]
    public void ClassicDiamond_Collapses()
    {
        // ldp x17,x3,[x0]; blr x17; ret, with slot 0 on both paths.
        var ic = Collapse(
            slow: [0x52800002, 0x94000004],
            fast: Fast,
            call: [0xA9400C11, 0xD63F0220, Ret]);
        Assert.NotNull(ic);
        Assert.Equal(0, ic.Slot);
        Assert.Equal(-1, ic.ReceiverReg);
        Assert.Equal(0UL, ic.SkipAddVa);
        Assert.False(ic.IsTail);
    }

    [Fact]
    public void VariantDiamond_CallRegisterCopy_Collapses()
    {
        // ...; mov x0,x20; mov x18,x17; blr x18; ret
        var call = VariantCall[..^3].Concat([0xAA1103F2u, 0xD63F0240u, Ret]).ToArray();
        var ic = Collapse(call: call);
        Assert.NotNull(ic);
        Assert.Equal(18, ic.CallReg);
    }

    [Fact]
    public void SlotMismatch_FastOffsetDisagreesWithSlow_Declines()
    {
        // Fast folds #48 (slot 3 byte offset); slow carries slot 2.
        var fast = new uint[] { 0xB980094C, 0x8B0C0113, 0x9100C273, 0x14000002 };
        Assert.Null(Collapse(fast: fast));
    }

    [Fact]
    public void SlotMismatch_PairDisplacementDisagreesWithSlow_Declines()
    {
        // ldp x17,x3,[x0,#16] names slot 1; slow carries slot 2 and the
        // fast path folds nothing.
        var call = VariantCall.ToArray();
        call[3] = 0xA9410C11;
        Assert.Null(Collapse(fast: Fast, call: call));
    }

    [Fact]
    public void SlotAmbiguous_LoneFastByteOffset_Declines()
    {
        // No slow immediate to cross-check a lone #32 fast offset: slot
        // index and slot byte offset cannot be told apart.
        Assert.Null(Collapse(slow: [0x94000004]));
    }

    [Fact]
    public void AdjustorDeltaOnRestore_Declines()
    {
        // add x0,x20,#16 instead of the exact mov x0,x20 restore: an
        // unexplained receiver delta (adjustor / boxing offset).
        var call = VariantCall.ToArray();
        call[4] = 0x91004280;
        Assert.Null(Collapse(call: call));
    }

    [Fact]
    public void MissingRestore_Declines()
    {
        // Variant without mov x0,x20: x0 still holds the vtable base.
        var call = VariantCall.Where((_, i) => i != 4).ToArray();
        Assert.Null(Collapse(call: call));
    }

    [Fact]
    public void GotLoadReusingInterfaceRegister_Collapses()
    {
        // ldr x1,[x16] reuses the interface identity register after the
        // loop compare; the marker is captured at call-block entry, so
        // identity survives the reuse (as it does the mov x1,x21
        // argument move in the positive variant).
        var call = VariantCall.ToArray();
        call[2] = 0xF9400201;
        Assert.NotNull(Collapse(call: call));
    }

    [Fact]
    public void GotLoadClobberingReceiverRegister_Declines()
    {
        // ldr x20,[x16] overwrites the receiver before its restore.
        var call = VariantCall.ToArray();
        call[2] = 0xF9400214;
        Assert.Null(Collapse(call: call));
    }

    [Fact]
    public void CacheComparePrefix_Declines()
    {
        // A cached-dispatch compare before the pair load is not the
        // measured diamond variant; it stays residue until measured.
        var call = new uint[] { 0x9104E260, 0xEB08021F }
            .Concat(VariantCall.Skip(1)).ToArray();
        Assert.Null(Collapse(call: call));
    }

    [Fact]
    public void CallRegisterNotPairLane_Declines()
    {
        // blr x18 with no copy from the pair's first lane x17.
        var call = VariantCall.ToArray();
        call[6] = 0xD63F0240;
        Assert.Null(Collapse(call: call));
    }

    [Fact]
    public void ConflictingSlowSlots_Decline()
    {
        // mov w2,#2; mov w2,#3; bl helper: two slot claims, no winner.
        Assert.Null(Collapse(slow: [0x52800042, 0x52800062, 0x94000004]));
    }
}
