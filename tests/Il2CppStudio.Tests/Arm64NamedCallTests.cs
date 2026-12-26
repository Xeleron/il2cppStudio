using System.Buffers.Binary;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic AAPCS64 named-call proof fixtures only: hand-encoded A64
/// words and hand-built layout shapes. No real binaries. Every proof has
/// a positive case and a negative control that must decline: a thunk
/// shape that is not a thunk, an adjustor delta that is not the object
/// header, a vtable slot outside the receiver count without a hierarchy
/// hit, a GOT displacement that cannot pair with its page, and a tail
/// branch whose frame is still open.
/// </summary>
public sealed class Arm64NamedCallTests
{
    private static byte[] Words(params uint[] words)
    {
        var bytes = new byte[words.Length * 4];
        for (var i = 0; i < words.Length; i++)
            BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(i * 4, 4), words[i]);
        return bytes;
    }

    [Fact]
    public void BranchOnlyThunkDecodesToImplementation()
    {
        // b +16
        var thunk = Arm64NamedCall.DecodeThunk(Words(0x14000004u), 0x1000);
        Assert.NotNull(thunk);
        Assert.Equal(0x1010UL, thunk.Value.ImplVa);
        Assert.Equal(0, thunk.Value.ReceiverDelta);
    }

    [Fact]
    public void LandingPadHintsBeforeThunkAreSkipped()
    {
        // bti c; paciasp; nop; b +8
        var thunk = Arm64NamedCall.DecodeThunk(
            Words(0xD503245Fu, 0xD503233Fu, 0xD503201Fu, 0x14000002u), 0x1000);
        Assert.NotNull(thunk);
        Assert.Equal(0x1014UL, thunk.Value.ImplVa);
    }

    [Fact]
    public void AdjustorThunkDecodesWithHeaderDelta()
    {
        // add x0, x0, #16; b +16
        var thunk = Arm64NamedCall.DecodeThunk(Words(0x91004000u, 0x14000004u), 0x1000);
        Assert.NotNull(thunk);
        Assert.Equal(16, thunk.Value.ReceiverDelta);
        Assert.Equal(0x1014UL, thunk.Value.ImplVa);
    }

    [Theory]
    [InlineData(0x91002000u)] // add x0, x0, #8: not the object header
    [InlineData(0x91004021u)] // add x1, x1, #16: wrong receiver register
    [InlineData(0x91004020u)] // add x0, x1, #16: source is not the receiver
    public void NonAdjustorAdjustmentDeclines(uint add)
    {
        Assert.Null(Arm64NamedCall.DecodeThunk(Words(add, 0x14000004u), 0x1000));
    }

    [Theory]
    [InlineData(0xD65F03C0u)] // ret: a real body, not a thunk
    [InlineData(0xB4000040u)] // cbz x0, +8: conditional, identity unproven
    [InlineData(0x94000004u)] // bl +16: a call, not a tail thunk
    public void NonThunkHeadDeclines(uint head)
    {
        Assert.Null(Arm64NamedCall.DecodeThunk(Words(head, 0x14000004u), 0x1000));
    }

    [Fact]
    public void SelfBranchThunkDeclines()
    {
        // b +0
        Assert.Null(Arm64NamedCall.DecodeThunk(Words(0x14000000u), 0x1000));
    }

    [Theory]
    [InlineData(0, 4, false, true)]
    [InlineData(3, 4, false, true)]
    [InlineData(4, 4, false, false)] // slot == count: outside the receiver
    [InlineData(9, 4, false, false)]
    [InlineData(9, 4, true, true)]   // hierarchy slot hit proves it
    [InlineData(-1, 4, true, false)]
    public void VTableSlotProofBounds(int slot, int count, bool hierarchy, bool expected) =>
        Assert.Equal(expected, Arm64NamedCall.SlotProven(slot, count, hierarchy));

    [Theory]
    [InlineData(0x10000UL, 0x40L, 0x10040UL, true)]
    [InlineData(0x10000UL, 0xFF8L, 0x10FF8UL, true)]
    [InlineData(0x10000UL, 0x44L, 0x10044UL, false)]  // not 8-aligned
    [InlineData(0x10000UL, 0x1000L, 0x11000UL, false)] // outside the page
    [InlineData(0x10000UL, -8L, 0xFFF8UL, false)]
    [InlineData(0x10040UL, 0L, 0x10040UL, false)]     // page not page-aligned
    [InlineData(0x10000UL, 0x40L, 0x10048UL, false)]  // slot mismatch
    public void GotPairingMustBeExact(ulong page, long disp, ulong slot, bool expected) =>
        Assert.Equal(expected, Arm64NamedCall.GotPairingExact(page, disp, slot));

    [Theory]
    [InlineData(0L, true)]
    [InlineData(-48L, false)]
    [InlineData(16L, false)]
    public void TailCallNeedsRestoredFrame(long spDelta, bool expected) =>
        Assert.Equal(expected, Arm64NamedCall.TailFrameRestored(spDelta));

    private static Arm64NamedCall.ArgShape Int => new(Arm64NamedCall.ArgClass.Int);
    private static Arm64NamedCall.ArgShape Float => new(Arm64NamedCall.ArgClass.Float);

    [Fact]
    public void EighthIntegerArgumentSpillsToStack()
    {
        var layout = Arm64NamedCall.Layout(true, new Arm64NamedCall.ArgShape[] {Int, Int, Int, Int, Int, Int, Int, Int });
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 0), layout[0]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 7), layout[7]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.Stack, 0), layout[8]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.Stack, 8), layout[9]);
    }

    [Fact]
    public void FloatParametersConsumeNoIntegerRegister()
    {
        var layout = Arm64NamedCall.Layout(false, new Arm64NamedCall.ArgShape[] {Float, Int, Float, Int });
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.VReg, 0), layout[0]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 0), layout[1]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.VReg, 1), layout[2]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 1), layout[3]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 2), layout[4]);
    }

    [Fact]
    public void HfaThatDoesNotFitWhollyGoesToStack()
    {
        var hfa = new Arm64NamedCall.ArgShape(Arm64NamedCall.ArgClass.Hfa, Count: 4, Size: 16, ElemSize: 4);
        var layout = Arm64NamedCall.Layout(false, new Arm64NamedCall.ArgShape[] {Float, Float, Float, Float, Float, Float, hfa, Int });
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.Stack, 0), layout[6]);
        Assert.Equal(Arm64NamedCall.ArgPlace.XReg, layout[7].Place);
        Assert.Equal(0, layout[7].Index);
    }

    [Fact]
    public void SixteenByteStructNeedsTwoFreeRegistersOrStack()
    {
        var s16 = new Arm64NamedCall.ArgShape(Arm64NamedCall.ArgClass.Struct, Size: 16);
        var fits = Arm64NamedCall.Layout(true, new Arm64NamedCall.ArgShape[] {Int, Int, Int, Int, Int, s16 });
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 6), fits[6]);
        var spills = Arm64NamedCall.Layout(true, new Arm64NamedCall.ArgShape[] {Int, Int, Int, Int, Int, Int, s16 });
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.Stack, 0), spills[7]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.Stack, 16), spills[8]);
    }

    [Fact]
    public void LargeStructPassesByReferenceInOneRegister()
    {
        var s24 = new Arm64NamedCall.ArgShape(Arm64NamedCall.ArgClass.Struct, Size: 24);
        var layout = Arm64NamedCall.Layout(false, new Arm64NamedCall.ArgShape[] {s24, Int });
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 0), layout[0]);
        Assert.Equal(new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, 1), layout[1]);
    }
}
