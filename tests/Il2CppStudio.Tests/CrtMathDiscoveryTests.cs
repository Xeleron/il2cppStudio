using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic body-shape contracts for CRT math discovery on stripped builds:
/// each matcher must prove its function from entry constants and argument
/// shape, and decline the neighbouring shapes it could be confused with
/// (floor vs ceil direction, modf's out-pointer store, sin vs cos entry,
/// powf's packed argument pair, ties-to-even vs ties-away rounding).
/// </summary>
public sealed class CrtMathDiscoveryTests
{
    private static List<Instruction> Decode64(params byte[] code)
    {
        var list = new List<Instruction>();
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), 0x1_0000_0000);
        while (decoder.IP < 0x1_0000_0000UL + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return list;
    }

    [Fact]
    public void Modf_RequiresOutPointerStore()
    {
        // mov rcx, 7FFFFFFFFFFFFFFFh; mov rcx, 4340000000000000h;
        // mov rcx, 7FF0000000000000h; movsd [rdx], xmm0; subsd xmm1, xmm2; ret
        var modf = Decode64(
            0x48, 0xB9, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F,
            0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x43,
            0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xF0, 0x7F,
            0xF2, 0x0F, 0x11, 0x02,
            0xF2, 0x0F, 0x5C, 0xCA,
            0xC3);
        Assert.True(CrtMathDiscovery.TryMatchModfDouble(modf));

        // Same thresholds without the out-pointer store is the floor/ceil
        // family, not modf.
        var noStore = Decode64(
            0x48, 0xB9, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F,
            0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x40, 0x43,
            0x48, 0xB9, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xF0, 0x7F,
            0xF2, 0x0F, 0x5C, 0xCA,
            0xC3);
        Assert.False(CrtMathDiscovery.TryMatchModfDouble(noStore));
    }

    [Fact]
    public void SoftwareFloorCeil_DirectionIsTheAdjustSign()
    {
        // cmp eax, 4B800000h; cmp eax, 3F800000h; shr eax, 17h; addss xmm0, [rip]; ret
        var ceil = Decode64(
            0x3D, 0x00, 0x00, 0x80, 0x4B,
            0x3D, 0x00, 0x00, 0x80, 0x3F,
            0xC1, 0xE8, 0x17,
            0xF3, 0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00,
            0xC3);
        Assert.True(CrtMathDiscovery.TryMatchSoftwareFloorCeil(ceil, out var ceilName));
        Assert.Equal("ceilf", ceilName);

        var floor = Decode64(
            0x3D, 0x00, 0x00, 0x80, 0x4B,
            0x3D, 0x00, 0x00, 0x80, 0x3F,
            0xC1, 0xE8, 0x17,
            0xF3, 0x0F, 0x5C, 0x05, 0x00, 0x00, 0x00, 0x00,
            0xC3);
        Assert.True(CrtMathDiscovery.TryMatchSoftwareFloorCeil(floor, out var floorName));
        Assert.Equal("floorf", floorName);

        // Both directions in one window (neighbouring body or a rounding
        // body) declines instead of guessing.
        var both = Decode64(
            0x3D, 0x00, 0x00, 0x80, 0x4B,
            0x3D, 0x00, 0x00, 0x80, 0x3F,
            0xC1, 0xE8, 0x17,
            0xF3, 0x0F, 0x58, 0x05, 0x00, 0x00, 0x00, 0x00,
            0xF3, 0x0F, 0x5C, 0x05, 0x00, 0x00, 0x00, 0x00,
            0xC3);
        Assert.False(CrtMathDiscovery.TryMatchSoftwareFloorCeil(both, out _));
    }

    [Fact]
    public void PowSingle_RequiresPackedArgumentPair()
    {
        // punpckldq xmm1, xmm0; cvtps2pd xmm0, xmm1; cmp r9d, 3F880000h;
        // cmp eax, 7F800000h; ret
        var pow = Decode64(
            0x66, 0x0F, 0x62, 0xC8,
            0x0F, 0x5A, 0xC1,
            0x41, 0x81, 0xF9, 0x00, 0x00, 0x88, 0x3F,
            0x3D, 0x00, 0x00, 0x80, 0x7F,
            0xC3);
        Assert.True(CrtMathDiscovery.TryMatchPowSingle(pow));

        // Widening each argument separately is a different two-argument
        // function; without the pack it declines.
        var unpacked = Decode64(
            0xF3, 0x0F, 0x5A, 0xC0,
            0xF3, 0x0F, 0x5A, 0xC9,
            0x41, 0x81, 0xF9, 0x00, 0x00, 0x88, 0x3F,
            0x3D, 0x00, 0x00, 0x80, 0x7F,
            0xC3);
        Assert.False(CrtMathDiscovery.TryMatchPowSingle(unpacked));
    }

    private static List<Instruction> TrigEntry(int constantLoads)
    {
        // mov rax, 3FE921FB54442D18h (pi/4); cvtss2sd xmm0, xmm0;
        // then constantLoads copies of movsd xmm4, [rip+0]; ret
        var bytes = new List<byte>
        {
            0x48, 0xB8, 0x18, 0x2D, 0x44, 0x54, 0xFB, 0x21, 0xE9, 0x3F,
            0xF3, 0x0F, 0x5A, 0xC0,
        };
        for (var i = 0; i < constantLoads; i++)
            bytes.AddRange(new byte[] { 0xF2, 0x0F, 0x10, 0x25, 0x00, 0x00, 0x00, 0x00 });
        bytes.Add(0xC3);
        return Decode64(bytes.ToArray());
    }

    private static Func<ulong, ulong?> Constants(params ulong[] values)
    {
        var queue = new Queue<ulong>(values);
        return _ => queue.Count > 0 ? queue.Dequeue() : null;
    }

    [Fact]
    public void TrigSingle_SinAndCosEntriesSeparate()
    {
        var sin = TrigEntry(2);
        Assert.True(CrtMathDiscovery.TryMatchTrigSingle(sin,
            Constants(0x3FC5555555555555UL, 0x3F81111111111111UL), win32: false, out var sinName));
        Assert.Equal("sinf", sinName);

        var cos = TrigEntry(2);
        Assert.True(CrtMathDiscovery.TryMatchTrigSingle(cos,
            Constants(0x3FE45F306DC9C883UL, 0x3FF921FB54400000UL), win32: false, out var cosName));
        Assert.Equal("cosf", cosName);

        // The cos body contains the sin polynomial for odd quadrants, so a
        // lone 1/6 constant does not decline the cos reading.
        var cosWithSinPoly = TrigEntry(3);
        Assert.True(CrtMathDiscovery.TryMatchTrigSingle(cosWithSinPoly,
            Constants(0x3FE45F306DC9C883UL, 0x3FF921FB54400000UL, 0x3FC5555555555555UL),
            win32: false, out var cosWithSinName));
        Assert.Equal("cosf", cosWithSinName);

        // Cos range-reduction constants plus the sin small-argument
        // threshold is the sin entry shape without its polynomial proof:
        // it declines rather than reading as cos.
        var sinEntryNoPoly = Decode64(
            0x48, 0xB8, 0x18, 0x2D, 0x44, 0x54, 0xFB, 0x21, 0xE9, 0x3F,   // mov rax, pi/4
            0x48, 0xB8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x20, 0x3F,   // mov rax, 3F20000000000000h
            0xF3, 0x0F, 0x5A, 0xC0,                                       // cvtss2sd xmm0, xmm0
            0xF2, 0x0F, 0x10, 0x25, 0x00, 0x00, 0x00, 0x00,
            0xF2, 0x0F, 0x10, 0x25, 0x00, 0x00, 0x00, 0x00,
            0xC3);
        Assert.False(CrtMathDiscovery.TryMatchTrigSingle(sinEntryNoPoly,
            Constants(0x3FE45F306DC9C883UL, 0x3FF921FB54400000UL),
            win32: false, out _));
    }

    [Fact]
    public void XmmArgsSetBefore_StopsAtInterveningCall()
    {
        // movss xmm1, [rip+0]; movaps xmm0, xmm6; call next; call target
        // The xmm1 write set up the first call's second argument; the
        // volatile register does not survive it, so it is no evidence
        // the second call takes two float arguments.
        var afterCall = Decode64(
            0xF3, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00,
            0x0F, 0x28, 0xC6,
            0xE8, 0x00, 0x00, 0x00, 0x00,
            0xE8, 0x00, 0x00, 0x00, 0x00);
        var (xmm0, xmm1) = CallSiteScanner.XmmArgsSetBefore(afterCall, afterCall.Count - 1);
        Assert.False(xmm0);
        Assert.False(xmm1);

        // Without the intervening call both writes are this call's setup.
        var direct = Decode64(
            0xF3, 0x0F, 0x10, 0x0D, 0x00, 0x00, 0x00, 0x00,
            0x0F, 0x28, 0xC6,
            0xE8, 0x00, 0x00, 0x00, 0x00);
        var (direct0, direct1) = CallSiteScanner.XmmArgsSetBefore(direct, direct.Count - 1);
        Assert.True(direct0);
        Assert.True(direct1);
    }

    [Theory]
    [InlineData("roundf_even", 2.5, 2.0)]
    [InlineData("roundf_even", 3.5, 4.0)]
    [InlineData("roundf_even", -2.5, -2.0)]
    [InlineData("roundf", 2.5, 3.0)]
    public void RoundEven_IsTiesToEvenNotAwayFromZero(string name, double a, double expected)
    {
        var (module, _, _) = SyntheticIl.NewContext();
        var expr = CrtMath.BuildFromDoubleArgs(name,
            new Expr[] { new FloatExpr(a, false) }, module.CorLibTypeFactory);
        Assert.NotNull(expr);
        Assert.Equal(expected, Assert.IsType<double>(SyntheticIl.Evaluate(expr)));
    }
}
