using Iced.Intel;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

public class FunctionFingerprintTests
{
    private static List<Instruction> Decode(byte[] code, ulong ip)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), ip);
        var list = new List<Instruction>();
        while (decoder.IP < ip + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return list;
    }

    // mov [rcx],dx; mov [rcx+2],r8w; ret  — the 4-byte struct-ctor leaf shape.
    private static readonly byte[] StructCtorLeaf = [0x66, 0x89, 0x11, 0x66, 0x44, 0x89, 0x41, 0x02, 0xC3];

    [Fact]
    public void IdenticalLeafBodiesAtDifferentAddressesHaveEqualFingerprints()
    {
        var a = Decode(StructCtorLeaf, 0x180001000UL);
        var b = Decode(StructCtorLeaf, 0x180002000UL);

        Assert.Equal(FunctionFingerprint.Compute(a, 0x180001000UL, 0x180001009UL),
                     FunctionFingerprint.Compute(b, 0x180002000UL, 0x180002009UL));
    }

    [Fact]
    public void ByteStoreOfRegisterToDifferentGlobalsHasDifferentFingerprints()
    {
        // mov [rip+0x100], al; ret  vs  mov [rip+0x200], al; ret -- a real static byte field
        // store is part of the computation, not an initialization guard flag.
        var a = Decode([0x88, 0x05, 0x00, 0x01, 0x00, 0x00, 0xC3], 0x180001000UL);
        var b = Decode([0x88, 0x05, 0x00, 0x02, 0x00, 0x00, 0xC3], 0x180001000UL);

        Assert.NotEqual(FunctionFingerprint.Compute(a, 0x180001000UL, 0x180001007UL),
                        FunctionFingerprint.Compute(b, 0x180001000UL, 0x180001007UL));
    }

    [Fact]
    public void GuardFlagByteCompareMatchesAcrossPrivateFlags()
    {
        // cmp byte ptr [rip+disp], 0; ret -- each copy owns a private guard flag.
        var a = Decode([0x80, 0x3D, 0x00, 0x01, 0x00, 0x00, 0x00, 0xC3], 0x180001000UL);
        var b = Decode([0x80, 0x3D, 0x00, 0x02, 0x00, 0x00, 0x00, 0xC3], 0x180001000UL);

        Assert.Equal(FunctionFingerprint.Compute(a, 0x180001000UL, 0x180001008UL),
                     FunctionFingerprint.Compute(b, 0x180001000UL, 0x180001008UL));
    }

    [Fact]
    public void CodeAfterTrapPaddingIsStillFingerprinted()
    {
        // mov eax, 1; int3; mov eax, 2; ret  vs  mov eax, 1; int3; mov eax, 3; ret
        var a = Decode([0xB8, 0x01, 0x00, 0x00, 0x00, 0xCC, 0xB8, 0x02, 0x00, 0x00, 0x00, 0xC3], 0x180001000UL);
        var b = Decode([0xB8, 0x01, 0x00, 0x00, 0x00, 0xCC, 0xB8, 0x03, 0x00, 0x00, 0x00, 0xC3], 0x180001000UL);

        Assert.NotEqual(FunctionFingerprint.Compute(a, 0x180001000UL, 0x18000100CUL),
                        FunctionFingerprint.Compute(b, 0x180001000UL, 0x18000100CUL));
    }

    [Fact]
    public void DifferentLeafBodiesHaveDifferentFingerprints()
    {
        // mov [rcx],dx; mov [rcx+2],r8w  vs  mov [rcx],dx; mov [rcx+4],r8w; ret — different displacement.
        var other = Decode([0x66, 0x89, 0x11, 0x66, 0x44, 0x89, 0x41, 0x04, 0xC3], 0x180001000UL);
        var leaf = Decode(StructCtorLeaf, 0x180001000UL);

        Assert.NotEqual(FunctionFingerprint.Compute(leaf, 0x180001000UL, 0x180001009UL),
                        FunctionFingerprint.Compute(other, 0x180001000UL, 0x180001009UL));
    }
}
