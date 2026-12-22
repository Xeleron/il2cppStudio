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
    public void DifferentLeafBodiesHaveDifferentFingerprints()
    {
        // mov [rcx],dx; mov [rcx+2],r8w  vs  mov [rcx],dx; mov [rcx+4],r8w; ret — different displacement.
        var other = Decode([0x66, 0x89, 0x11, 0x66, 0x44, 0x89, 0x41, 0x04, 0xC3], 0x180001000UL);
        var leaf = Decode(StructCtorLeaf, 0x180001000UL);

        Assert.NotEqual(FunctionFingerprint.Compute(leaf, 0x180001000UL, 0x180001009UL),
                        FunctionFingerprint.Compute(other, 0x180001000UL, 0x180001009UL));
    }
}
