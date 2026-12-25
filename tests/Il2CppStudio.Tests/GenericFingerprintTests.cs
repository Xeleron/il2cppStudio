using Iced.Intel;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: the normalized abstract fingerprint for generic-spec
/// copies. Normalization merges only instantiation/translation-unit detail (frame setup,
/// register allocation, branch offsets, signedness and width variants a type argument
/// selects between); computation-bearing detail (small immediates, field displacement at
/// level 1, instruction family) still distinguishes bodies. The shape is a definition
/// hypothesis only — attribution still requires self-spec, rgctx-chain, or rebinding
/// proof, and ambiguity declines.
/// </summary>
public class GenericFingerprintTests
{
    private static List<Instruction> Decode(byte[] code, ulong ip = 0x180001000UL)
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

    private static string Norm(byte[] code, int level = 1, bool bag = false)
    {
        var ins = Decode(code);
        return GenericSpecCopyMatcher.NormalizedPrint(null, null, ins,
            0x180001000UL, 0x180001000UL + (ulong)code.Length, level, bag);
    }

    [Fact]
    public void FrameSetupAndRegisterAllocationAreDropped()
    {
        // push rbx; sub rsp,0x28; mov eax,1; add rsp,0x28; pop rbx; ret
        var framed = new byte[] { 0x53, 0x48, 0x83, 0xEC, 0x28, 0xB8, 1, 0, 0, 0, 0x48, 0x83, 0xC4, 0x28, 0x5B, 0xC3 };
        // mov ecx,1; ret
        var leaf = new byte[] { 0xB9, 1, 0, 0, 0, 0xC3 };
        Assert.Equal(Norm(leaf), Norm(framed));
    }

    [Fact]
    public void SignednessVariantsMerge()
    {
        // cmp eax,edx; jl +0; movzx eax,byte ptr [rcx]; ret
        var unsigned = new byte[] { 0x3B, 0xC2, 0x7C, 0x00, 0x0F, 0xB6, 0x01, 0xC3 };
        // cmp ecx,esi; jb +0; movsx eax,byte ptr [rdx]; ret
        var signed = new byte[] { 0x3B, 0xCE, 0x72, 0x00, 0x0F, 0xBE, 0x02, 0xC3 };
        Assert.Equal(Norm(unsigned), Norm(signed));
    }

    [Fact]
    public void ZeroingAndIncrementIdiomsMerge()
    {
        // xor eax,eax; ret  ==  mov eax,0; ret
        Assert.Equal(Norm([0xB8, 0, 0, 0, 0, 0xC3]), Norm([0x31, 0xC0, 0xC3]));
        // test eax,eax; ret  ==  cmp eax,0; ret
        Assert.Equal(Norm([0x83, 0xF8, 0x00, 0xC3]), Norm([0x85, 0xC0, 0xC3]));
        // inc eax; ret  ==  add eax,1; ret
        Assert.Equal(Norm([0x83, 0xC0, 0x01, 0xC3]), Norm([0xFF, 0xC0, 0xC3]));
    }

    [Fact]
    public void ComputationDetailStillDistinguishes()
    {
        // Small immediates carry identity at level 1.
        Assert.NotEqual(Norm([0xB8, 1, 0, 0, 0, 0xC3]), Norm([0xB8, 2, 0, 0, 0, 0xC3]));
        // mov eax,[rcx+8]; ret  vs  mov eax,[rcx+16]; ret — field displacement at level 1,
        // merged only at level 2 where layout follows the instantiation.
        var disp8 = new byte[] { 0x8B, 0x41, 0x08, 0xC3 };
        var disp16 = new byte[] { 0x8B, 0x41, 0x10, 0xC3 };
        Assert.NotEqual(Norm(disp8), Norm(disp16));
        Assert.Equal(Norm(disp8, level: 2), Norm(disp16, level: 2));
        // addss xmm0,xmm1; ret  vs  addsd xmm0,xmm1; ret — float width merges at level 2 only.
        var single = new byte[] { 0xF3, 0x0F, 0x58, 0xC1, 0xC3 };
        var dbl = new byte[] { 0xF2, 0x0F, 0x58, 0xC1, 0xC3 };
        Assert.NotEqual(Norm(single), Norm(dbl));
        Assert.Equal(Norm(single, level: 2), Norm(dbl, level: 2));
        // Different instruction families never merge.
        Assert.NotEqual(Norm([0x83, 0xC0, 0x01, 0xC3]), Norm([0x83, 0xE8, 0x01, 0xC3])); // add vs sub
    }

    [Fact]
    public void BagIgnoresSchedulingButSequenceDoesNot()
    {
        // mov eax,1; mov edx,2; ret  vs  mov edx,2; mov eax,1; ret
        var a = new byte[] { 0xB8, 1, 0, 0, 0, 0xBA, 2, 0, 0, 0, 0xC3 };
        var b = new byte[] { 0xBA, 2, 0, 0, 0, 0xB8, 1, 0, 0, 0, 0xC3 };
        Assert.NotEqual(Norm(a), Norm(b));
        Assert.Equal(Norm(a, bag: true), Norm(b, bag: true));
    }
}
