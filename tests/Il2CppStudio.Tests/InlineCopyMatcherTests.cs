using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

public class InlineCopyMatcherTests
{
    private static InlineCopyMatch Match(int methodIndex, string displayName, int specIndex = -1) =>
        new(0x1000, new NativeSymbol(0x2000, methodIndex, specIndex, displayName, null), 35);

    [Fact]
    public void TwoDistinctOriginalsWithSameFingerprintDeclineRegardlessOfOrder()
    {
        var a = Match(10, "Widget::ComputeValue");
        var b = Match(20, "Gadget::ComputeValue");

        Assert.Null(InlineCopyMatcher.ChooseOriginal([a, b]));
        Assert.Null(InlineCopyMatcher.ChooseOriginal([b, a]));
    }

    [Fact]
    public void GenericInstantiationAndDefinitionAreDistinctIdentities()
    {
        var generic = Match(1, "Widget::ComputeValue", specIndex: 3);
        var definition = Match(1, "Widget::ComputeValue");

        Assert.Null(InlineCopyMatcher.ChooseOriginal([generic, definition]));
    }

    [Fact]
    public void DuplicateEntriesForOneIdentityChooseThatIdentity()
    {
        var a = Match(10, "Widget::ComputeValue");

        Assert.Equal(a, InlineCopyMatcher.ChooseOriginal([a, a]));
    }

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

    private static bool IsWrapper(byte[] code, out ulong target)
    {
        var ins = Decode(code);
        return InlineCopyMatcher.IsSideEffectFreeForwardingWrapper(
            ins, 0x180001000UL, 0x180001000UL + (ulong)code.Length, out target);
    }

    [Fact]
    public void PureTailJumpWrapperIsAccepted()
    {
        // jmp +0x100; int3 padding
        Assert.True(IsWrapper([0xE9, 0xFB, 0x00, 0x00, 0x00, 0xCC, 0xCC], out var target));
        Assert.Equal(0x180001100UL, target);
    }

    [Fact]
    public void SaveCallRestoreWrapperIsAccepted()
    {
        // push rbx; sub rsp, 0x20; call +0x100; add rsp, 0x20; pop rbx; ret
        byte[] code = [0x53, 0x48, 0x83, 0xEC, 0x20, 0xE8, 0xF6, 0x00, 0x00, 0x00,
                       0x48, 0x83, 0xC4, 0x20, 0x5B, 0xC3];
        Assert.True(IsWrapper(code, out var target));
        Assert.Equal(0x180001100UL, target);
    }

    [Fact]
    public void WrapperWithGlobalStoreDeclines()
    {
        // mov dword ptr [rip+0x100], 1; jmp +0x100 -- a side effect the bare target does not have
        byte[] code = [0xC7, 0x05, 0x00, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00,
                       0xE9, 0xF1, 0x00, 0x00, 0x00];
        Assert.False(IsWrapper(code, out _));
    }

    [Fact]
    public void WrapperWithCounterIncrementDeclines()
    {
        // inc dword ptr [rip+0x100]; jmp +0x100
        byte[] code = [0xFF, 0x05, 0x00, 0x01, 0x00, 0x00, 0xE9, 0xF5, 0x00, 0x00, 0x00];
        Assert.False(IsWrapper(code, out _));
    }

    [Fact]
    public void WrapperRewritingAnArgumentDeclines()
    {
        // mov ecx, 5; jmp +0x100 -- the target receives a different first argument
        byte[] code = [0xB9, 0x05, 0x00, 0x00, 0x00, 0xE9, 0xF6, 0x00, 0x00, 0x00];
        Assert.False(IsWrapper(code, out _));
    }

    [Fact]
    public void WrapperSwappingArgumentsDeclines()
    {
        // mov rdx, rcx; mov rcx, rdx; jmp +0x100 -- second argument no longer holds its incoming value
        byte[] code = [0x48, 0x89, 0xCA, 0x48, 0x89, 0xD1, 0xE9, 0xF5, 0x00, 0x00, 0x00];
        Assert.False(IsWrapper(code, out _));
    }

    [Fact]
    public void WrapperRewritingTheReturnValueDeclines()
    {
        // call +0x100; xor eax, eax; ret
        byte[] code = [0xE8, 0xF6, 0x00, 0x00, 0x00, 0x31, 0xC0, 0xC3];
        Assert.False(IsWrapper(code, out _));
    }

    [Fact]
    public void WrapperClobberingACalleeSavedRegisterDeclines()
    {
        // mov rbx, rcx; jmp +0x100 -- caller's rbx is not preserved
        byte[] code = [0x48, 0x89, 0xCB, 0xE9, 0xF8, 0x00, 0x00, 0x00];
        Assert.False(IsWrapper(code, out _));
    }
}
