using Iced.Intel;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic byte fixtures for the helper body-shape proofs: cast-with-depth,
/// class-init-returns-klass and bounded struct copy. Negative fixtures pin the
/// declines that keep IsInst shapes, heap-writing bodies and outside-window
/// copies out of the proven families.
/// </summary>
public class HelperBodyShapeTests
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

    private static byte[] Nops(int n) => Enumerable.Repeat((byte)0x90, n).ToArray();

    // Synthetic castclass(obj, klass, depth) shape: reads [rcx], zero-extends r8w, three calls,
    // result test, klass flag gate, cached-pointer compare, throw tail, ret.
    private static byte[] CastBody(bool nullReturn = false, bool heapStore = false) =>
    [
        0x48, 0x8B, 0x39,                         // mov rdi, [rcx]
        0x41, 0x0F, 0xB7, 0xF0,                   // movzx esi, r8w
        0xE8, 0, 0, 0, 0,                         // call assignability
        0x48, 0x85, 0xC0,                         // test rax, rax
        0xF6, 0x87, 0x36, 0x01, 0x00, 0x00, 0x10, // test byte [rdi+0x136], 0x10
        0x48, 0x39, 0x43, 0x10,                   // cmp [rbx+0x10], rax
        0xE8, 0, 0, 0, 0,                         // call slow path
        0xE8, 0, 0, 0, 0,                         // call throw helper
        0xCC,                                     // int3
        ..(nullReturn ? new byte[] { 0x31, 0xC0 } : Nops(2)),        // xor eax,eax / nop nop
        ..(heapStore ? new byte[] { 0x48, 0x89, 0x18 } : Nops(3)),  // mov [rax], rbx / nops
        ..Nops(6),
        0xC3,                                     // ret
    ];

    [Fact]
    public void CastWithDepthBodyIsProven()
    {
        Assert.True(RuntimeHelperMap.IsCastClassWithDepthInstructions(Decode(CastBody())));
    }

    [Fact]
    public void CastBodyWithNullReturnDeclines()
    {
        // A zeroed return path is the IsInst shape: failing must yield null, not throw, so
        // classifying it as castclass would fabricate the throw.
        Assert.False(RuntimeHelperMap.IsCastClassWithDepthInstructions(Decode(CastBody(nullReturn: true))));
    }

    [Fact]
    public void CastBodyWithHeapStoreDeclines()
    {
        Assert.False(RuntimeHelperMap.IsCastClassWithDepthInstructions(Decode(CastBody(heapStore: true))));
    }

    [Fact]
    public void ClassInitReturnsKlassBodyIsProven()
    {
        byte[] code =
        [
            0x48, 0x89, 0xCB,                         // mov rbx, rcx
            0xE8, 0, 0, 0, 0,                         // call initialiser
            0x48, 0x83, 0xBB, 0xD8, 0, 0, 0, 0,       // cmp qword [rbx+0xD8], 0
            0x48, 0x89, 0xD8,                         // mov rax, rbx
            0xE8, 0, 0, 0, 0,                         // call throw helper
            0xCC,                                     // int3
            ..Nops(3),
            0xC3,                                     // ret
        ];
        Assert.True(RuntimeHelperMap.IsClassInitReturnsKlassInstructions(Decode(code)));
    }

    [Fact]
    public void ClassInitReturnsKlassLoadAndTestBodyIsProven()
    {
        // The slot is loaded into ecx (the exception handle the throw tail consumes)
        // and tested in place instead of compared in memory.
        byte[] code =
        [
            0x53,                                     // push rbx
            0x48, 0x83, 0xEC, 0x20,                   // sub rsp, 0x20
            0x48, 0x89, 0xCB,                         // mov rbx, rcx
            0xE8, 0, 0, 0, 0,                         // call initialiser
            0x8B, 0x8B, 0xD8, 0, 0, 0,                // mov ecx, [rbx+0xD8]
            0x85, 0xC9,                               // test ecx, ecx
            0x75, 0x0A,                               // jne throw tail
            0x48, 0x89, 0xD8,                         // mov rax, rbx
            0x48, 0x83, 0xC4, 0x20,                   // add rsp, 0x20
            0x5B,                                     // pop rbx
            0xC3,                                     // ret
            0xE8, 0, 0, 0, 0,                         // call throw helper
            0xCC,                                     // int3
        ];
        Assert.True(RuntimeHelperMap.IsClassInitReturnsKlassInstructions(Decode(code)));
    }

    [Fact]
    public void ClassInitLoadTestingAnotherRegisterDeclines()
    {
        // The loaded slot is never the value tested, so the check proves nothing
        // about the cctor-exception slot.
        byte[] code =
        [
            0x53, 0x48, 0x83, 0xEC, 0x20,
            0x48, 0x89, 0xCB,                         // mov rbx, rcx
            0xE8, 0, 0, 0, 0,                         // call initialiser
            0x8B, 0x8B, 0xD8, 0, 0, 0,                // mov ecx, [rbx+0xD8]
            0x85, 0xD2,                               // test edx, edx
            0x75, 0x0A,
            0x48, 0x89, 0xD8,
            0x48, 0x83, 0xC4, 0x20,
            0x5B, 0xC3,
            0xE8, 0, 0, 0, 0, 0xCC,
        ];
        Assert.False(RuntimeHelperMap.IsClassInitReturnsKlassInstructions(Decode(code)));
    }

    [Theory]
    // sub ecx,edx; mov eax,ecx; ret
    [InlineData("29D189C8C3", 4)]
    // sub rcx,rdx; mov rax,rcx; ret
    [InlineData("4829D14889C8C3", 8)]
    // sub edx,ecx; mov eax,edx; ret — reversed operands decline
    [InlineData("29CA89D0C3", 0)]
    // sub ecx,edx; mov rax,rcx; ret — width disagreement declines
    [InlineData("29D14889C8C3", 0)]
    public void CheckedSubtractBodyWidths(string hex, int expectedWidth)
    {
        var proven = RuntimeHelperMap.IsCheckedSubtractInstructions(
            Decode(Convert.FromHexString(hex)), Il2CppStudio.Core.Lifting.NativeAbi.Win64, out var width);
        Assert.Equal(expectedWidth != 0, proven);
        Assert.Equal(expectedWidth, width);
    }

    [Theory]
    // mov eax,r8d; lock cmpxchg [rcx],edx; cmovne r8d,eax; mov eax,r8d; ret
    [InlineData("418BC0F00FB111440F45C0418BC0C3", "CompareExchange", 4)]
    // mov rax,r8; lock cmpxchg [rcx],rdx; cmovne r8,rax; mov rax,r8; ret
    [InlineData("4C89C0F0480FB1114C0F45C04C89C0C3", "CompareExchange", 8)]
    // xchg edx,[rcx]; mov eax,edx; ret
    [InlineData("871189D0C3", "Exchange", 4)]
    // mov eax,edx; lock xadd [rcx],eax; add eax,edx; ret
    [InlineData("89D0F00FC10101D0C3", "Add", 4)]
    // mov eax,1; lock xadd [rcx],eax; inc eax; ret
    [InlineData("B801000000F00FC101FFC0C3", "Increment", 4)]
    // mov eax,-1; lock xadd [rcx],eax; dec eax; ret
    [InlineData("B8FFFFFFFFF00FC101FFC8C3", "Decrement", 4)]
    // xor eax,eax; lock xadd [rcx],rax; ret
    [InlineData("31C0F0480FC101C3", "Read", 8)]
    // mov eax,edx; xadd [rcx],eax; add eax,edx; ret — missing lock prefix declines
    [InlineData("89D00FC10101D0C3", "", 0)]
    // mov eax,2; lock xadd [rcx],eax; inc eax; ret — wrong step declines
    [InlineData("B802000000F00FC101FFC0C3", "", 0)]
    public void InterlockedIntegerBodyShapes(string hex, string expectedOp, int expectedWidth)
    {
        var proven = RuntimeHelperMap.IsInterlockedIntegerInstructions(
            Decode(Convert.FromHexString(hex)), out var op, out var width);
        Assert.Equal(expectedOp.Length != 0, proven);
        Assert.Equal(expectedOp, op);
        Assert.Equal(expectedWidth, width);
    }

    [Fact]
    public void StructCopyBySizeBodyIsProven()
    {
        byte[] code =
        [
            0x48, 0x89, 0xC8,       // mov rax, rcx
            0x49, 0x83, 0xF8, 0x0F, // cmp r8, 0xF
            0x77, 0x00,             // ja +0
            0x41, 0xFF, 0xE1,       // jmp r9
            0x4C, 0x8B, 0x02,       // mov r8, [rdx]
            0x4C, 0x89, 0x00,       // mov [rax], r8
            0x8B, 0x4A, 0x08,       // mov ecx, [rdx+8]
            0x89, 0x48, 0x08,       // mov [rax+8], ecx
            ..Nops(4),
            0xC3, 0xC3, 0xC3,       // ret x3 (size cases)
        ];
        Assert.True(RuntimeHelperMap.IsStructCopyBySizeInstructions(Decode(code)));
    }

    [Fact]
    public void StructCopyTouchingOutsideWindowDeclines()
    {
        byte[] code =
        [
            0x48, 0x89, 0xC8, 0x49, 0x83, 0xF8, 0x0F, 0x77, 0x00, 0x41, 0xFF, 0xE1,
            0x4C, 0x8B, 0x02, 0x4C, 0x89, 0x00,
            0x8B, 0x4A, 0x20,       // mov ecx, [rdx+0x20] -- outside the 16-byte window
            0x89, 0x48, 0x08,
            ..Nops(4),
            0xC3, 0xC3, 0xC3,
        ];
        Assert.False(RuntimeHelperMap.IsStructCopyBySizeInstructions(Decode(code)));
    }
}
