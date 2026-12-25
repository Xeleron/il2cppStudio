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
