using System.Buffers.Binary;
using Il2CppStudio.Core.Binary;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic FuncInfo images: exact try/catch/unwind/IP-state recovery, and
/// decline on bad magic, truncated tables, and implausible counts.
/// </summary>
public sealed class X64ExceptionInfoTests
{
    private static byte[] Image(uint magic = 0x19930522, int maxState = 2,
        int tryBlocks = 1, int catches = 2)
    {
        // Layout: FuncInfo at 0x100, unwind map 0x200, try map 0x300,
        // handler array 0x400, IP map 0x500.
        var bytes = new byte[0x600];
        void U32(int at, uint v) => BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), v);
        void I32(int at, int v) => BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(at, 4), v);
        U32(0x100, magic);
        I32(0x104, maxState);
        U32(0x108, 0x200);
        U32(0x10C, (uint)tryBlocks);
        U32(0x110, 0x300);
        U32(0x114, 2);          // IP map entries
        U32(0x118, 0x500);
        // Unwind map: state 0 -> cleanup 0x9000, state 1 -> none.
        I32(0x200, -1); U32(0x204, 0x9000);
        I32(0x208, 0); U32(0x20C, 0);
        // Try block: states [0,0], catch ceiling 2, handlers at 0x400.
        I32(0x300, 0); I32(0x304, 0); I32(0x308, 2);
        I32(0x30C, catches); U32(0x310, 0x400);
        // Handler clauses: adjectives, type descriptor, catch-object disp, handler.
        U32(0x400, 0); U32(0x404, 0xA000); I32(0x408, -0x40); U32(0x40C, 0x8000);
        U32(0x410, 0); U32(0x414, 0xA100); I32(0x418, -0x48); U32(0x41C, 0x8100);
        // IP map.
        U32(0x500, 0x1000); I32(0x504, 0);
        U32(0x508, 0x1010); I32(0x50C, -1);
        return bytes;
    }

    private static Func<uint, int, byte[]?> Reader(byte[] image) => (rva, count) =>
        rva + count <= image.Length ? image.AsSpan((int)rva, count).ToArray() : null;

    [Fact]
    public void ParsesTryCatchUnwindAndIpStates()
    {
        var info = X64ExceptionInfoParser.TryParse(Reader(Image()), 0x100);
        Assert.NotNull(info);
        Assert.Equal(2, info.MaxState);
        var block = Assert.Single(info.TryBlocks);
        Assert.Equal((0, 0, 2), (block.TryLow, block.TryHigh, block.CatchHigh));
        Assert.Equal(2, block.Catches.Count);
        Assert.Equal(0x8000u, block.Catches[0].HandlerRva);
        Assert.Equal(-0x40, block.Catches[0].CatchObjectDisplacement);
        Assert.Equal([0x8000u, 0x8100u], info.CatchFuncletRvas.ToArray());
        Assert.Equal(0x9000u, info.UnwindActions[0].ActionRva);
        Assert.Equal(2, info.IpStates.Count);
        Assert.Equal(-1, info.IpStates[1].State);
    }

    [Fact]
    public void DeclinesBadMagicTruncationAndImplausibleCounts()
    {
        Assert.Null(X64ExceptionInfoParser.TryParse(Reader(Image(magic: 0x19930523)), 0x100));
        Assert.Null(X64ExceptionInfoParser.TryParse(Reader(Image()), 0x5F0));
        Assert.Null(X64ExceptionInfoParser.TryParse(Reader(Image(maxState: 99999)), 0x100));
        Assert.Null(X64ExceptionInfoParser.TryParse(Reader(Image(catches: 999)), 0x100));
        Assert.Null(X64ExceptionInfoParser.TryParse((_, _) => null, 0x100));
    }
}
