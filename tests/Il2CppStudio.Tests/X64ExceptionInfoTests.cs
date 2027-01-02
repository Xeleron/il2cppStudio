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

    // Compressed FuncInfo4 image: language data at 0x80 points at FuncInfo
    // 0x100 (header 0x38: unwind + try-block maps, EHs), unwind map 0x200,
    // try map 0x300, catch map 0x380, IP map 0x400. Function begin 0x1000.
    private static byte[] FuncInfo4Image(byte header = 0x38, byte secondUnwindType = 0x30)
    {
        var bytes = new byte[0x600];
        void U32(int at, uint v) => BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(at, 4), v);
        U32(0x80, 0x100);
        bytes[0x100] = header;
        U32(0x101, 0x200); U32(0x105, 0x300); U32(0x109, 0x400);
        // Unwind map: 3 entries. Entry 0 destructor (handler 0x9000, object
        // offset 40), entry 1 no handler chaining to entry 0, entry 2 no
        // handler chaining to entry 0.
        bytes[0x200] = 0x06;              // count 3
        bytes[0x201] = 0x0A;              // type 5: destructor, prev distance 1
        U32(0x202, 0x9000);
        bytes[0x206] = 0x50;              // object offset 40
        bytes[0x207] = secondUnwindType;  // type 24: none, prev distance 6
        bytes[0x208] = 0x38;              // type 28: none, prev distance 7
        // Try map: 1 block, states [0,0], catch ceiling 2, catch map 0x380.
        bytes[0x300] = 0x02; bytes[0x301] = 0x00; bytes[0x302] = 0x00; bytes[0x303] = 0x04;
        U32(0x304, 0x380);
        // Catch map: 1 clause, flags 8, type 0xA000, catch-object offset 32,
        // handler 0x8000, one continuation at function begin + 0x120.
        bytes[0x380] = 0x02; bytes[0x381] = 0x17; bytes[0x382] = 0x10;
        U32(0x383, 0xA000);
        bytes[0x387] = 0x40;
        U32(0x388, 0x8000);
        bytes[0x38C] = 0x81; bytes[0x38D] = 0x04;   // compressed 0x120
        // IP map: 3 entries, deltas 16/32/16, states 0/1/2.
        bytes[0x400] = 0x06;
        bytes[0x401] = 0x20; bytes[0x402] = 0x00;
        bytes[0x403] = 0x40; bytes[0x404] = 0x02;
        bytes[0x405] = 0x20; bytes[0x406] = 0x04;
        return bytes;
    }

    [Fact]
    public void CleanupAbiDistinguishesFrameHandlersFromDestructors()
    {
        var image = FuncInfo4Image();
        Assert.False(X64ExceptionInfoParser.TryParse(Reader(image), 0x100, 0x1000)!.UnwindActions[0].IsFrameHandler);
        image[0x201] = 0x0E; // frame handler, previous offset 0
        image[0x206] = 0x28; // no object offset, previous distance 5
        image[0x207] = 0x30;
        Assert.True(X64ExceptionInfoParser.TryParse(Reader(image), 0x100, 0x1000)!.UnwindActions[0].IsFrameHandler);
    }

    [Fact]
    public void ParsesCompressedFuncInfo4ThroughLanguageData()
    {
        var info = X64ExceptionInfoParser.TryParseLanguageData(
            Reader(FuncInfo4Image()), 0x80, funcBeginRva: 0x1000);
        Assert.NotNull(info);
        Assert.Equal(2, info.MaxState);
        Assert.Equal(3, info.UnwindActions.Count);
        Assert.Equal((-1, 0x9000u), (info.UnwindActions[0].ToState, info.UnwindActions[0].ActionRva));
        Assert.Equal(0, info.UnwindActions[1].ToState);
        Assert.Equal(0, info.UnwindActions[2].ToState);
        var block = Assert.Single(info.TryBlocks);
        Assert.Equal((0, 0, 2), (block.TryLow, block.TryHigh, block.CatchHigh));
        var clause = Assert.Single(block.Catches);
        Assert.Equal(0x8000u, clause.HandlerRva);
        Assert.Equal(32, clause.CatchObjectDisplacement);
        Assert.Equal(0xA000u, clause.TypeDescriptorRva);
        Assert.Equal(8u, clause.Adjectives);
        Assert.Equal([0x1120u], clause.ContinuationRvas!.ToArray());
        Assert.Equal([0x1010u, 0x1030u, 0x1040u], info.IpStates.Select(s => s.IpRva).ToArray());
        // Stored IP states are biased by one; decoded states are -1/0/1 and
        // the try block [0,0] protects the middle range.
        Assert.Equal([-1, 0, 1], info.IpStates.Select(s => s.State).ToArray());
        Assert.Equal([(0x1030u, 0x1040u)], info.ProtectedRanges(block).ToArray());
    }

    [Fact]
    public void DeclinesSeparatedReservedScopeTableAndBrokenPrevLink()
    {
        Assert.Null(X64ExceptionInfoParser.TryParseLanguageData(
            Reader(FuncInfo4Image(header: 0x3A)), 0x80, 0x1000));
        Assert.Null(X64ExceptionInfoParser.TryParseLanguageData(
            Reader(FuncInfo4Image(header: 0xB8)), 0x80, 0x1000));
        Assert.Null(X64ExceptionInfoParser.TryParseLanguageData(
            Reader(FuncInfo4Image(secondUnwindType: 0x34)), 0x80, 0x1000));
        var scope = FuncInfo4Image();
        BinaryPrimitives.WriteUInt32LittleEndian(scope.AsSpan(0x80, 4), 2);
        Assert.Null(X64ExceptionInfoParser.TryParseLanguageData(Reader(scope), 0x80, 0x1000));
        // Classic layout also arrives through the language-data pointer.
        var classic = Image();
        BinaryPrimitives.WriteUInt32LittleEndian(classic.AsSpan(0x80, 4), 0x100);
        Assert.NotNull(X64ExceptionInfoParser.TryParseLanguageData(Reader(classic), 0x80, 0x1000));
        // Compressed layout stored inline at the handler-data address.
        Assert.NotNull(X64ExceptionInfoParser.TryParseLanguageData(
            Reader(FuncInfo4Image()), 0x100, 0x1000));
    }
}
