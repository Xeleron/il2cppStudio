using System.Buffers.Binary;

namespace Il2CppStudio.Core.Binary;

/// <summary>One catch clause of a try block: handler (funclet) entry and catch-object slot displacement.</summary>
public sealed record X64CatchClause(uint HandlerRva, int CatchObjectDisplacement, uint TypeDescriptorRva, uint Adjectives);

/// <summary>One try block: state range [TryLow, TryHigh], catch state ceiling, and its catch clauses in order.</summary>
public sealed record X64TryBlock(int TryLow, int TryHigh, int CatchHigh, IReadOnlyList<X64CatchClause> Catches);

/// <summary>One unwind action: cleanup funclet entered when unwinding to a state.</summary>
public sealed record X64UnwindAction(int ToState, uint ActionRva);

/// <summary>One instruction-pointer to exception-state mapping entry.</summary>
public sealed record X64IpState(uint IpRva, int State);

/// <summary>
/// Parsed MSVC C++ exception metadata (FuncInfo) for one x64 function: try blocks
/// with catch funclets, unwind actions, and the IP-to-state map. This is the
/// authoritative protected-range evidence for exception-region recovery; it says
/// where handlers live, never what managed type a catch handles (that typing is
/// in the handler code, so no catch type is claimed here).
/// </summary>
public sealed record X64ExceptionInfo(
    int MaxState,
    IReadOnlyList<X64TryBlock> TryBlocks,
    IReadOnlyList<X64UnwindAction> UnwindActions,
    IReadOnlyList<X64IpState> IpStates)
{
    /// <summary>Every catch funclet entry RVA, in try-block then clause order.</summary>
    public IEnumerable<uint> CatchFuncletRvas =>
        TryBlocks.SelectMany(t => t.Catches).Select(c => c.HandlerRva).Where(r => r != 0);
}

/// <summary>
/// Bounds-checked parser for the classic FuncInfo layout (magics 0x19930520-22).
/// Every count and RVA is validated against the supplied reader; any deviation
/// (compressed newer layout, truncated table, implausible count) declines with
/// null rather than guessing, so callers keep their honest residue.
/// </summary>
public static class X64ExceptionInfoParser
{
    // Classic FuncInfo magics; the table offsets used here are common to all three.
    private static bool IsFuncInfoMagic(uint magic) => (magic & 0x1FFFFFFF) is >= 0x19930520 and <= 0x19930522;
    private const int MaxStates = 4096;
    private const int MaxTryBlocks = 512;
    private const int MaxCatchesPerBlock = 64;
    private const int MaxIpEntries = 65536;

    /// <param name="readRva">Reads exactly <c>count</c> bytes at an RVA, or null when out of image.</param>
    /// <param name="funcInfoRva">RVA of the FuncInfo structure (the unwind handler data).</param>
    public static X64ExceptionInfo? TryParse(Func<uint, int, byte[]?> readRva, uint funcInfoRva)
    {
        var header = readRva(funcInfoRva, 40);
        if (header is null) return null;
        if (!IsFuncInfoMagic(U32(header, 0))) return null;
        var maxState = I32(header, 4);
        var unwindMapRva = U32(header, 8);
        var tryBlockCount = U32(header, 12);
        var tryBlockMapRva = U32(header, 16);
        var ipMapCount = U32(header, 20);
        var ipToStateMapRva = U32(header, 24);
        if (maxState is < 0 or > MaxStates) return null;
        if (tryBlockCount > MaxTryBlocks || ipMapCount > MaxIpEntries) return null;
        if (tryBlockCount > 0 && tryBlockMapRva == 0) return null;
        if (ipMapCount > 0 && ipToStateMapRva == 0) return null;
        if (maxState > 0 && unwindMapRva == 0) return null;

        var unwindActions = new List<X64UnwindAction>();
        if (maxState > 0)
        {
            var map = readRva(unwindMapRva, maxState * 8);
            if (map is null) return null;
            for (var i = 0; i < maxState; i++)
                unwindActions.Add(new X64UnwindAction(I32(map, i * 8), U32(map, i * 8 + 4)));
        }

        var tryBlocks = new List<X64TryBlock>();
        if (tryBlockCount > 0)
        {
            var map = readRva(tryBlockMapRva, (int)tryBlockCount * 20);
            if (map is null) return null;
            for (var i = 0; i < tryBlockCount; i++)
            {
                var at = i * 20;
                var tryLow = I32(map, at);
                var tryHigh = I32(map, at + 4);
                var catchHigh = I32(map, at + 8);
                var catchCount = I32(map, at + 12);
                var handlerArrayRva = U32(map, at + 16);
                if (tryLow < 0 || tryHigh < tryLow || catchHigh < tryHigh
                    || catchHigh > maxState || catchCount is < 0 or > MaxCatchesPerBlock
                    || catchCount > 0 && handlerArrayRva == 0)
                    return null;
                var catches = new List<X64CatchClause>();
                if (catchCount > 0)
                {
                    var handlers = readRva(handlerArrayRva, catchCount * 16);
                    if (handlers is null) return null;
                    for (var c = 0; c < catchCount; c++)
                    {
                        var h = c * 16;
                        catches.Add(new X64CatchClause(
                            HandlerRva: U32(handlers, h + 12),
                            CatchObjectDisplacement: I32(handlers, h + 8),
                            TypeDescriptorRva: U32(handlers, h + 4),
                            Adjectives: U32(handlers, h)));
                    }
                }
                tryBlocks.Add(new X64TryBlock(tryLow, tryHigh, catchHigh, catches));
            }
        }

        var ipStates = new List<X64IpState>();
        if (ipMapCount > 0)
        {
            var map = readRva(ipToStateMapRva, (int)ipMapCount * 8);
            if (map is null) return null;
            for (var i = 0; i < ipMapCount; i++)
            {
                var state = I32(map, i * 8 + 4);
                if (state < -1 || state > maxState) return null;
                ipStates.Add(new X64IpState(U32(map, i * 8), state));
            }
        }

        return new X64ExceptionInfo(maxState, tryBlocks, unwindActions, ipStates);
    }

    private static uint U32(byte[] bytes, int offset) =>
        BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset, 4));

    private static int I32(byte[] bytes, int offset) =>
        BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(offset, 4));
}
