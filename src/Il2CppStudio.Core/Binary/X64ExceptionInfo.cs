using System.Buffers.Binary;

namespace Il2CppStudio.Core.Binary;

/// <summary>One catch clause of a try block: handler (funclet) entry and catch-object slot displacement.</summary>
public sealed record X64CatchClause(uint HandlerRva, int CatchObjectDisplacement, uint TypeDescriptorRva, uint Adjectives,
    IReadOnlyList<uint>? ContinuationRvas = null);

/// <summary>One try block: state range [TryLow, TryHigh], catch state ceiling, and its catch clauses in order.</summary>
public sealed record X64TryBlock(int TryLow, int TryHigh, int CatchHigh, IReadOnlyList<X64CatchClause> Catches);

/// <summary>One unwind action: cleanup funclet entered when unwinding to a state.</summary>
public sealed record X64UnwindAction(int ToState, uint ActionRva)
{
    // Only FH4 kind 3 establishes the parent frame ABI. Destructor
    // entries pass an object, even when their target looks identical.
    public bool IsFrameHandler { get; init; }
}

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

    /// <summary>
    /// Instruction ranges whose exception state lies inside <paramref name="block"/>'s
    /// try state range, derived from the IP-to-state map: each map entry covers
    /// [its IP, next entry's IP). The final entry's end is unknown and reported
    /// as its start. Attribution only; no region is emitted from this alone.
    /// </summary>
    public IReadOnlyList<(uint StartRva, uint EndRva)> ProtectedRanges(X64TryBlock block)
    {
        var ranges = new List<(uint, uint)>();
        for (var i = 0; i < IpStates.Count; i++)
        {
            if (IpStates[i].State < block.TryLow || IpStates[i].State > block.TryHigh) continue;
            var end = i + 1 < IpStates.Count ? IpStates[i + 1].IpRva : IpStates[i].IpRva;
            if (ranges.Count > 0 && ranges[^1].Item2 == IpStates[i].IpRva)
                ranges[^1] = (ranges[^1].Item1, end);
            else
                ranges.Add((IpStates[i].IpRva, end));
        }
        return ranges;
    }
}

/// <summary>
/// Bounds-checked parser for MSVC C++ exception metadata: the classic FuncInfo
/// layout (magics 0x19930520-22) and the compressed FuncInfo4 layout (header
/// byte: catch-funclet/separated/BBT/unwind-map/try-block-map/EHs/noexcept
/// bits, RVA table fields, trailing-ones compressed integers in the tables).
/// Every count and RVA is validated against the supplied reader; any deviation
/// (separated layout, truncated table, implausible count, broken unwind
/// prev-link chain) declines with null rather than guessing, so callers keep
/// their honest residue.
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
    /// <param name="funcInfoRva">RVA of the FuncInfo structure itself.</param>
    /// <param name="funcBeginRva">Function begin RVA; FuncInfo4 IP-map deltas and
    /// catch continuation offsets are relative to it. Zero leaves IP entries as
    /// cumulative offsets and declines relative continuations.</param>
    public static X64ExceptionInfo? TryParse(Func<uint, int, byte[]?> readRva, uint funcInfoRva,
        uint funcBeginRva = 0)
    {
        var header = readRva(funcInfoRva, 4);
        if (header is null) return null;
        if (!IsFuncInfoMagic(U32(header, 0)))
            return TryParseFuncInfo4(readRva, funcInfoRva, funcBeginRva);
        header = readRva(funcInfoRva, 40);
        if (header is null) return Fail("classic-header");
        var maxState = I32(header, 4);
        var unwindMapRva = U32(header, 8);
        var tryBlockCount = U32(header, 12);
        var tryBlockMapRva = U32(header, 16);
        var ipMapCount = U32(header, 20);
        var ipToStateMapRva = U32(header, 24);
        if (maxState is < 0 or > MaxStates) return Fail("classic-max-state");
        if (tryBlockCount > MaxTryBlocks || ipMapCount > MaxIpEntries) return Fail("classic-counts");
        if (tryBlockCount > 0 && tryBlockMapRva == 0) return Fail("classic-try-rva");
        if (ipMapCount > 0 && ipToStateMapRva == 0) return Fail("classic-ip-rva");
        if (maxState > 0 && unwindMapRva == 0) return Fail("classic-unwind-rva");

        var unwindActions = new List<X64UnwindAction>();
        if (maxState > 0)
        {
            var map = readRva(unwindMapRva, maxState * 8);
            if (map is null) return Fail("classic-unwind-map");
            for (var i = 0; i < maxState; i++)
                unwindActions.Add(new X64UnwindAction(I32(map, i * 8), U32(map, i * 8 + 4)));
        }

        var tryBlocks = new List<X64TryBlock>();
        if (tryBlockCount > 0)
        {
            var map = readRva(tryBlockMapRva, (int)tryBlockCount * 20);
            if (map is null) return Fail("classic-try-map");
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
                    return Fail("classic-try-entry");
                var catches = new List<X64CatchClause>();
                if (catchCount > 0)
                {
                    var handlers = readRva(handlerArrayRva, catchCount * 16);
                    if (handlers is null) return Fail("classic-handler-array");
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
            if (map is null) return Fail("classic-ip-map");
            for (var i = 0; i < ipMapCount; i++)
            {
                var state = I32(map, i * 8 + 4);
                if (state < -1 || state > maxState) return Fail("classic-ip-state");
                ipStates.Add(new X64IpState(U32(map, i * 8), state));
            }
        }

        return new X64ExceptionInfo(maxState, tryBlocks, unwindActions, ipStates);
    }


    private static X64ExceptionInfo? Fail(string stage)
    {
        Diagnostics.ShapeCounters.Hit($"eh-parse-decline:{stage}");
        return null;
    }

    /// <summary>
    /// Parses the language-specific handler data of a C++ exception handler:
    /// its first dword is the RVA of the FuncInfo (classic or compressed).
    /// Other handler families (structured-exception scope tables, whose first
    /// dword is a small count) decline, as does any table failing validation.
    /// </summary>
    public static X64ExceptionInfo? TryParseLanguageData(
        Func<uint, int, byte[]?> readRva, uint handlerDataRva, uint funcBeginRva)
    {
        var first = readRva(handlerDataRva, 8);
        if (first is null) return null;
        var funcInfoRva = U32(first, 0);
        // Some handler wrappers store the classic FuncInfo inline instead of
        // pointing at it; its magic is unambiguous evidence.
        if (IsFuncInfoMagic(funcInfoRva))
        {
            Diagnostics.ShapeCounters.Hit("eh-stage:parsed-direct-classic");
            return TryParse(readRva, handlerDataRva, funcBeginRva);
        }
        // A scope-table count or other small value is not a FuncInfo pointer.
        if (funcInfoRva < 0x100) return null;
        if (TryParse(readRva, funcInfoRva, funcBeginRva) is { } parsed) return parsed;
        // Cookie-checking wrappers prefix the FuncInfo pointer with a cookie
        // offset dword; the second dword is then the pointer. Both parses are
        // fully bounds-validated, so a wrong guess still declines.
        var second = U32(first, 4);
        if (second >= 0x100 && TryParse(readRva, second, funcBeginRva) is { } wrapped)
        {
            Diagnostics.ShapeCounters.Hit("eh-stage:parsed-wrapped");
            return wrapped;
        }
        // The handler-data segment reference can land two bytes before the
        // language-data dword (inside the handler RVA that precedes it); the
        // FuncInfo pointer is then the dword two bytes later. Fully validated
        // like every other form, so a wrong offset still declines.
        var shifted = readRva(handlerDataRva + 2, 4);
        if (shifted is not null && U32(shifted, 0) >= 0x100
            && TryParse(readRva, U32(shifted, 0), funcBeginRva) is { } shiftedParsed)
        {
            Diagnostics.ShapeCounters.Hit("eh-stage:parsed-shifted");
            return shiftedParsed;
        }
        // Some wrappers store the compressed FuncInfo inline as well. This is
        // tried last and only accepted when every table validates, so pointer
        // bytes that merely resemble a header still decline.
        if ((first[0] & (Fh4HasUnwindMap | Fh4HasTryBlockMap)) != 0
            && TryParseFuncInfo4(readRva, handlerDataRva, funcBeginRva) is { } direct)
        {
            Diagnostics.ShapeCounters.Hit("eh-stage:parsed-direct-compressed");
            return direct;
        }
        return null;
    }

    // FuncInfo4 header bits.
    private const int Fh4IsCatchFunclet = 0x01;
    private const int Fh4IsSeparated = 0x02;
    private const int Fh4Bbt = 0x04;
    private const int Fh4HasUnwindMap = 0x08;
    private const int Fh4HasTryBlockMap = 0x10;
    // 0x20 EHs and 0x40 noexcept carry no extra fields.
    private const int Fh4Reserved = 0x80;

    private static X64ExceptionInfo? TryParseFuncInfo4(
        Func<uint, int, byte[]?> readRva, uint funcInfoRva, uint funcBeginRva)
    {
        var cursor = new Cursor(readRva, funcInfoRva);
        if (!cursor.TryByte(out var header)) return Fail("header");
        // Separated layout relocates the IP map through the function table;
        // without that proof the protected ranges would be guessed, so decline.
        if ((header & (Fh4Reserved | Fh4IsSeparated)) != 0) return Fail("header-bits");
        if ((header & Fh4Bbt) != 0 && !cursor.TryCompressed(out _)) return Fail("bbt");
        uint unwindMapRva = 0, tryBlockMapRva = 0;
        if ((header & Fh4HasUnwindMap) != 0 && !cursor.TryRva(out unwindMapRva)) return Fail("unwind-rva");
        if ((header & Fh4HasTryBlockMap) != 0 && !cursor.TryRva(out tryBlockMapRva)) return Fail("try-rva");
        if (!cursor.TryRva(out var ipMapRva)) return Fail("ip-rva");
        if ((header & Fh4IsCatchFunclet) != 0 && !cursor.TryCompressed(out _)) return Fail("frame");

        var unwindActions = new List<X64UnwindAction>();
        var unwindCount = 0;
        if (unwindMapRva != 0)
        {
            var map = new Cursor(readRva, unwindMapRva);
            if (!map.TryCompressed(out var count) || count > MaxStates) return Fail("unwind-count");
            unwindCount = (int)count;
            var entryOffsets = new List<long> { 0 };
            for (var i = 0; i < count; i++)
            {
                var entryOffset = map.Offset;
                if (!map.TryCompressed(out var type)) return Fail("unwind-type");
                // Low two bits: 0 no handler, 1/2 destructor (handler + object
                // frame offset), 3 frame handler. The rest is the byte distance
                // back to the previous state entry (0 = map start sentinel).
                var prevOffset = entryOffset - (long)(type >> 2);
                var toState = entryOffsets.IndexOf(prevOffset) - 1;
                if (toState < -1) return Fail("unwind-prev");
                uint actionRva = 0;
                switch (type & 3)
                {
                    case 1:
                    case 2:
                        if (!map.TryRva(out actionRva) || !map.TryCompressed(out _)) return Fail("unwind-action");
                        break;
                    case 3:
                        if (!map.TryRva(out actionRva)) return Fail("unwind-action");
                        break;
                }
                unwindActions.Add(new X64UnwindAction(toState, actionRva) { IsFrameHandler = (type & 3) == 3 });
                entryOffsets.Add(entryOffset);
            }
        }

        var tryBlocks = new List<X64TryBlock>();
        if (tryBlockMapRva != 0)
        {
            var map = new Cursor(readRva, tryBlockMapRva);
            if (!map.TryCompressed(out var count) || count > MaxTryBlocks) return Fail("try-count");
            for (var i = 0; i < count; i++)
            {
                if (!map.TryCompressed(out var tryLow) || !map.TryCompressed(out var tryHigh)
                    || !map.TryCompressed(out var catchHigh) || !map.TryRva(out var catchMapRva))
                    return Fail("try-entry");
                if (tryHigh < tryLow || catchHigh < tryHigh || catchHigh > MaxStates) return Fail("try-states");
                var catches = ParseCatchMap4(readRva, catchMapRva, funcBeginRva);
                if (catches is null) return Fail("catch-map");
                tryBlocks.Add(new X64TryBlock((int)tryLow, (int)tryHigh, (int)catchHigh, catches));
            }
        }

        var ipStates = new List<X64IpState>();
        {
            var map = new Cursor(readRva, ipMapRva);
            if (!map.TryCompressed(out var count) || count > MaxIpEntries) return Fail("ip-count");
            long ip = funcBeginRva;
            for (var i = 0; i < count; i++)
            {
                if (!map.TryCompressed(out var delta) || !map.TryCompressed(out var state)) return Fail("ip-entry");
                ip += delta;
                if (ip > uint.MaxValue || state > MaxStates
                    || unwindCount > 0 && state > unwindCount)
                    return Fail("ip-state");
                // Stored IP-map states are biased by one: 0 is outside every
                // region (classic state -1), and a try block's protected IPs
                // carry its try-high state plus one.
                ipStates.Add(new X64IpState((uint)ip, (int)state - 1));
            }
        }

        return new X64ExceptionInfo(
            unwindCount > 0 ? unwindCount - 1 : 0, tryBlocks, unwindActions, ipStates);
    }

    private static List<X64CatchClause>? ParseCatchMap4(
        Func<uint, int, byte[]?> readRva, uint catchMapRva, uint funcBeginRva)
    {
        var map = new Cursor(readRva, catchMapRva);
        if (!map.TryCompressed(out var count) || count > MaxCatchesPerBlock) return null;
        var catches = new List<X64CatchClause>();
        for (var i = 0; i < count; i++)
        {
            if (!map.TryByte(out var header)) return null;
            // Bits: 0 flags present, 1 type descriptor present, 2 catch-object
            // offset present, 3 separated continuations, 4-5 continuation
            // count (0x10 one, 0x20 two; 0x30 is not a valid encoding).
            if ((header & 0xC0) != 0 || (header & 0x30) == 0x30) return null;
            uint adjectives = 0, typeRva = 0, offset = 0;
            if ((header & 0x01) != 0 && !map.TryCompressed(out adjectives)) return null;
            if ((header & 0x02) != 0 && !map.TryRva(out typeRva)) return null;
            if ((header & 0x04) != 0 && !map.TryCompressed(out offset)) return null;
            if (!map.TryRva(out var handlerRva) || handlerRva == 0) return null;
            var continuations = new List<uint>();
            var continuationCount = (header & 0x30) switch { 0x10 => 1, 0x20 => 2, _ => 0 };
            for (var c = 0; c < continuationCount; c++)
            {
                if ((header & 0x08) != 0)
                {
                    if (!map.TryRva(out var absolute)) return null;
                    continuations.Add(absolute);
                }
                else
                {
                    if (funcBeginRva == 0 || !map.TryCompressed(out var relative)) return null;
                    continuations.Add(funcBeginRva + relative);
                }
            }
            catches.Add(new X64CatchClause(handlerRva, (int)offset, typeRva, adjectives,
                continuations.Count > 0 ? continuations : null));
        }
        return catches;
    }

    /// <summary>Sequential bounds-checked reader over an RVA-addressed image.</summary>
    private sealed class Cursor(Func<uint, int, byte[]?> readRva, uint startRva)
    {
        private byte[] _buffer = [];
        private long _bufferStart = -1;
        public long Offset { get; private set; }

        public bool TryByte(out byte value)
        {
            value = 0;
            if (_bufferStart < 0 || Offset < _bufferStart || Offset >= _bufferStart + _buffer.Length)
            {
                var chunk = readRva((uint)(startRva + Offset), 1024)
                    ?? readRva((uint)(startRva + Offset), 1);
                if (chunk is null || chunk.Length == 0) return false;
                _buffer = chunk;
                _bufferStart = Offset;
            }
            value = _buffer[Offset - _bufferStart];
            Offset++;
            return true;
        }

        public bool TryRva(out uint value)
        {
            value = 0;
            for (var i = 0; i < 4; i++)
            {
                if (!TryByte(out var b)) return false;
                value |= (uint)b << (8 * i);
            }
            return value != 0;
        }

        /// <summary>
        /// Trailing-ones compressed unsigned integer: the count of low set bits
        /// in the first byte gives the extra byte count, and the value is the
        /// little-endian integer shifted right past those tag bits. The escape
        /// form (low five bits set) is followed by a full 32-bit value.
        /// </summary>
        public bool TryCompressed(out uint value)
        {
            value = 0;
            if (!TryByte(out var first)) return false;
            if ((first & 1) == 0) { value = (uint)(first >> 1); return true; }
            if ((first & 3) == 1)
            {
                if (!TryByte(out var b1)) return false;
                value = (uint)((first >> 2) | (b1 << 6));
                return true;
            }
            if ((first & 7) == 3)
            {
                if (!TryByte(out var b1) || !TryByte(out var b2)) return false;
                value = (uint)((first >> 3) | (b1 << 5) | (b2 << 13));
                return true;
            }
            if ((first & 15) == 7)
            {
                if (!TryByte(out var b1) || !TryByte(out var b2) || !TryByte(out var b3)) return false;
                value = (uint)((first >> 4) | (b1 << 4) | (b2 << 12) | (b3 << 20));
                return true;
            }
            if ((first & 31) != 15) return false;
            for (var i = 0; i < 4; i++)
            {
                if (!TryByte(out var b)) return false;
                value |= (uint)b << (8 * i);
            }
            return true;
        }
    }

    private static uint U32(byte[] bytes, int offset) =>
        BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(offset, 4));

    private static int I32(byte[] bytes, int offset) =>
        BinaryPrimitives.ReadInt32LittleEndian(bytes.AsSpan(offset, 4));
}
