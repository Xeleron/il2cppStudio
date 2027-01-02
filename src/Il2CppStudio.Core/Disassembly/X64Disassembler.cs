using System.Buffers.Binary;
using System.Text;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Decoder = Iced.Intel.Decoder;

namespace Il2CppStudio.Core.Disassembly;

/// <summary>Iced <see cref="CodeReader"/> over a <see cref="ReadOnlyMemory{T}"/> slice of the mapped file (no copy).</summary>
public sealed class MemoryCodeReader(ReadOnlyMemory<byte> code) : CodeReader
{
    private ReadOnlyMemory<byte> _code = code;
    private int _pos;

    internal void Reset(ReadOnlyMemory<byte> code)
    {
        _code = code;
        _pos = 0;
    }

    public override int ReadByte() => _pos < _code.Length ? _code.Span[_pos++] : -1;
}

public sealed record DisassembledFunction(ulong StartVa, ulong EndVa, IReadOnlyList<Instruction> Instructions, bool Truncated, string? DecodeWarning = null, ulong FailedVa = 0, string? FailedBytesHex = null)
{
    // Only filled when the decoder verified the entire suffix after a return.
    internal int ReturnPaddingBytes { get; init; }

    /// <summary>
    /// Bytes in the native body that were not decoded: the part cut off by the size cap
    /// plus any undecoded suffix after an invalid opcode. Zero means the decoder read the
    /// whole bounded body or stopped only on verified padding/jump-table tails.
    /// </summary>
    public int UnreadBytes { get; init; }
}

/// <summary>x86-64 disassembly of method bodies with IL2CPP-aware symbolization (Intel syntax).</summary>
public sealed class X64Disassembler(NativeSymbolizer symbols)
{
    private const int MaxRetainedScratchCapacity = 16_384;

    [ThreadStatic] private static MemoryCodeReader? t_codeReader;
    [ThreadStatic] private static List<Instruction>? t_instrScratch;
    [ThreadStatic] private static List<ulong>? t_maxBtPrefix;
    [ThreadStatic] private static HashSet<ulong>? t_win32JumpTables;

    public NativeSymbolizer Symbols => symbols;

    public DisassembledFunction Disassemble(ulong va, int maxBytes = 0x10000)
    {
        var (start, end) = symbols.Map.GetFunctionBounds(va, maxBytes);
        var (_, fullEnd) = symbols.Map.GetFunctionBoundsUncapped(va);
        var reader = symbols.Registration.Reader;
        if (reader.TryGetRangeEnd(start, out var rangeEnd) && rangeEnd < fullEnd) fullEnd = rangeEnd;
        var totalBytes = fullEnd > start ? fullEnd - start : 0;
        var length = (int)Math.Min(Math.Min(end - start, (ulong)maxBytes), (ulong)int.MaxValue);
        var mem = reader.SliceMemory(start, length);
        var bitness = reader.PointerSize == 8 ? 64 : 32;
        var capped = totalBytes > (ulong)length;
        var capUnread = capped ? (int)Math.Min(int.MaxValue, totalBytes - (ulong)length) : 0;
        return DisassembleBytes(mem, start, reader.ImageBase, bitness, capped, maxBytes, capUnread);
    }

    /// <summary>
    /// Disassembles into a caller-owned reusable <paramref name="dest"/> list to avoid per-function
    /// <see cref="Instruction"/> array allocations (including LOH) during bulk sweeps.
    /// The returned <see cref="DisassembledFunction.Instructions"/> references <paramref name="dest"/> directly
    /// and is only valid until the next call reusing <paramref name="dest"/>.
    /// </summary>
    internal DisassembledFunction DisassembleInto(ulong va, int maxBytes, List<Instruction> dest)
    {
        var (start, end) = symbols.Map.GetFunctionBounds(va, maxBytes);
        var (_, fullEnd) = symbols.Map.GetFunctionBoundsUncapped(va);
        var reader = symbols.Registration.Reader;
        if (reader.TryGetRangeEnd(start, out var rangeEnd) && rangeEnd < fullEnd) fullEnd = rangeEnd;
        var totalBytes = fullEnd > start ? fullEnd - start : 0;
        var length = (int)Math.Min(Math.Min(end - start, (ulong)maxBytes), (ulong)int.MaxValue);
        var mem = reader.SliceMemory(start, length);
        var bitness = reader.PointerSize == 8 ? 64 : 32;
        var capped = totalBytes > (ulong)length;
        var capUnread = capped ? (int)Math.Min(int.MaxValue, totalBytes - (ulong)length) : 0;
        return DisassembleBytesInto(mem, start, reader.ImageBase, bitness, dest, capped, maxBytes, capUnread);
    }

    internal static DisassembledFunction DisassembleBytes(ReadOnlyMemory<byte> mem, ulong start, ulong imageBase, int bitness, bool preTruncated = false, int maxBytes = 0x10000, int capUnreadBytes = 0)
    {
        var scratch = t_instrScratch ??= new List<Instruction>(256);
        var fn = DisassembleBytesInto(mem, start, imageBase, bitness, scratch, preTruncated, maxBytes, capUnreadBytes);
        var exact = scratch.Count == 0 ? [] : scratch.ToArray();
        scratch.Clear();
        if (scratch.Capacity > MaxRetainedScratchCapacity)
            t_instrScratch = null;
        return fn with { Instructions = exact };
    }

    internal static DisassembledFunction DisassembleBytesInto(ReadOnlyMemory<byte> mem, ulong start, ulong imageBase, int bitness, List<Instruction> list, bool preTruncated = false, int maxBytes = 0x10000, int capUnreadBytes = 0)
    {
        list.Clear();
        var codeReader = t_codeReader;
        if (codeReader is null)
            t_codeReader = codeReader = new MemoryCodeReader(mem);
        else
            codeReader.Reset(mem);

        var decoder = Decoder.Create(bitness, codeReader, start, DecoderOptions.None);
        var stop = start + (ulong)mem.Length;
        var truncated = preTruncated;
        string? decodeWarning = truncated ? $"truncated at 0x{maxBytes:X} byte limit" : null;
        var unreadBytes = Math.Max(0, capUnreadBytes);
        ulong failedVa = 0;
        string? failedBytesHex = null;
        var returnPadding = 0;
        var endProven = false;
        var branchBeyondSlice = false;
        var maxBranchTarget = start;
        var maxBtPrefix = t_maxBtPrefix ??= new List<ulong>(256);
        maxBtPrefix.Clear();
        HashSet<ulong>? win32JumpTables = null;
        if (bitness == 32)
        {
            win32JumpTables = t_win32JumpTables ??= [];
            win32JumpTables.Clear();
        }
        try
        {
            while (decoder.IP < stop)
            {
                var insVa = decoder.IP;
                if (win32JumpTables is not null && win32JumpTables.Contains(insVa) && insVa >= maxBranchTarget)
                {
                    endProven = true;
                    break;
                }
                decoder.Decode(out var instr);
                if (instr.IsInvalid)
                {
                    var off = (int)(insVa - start);
                    var tail = mem.Span[off..];
                    if (list.Count > 0 && IsTerminator(list[^1])
                        && (tail[0] is 0x00 or 0xCC || AllPadding(tail) || IsInlineJumpTableTail(tail, insVa, imageBase, start, stop, bitness)))
                    {
                        endProven = true;
                        break;
                    }

                    if (TryTrimPostTerminatorJumpTable(list, maxBtPrefix, mem.Span, start, stop, imageBase, bitness))
                    {
                        endProven = true;
                        break;
                    }

                    truncated = true;
                    failedVa = insVa;
                    failedBytesHex = Convert.ToHexString(tail[..Math.Min(16, tail.Length)]);
                    unreadBytes = (int)Math.Min(int.MaxValue, (long)unreadBytes + (long)(stop - insVa));
                    decodeWarning = $"decoding stopped at RVA 0x{insVa - imageBase:X} after {list.Count} instruction(s) (invalid opcode or inline data)";
                    break;
                }
                if (win32JumpTables is not null && instr.Mnemonic == Mnemonic.Jmp && instr.Op0Kind == OpKind.Memory
                    && instr.MemoryBase == Register.None && instr.MemoryIndex != Register.None && instr.MemoryIndexScale == 4
                    && instr.MemoryDisplacement32 != 0)
                {
                    var tv = (ulong)instr.MemoryDisplacement32;
                    if (tv > insVa && tv < stop) win32JumpTables.Add(tv);
                }
                if (instr.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch
                    && instr.OpCount >= 1 && instr.Op0Kind is OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64)
                {
                    var bt = instr.NearBranchTarget;
                    if (bt >= stop && bt >= start)
                        branchBeyondSlice = true;
                    if (bt >= start && bt < stop && bt > maxBranchTarget)
                        maxBranchTarget = bt;
                }
                list.Add(instr);
                maxBtPrefix.Add(maxBranchTarget);
                if (decoder.IP >= maxBranchTarget)
                {
                    var off = (int)(decoder.IP - start);
                    var tail = mem.Span[off..];
                    if (win32JumpTables is not null && tail.Length > 0)
                    {
                        var padLen = SkipX64Pad(tail);
                        if (win32JumpTables.Contains(decoder.IP + (ulong)padLen))
                        {
                            endProven = true;
                            break;
                        }
                    }
                    if (bitness == 32 && instr.Mnemonic == Mnemonic.Int3)
                    {
                        endProven = true;
                        break;
                    }
                    if (IsTerminator(instr))
                    {
                        if (tail.Length > 0 && AllPadding(tail))
                        {
                            if (instr.Code == Code.Retnq && decoder.IP > maxBranchTarget)
                                returnPadding = tail.Length;
                            endProven = true;
                            break;
                        }
                        if (tail.Length > 0 && (IsInlineJumpTableTail(tail, decoder.IP, imageBase, start, stop, bitness)
                            || (bitness == 32 && (tail[0] == 0xCC || StartsWin32PrologueAfterPad(tail)))))
                        {
                            endProven = true;
                            break;
                        }
                    }
                }
            }
            // A verified padding/jump-table tail after a terminator, with
            // no branch into the unread region, proves the cap cut only
            // non-code: the body is complete, not truncated.
            if (endProven && !branchBeyondSlice && failedVa == 0)
            {
                truncated = false;
                decodeWarning = null;
                unreadBytes = 0;
            }
            return new DisassembledFunction(start, stop, list, truncated, decodeWarning, failedVa, failedBytesHex)
            {
                ReturnPaddingBytes = returnPadding,
                UnreadBytes = unreadBytes,
            };
        }
        finally
        {
            codeReader.Reset(default);
            maxBtPrefix.Clear();
            if (maxBtPrefix.Capacity > MaxRetainedScratchCapacity)
                t_maxBtPrefix = null;
            if (win32JumpTables is not null)
            {
                win32JumpTables.Clear();
                if (win32JumpTables.Count > MaxRetainedScratchCapacity)
                    t_win32JumpTables = null;
            }
        }
    }

    private static bool StartsWin32PrologueAfterPad(ReadOnlySpan<byte> tail)
    {
        var pad = SkipX64Pad(tail);
        var rest = tail[pad..];
        if (rest.Length >= 3 && rest[0] == 0x55 && rest[1] == 0x8B && rest[2] == 0xEC) return true;   // push ebp; mov ebp, esp
        if (rest.Length >= 3 && rest[0] == 0x53 && rest[1] == 0x8B && rest[2] == 0xDC) return true;   // push ebx; mov ebx, esp
        if (rest.Length >= 3 && rest[0] == 0x6A && rest[1] == 0xFF && rest[2] == 0x68) return true;   // SEH prologue: push -1; push imm32
        return false;
    }

    private static bool TryTrimPostTerminatorJumpTable(
        List<Instruction> list, List<ulong> maxBtPrefix, ReadOnlySpan<byte> mem, ulong start, ulong stop, ulong imageBase, int bitness)
    {
        for (var k = list.Count - 1; k >= 0; k--)
        {
            var prev = list[k];
            if (!IsTerminator(prev) || prev.NextIP < maxBtPrefix[k]) continue;
            var off = (int)(prev.NextIP - start);
            if ((uint)off >= (uint)mem.Length) continue;
            var tail = mem[off..];
            if (AllPadding(tail) || IsInlineJumpTableTail(tail, prev.NextIP, imageBase, start, stop, bitness, minEntries: 2))
            {
                list.RemoveRange(k + 1, list.Count - (k + 1));
                return true;
            }
        }
        // Fallback when invalid opcode was reached after a call (noreturn) or nop alignment immediately preceding >=4 RVAs.
        for (var k = list.Count - 1; k >= 0; k--)
        {
            var prev = list[k];
            if (prev.Mnemonic != Mnemonic.Nop && prev.FlowControl != FlowControl.Call) continue;
            if (prev.NextIP < maxBtPrefix[k]) continue;
            var off = (int)(prev.NextIP - start);
            if ((uint)off >= (uint)mem.Length) continue;
            var tail = mem[off..];
            if (IsInlineJumpTableTail(tail, prev.NextIP, imageBase, start, stop, bitness, minEntries: 4))
            {
                list.RemoveRange(k + 1, list.Count - (k + 1));
                return true;
            }
        }
        return false;
    }

    private static bool IsInlineJumpTableTail(
        ReadOnlySpan<byte> tail, ulong tailVa, ulong imageBase, ulong start, ulong stop, int bitness, int minEntries = 2)
    {
        if (tail.Length < minEntries * 4) return false;
        var padEnd = SkipX64Pad(tail);
        var alignPad = (4 - (int)(tailVa & 3)) & 3;
        for (var cand = alignPad; cand <= padEnd; cand += 4)
        {
            if (cand >= tail.Length) break;
            if (cand > 0 && SkipX64Pad(tail[..cand]) != cand) continue;
            if (IsValidRvaTableAt(tail, cand, tailVa, imageBase, start, stop, bitness, minEntries))
                return true;
        }
        return false;
    }

    private static bool IsValidRvaTableAt(
        ReadOnlySpan<byte> tail, int startPos, ulong tailVa, ulong imageBase, ulong start, ulong stop, int bitness, int minEntries)
    {
        var pos = startPos;
        var tables = 0;
        while (pos < tail.Length)
        {
            var validEntries = 0;
            while (pos + 4 <= tail.Length)
            {
                var raw = BinaryPrimitives.ReadUInt32LittleEndian(tail.Slice(pos, 4));
                var target = bitness == 32 ? raw : imageBase + raw;
                if (target < start || target >= stop)
                    break;
                validEntries++;
                pos += 4;
            }
            if (validEntries < (tables == 0 ? minEntries : 2)) return false;
            tables++;

            // Optional MSVC 1-byte switch index lookup table immediately trailing the 4-byte RVA table.
            if (validEntries <= 255)
            {
                while (pos < tail.Length && tail[pos] < validEntries)
                    pos++;
            }

            if (AllPadding(tail[pos..]))
                return true;

            // Multiple switches in one function tail: skip alignment padding to the next 4-byte aligned RVA table.
            var nextAlign = pos + ((4 - (int)((tailVa + (ulong)pos) & 3)) & 3);
            var padLen = SkipX64Pad(tail[pos..]);
            if (pos + padLen < nextAlign || nextAlign >= tail.Length) return false;
            pos = nextAlign;
        }
        return tables > 0;
    }

    private static bool IsTerminator(in Instruction ins) =>
        ins.FlowControl is FlowControl.Return or FlowControl.UnconditionalBranch or FlowControl.IndirectBranch or FlowControl.Exception
        || ins.Code is Code.Int3 or Code.Ud2;

    private static bool AllPadding(ReadOnlySpan<byte> bytes) => SkipX64Pad(bytes) == bytes.Length;

    private static int SkipX64Pad(ReadOnlySpan<byte> bytes)
    {
        var pos = 0;
        while (pos < bytes.Length)
        {
            var b = bytes[pos];
            if (b is 0x00 or 0xCC or 0x90) { pos++; continue; }
            var rem = bytes.Length - pos;
            if (b == 0x66)
            {
                if (rem >= 2 && bytes[pos + 1] == 0x90) { pos += 2; continue; }
                if (rem >= 3 && bytes[pos + 1] == 0x66 && bytes[pos + 2] == 0x90) { pos += 3; continue; }
                if (rem >= 4 && bytes[pos + 1] == 0x66 && bytes[pos + 2] == 0x66 && bytes[pos + 3] == 0x90) { pos += 4; continue; }
                if (rem >= 6 && bytes[pos + 1] == 0x0F && bytes[pos + 2] == 0x1F && bytes[pos + 3] == 0x44 && bytes[pos + 4] == 0x00 && bytes[pos + 5] == 0x00) { pos += 6; continue; }
                if (rem >= 9 && bytes[pos + 1] == 0x0F && bytes[pos + 2] == 0x1F && bytes[pos + 3] == 0x84 && bytes[pos + 4] == 0x00 && bytes[pos + 5] == 0x00 && bytes[pos + 6] == 0x00 && bytes[pos + 7] == 0x00 && bytes[pos + 8] == 0x00) { pos += 9; continue; }
                break;
            }
            if (b == 0x0F && rem >= 3 && bytes[pos + 1] == 0x1F)
            {
                if (bytes[pos + 2] == 0x00) { pos += 3; continue; }
                if (rem >= 4 && bytes[pos + 2] == 0x40 && bytes[pos + 3] == 0x00) { pos += 4; continue; }
                if (rem >= 5 && bytes[pos + 2] == 0x44 && bytes[pos + 3] == 0x00 && bytes[pos + 4] == 0x00) { pos += 5; continue; }
                if (rem >= 7 && bytes[pos + 2] == 0x80 && bytes[pos + 3] == 0x00 && bytes[pos + 4] == 0x00 && bytes[pos + 5] == 0x00 && bytes[pos + 6] == 0x00) { pos += 7; continue; }
                if (rem >= 8 && bytes[pos + 2] == 0x84 && bytes[pos + 3] == 0x00 && bytes[pos + 4] == 0x00 && bytes[pos + 5] == 0x00 && bytes[pos + 6] == 0x00 && bytes[pos + 7] == 0x00) { pos += 8; continue; }
            }
            break;
        }
        return pos;
    }

    public string Format(DisassembledFunction fn, bool withBytes = true)
    {
        var formatter = new IntelFormatter(new Resolver(symbols));
        formatter.Options.FirstOperandCharIndex = 10;
        formatter.Options.SpaceAfterOperandSeparator = true;
        var output = new StringOutput();
        var sb = new StringBuilder();
        var reader = symbols.Registration.Reader;
        var imageBase = reader.ImageBase;
        foreach (var instr in fn.Instructions)
        {
            formatter.Format(instr, output);
            sb.Append($"{instr.IP - imageBase:X8}  ");
            if (withBytes)
            {
                var bytes = reader.Slice(instr.IP, instr.Length);
                sb.Append(Convert.ToHexString(bytes).PadRight(24));
            }
            sb.Append(output.ToStringAndReset());
            var comment = Comment(instr);
            if (comment is not null) sb.Append("    ; ").Append(comment);
            sb.AppendLine();
        }
        if (fn.DecodeWarning is not null) sb.Append("; ").AppendLine(fn.DecodeWarning);
        else if (fn.Truncated) sb.AppendLine("; ... (truncated)");
        return sb.ToString();
    }

    private string? Comment(in Instruction instr)
    {
        if (instr.IsIPRelativeMemoryOperand && symbols.Describe(instr.IPRelativeMemoryAddress) is { } d) return d;
        return null;
    }

    private sealed class Resolver(NativeSymbolizer symbols) : ISymbolResolver
    {
        public bool TryGetSymbol(in Instruction instruction, int operand, int instructionOperand, ulong address, int addressSize, out SymbolResult symbol)
        {
            if (symbols.Map.SymbolAt(address) is { } s)
            {
                symbol = new SymbolResult(address, s.CppSymbol ?? s.DisplayName);
                return true;
            }
            symbol = default;
            return false;
        }
    }
}
