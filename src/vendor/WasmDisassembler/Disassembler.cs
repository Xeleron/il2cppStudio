namespace WasmDisassembler;

public static class Disassembler
{
    public static List<WasmInstruction> Disassemble(byte[] body, uint virtualAddress)
    {
        var ret = new List<WasmInstruction>();

        using var s = new MemoryStream(body);
        using var reader = new BinaryReader(s);
        while (s.Position < s.Length)
        {
            var ip = virtualAddress + (uint)s.Position;
            var op = reader.ReadByte();

            var instruction = reader.ReadInstruction(op, ip, s.Position);
            instruction.Ip = ip;
            instruction.NextIp = virtualAddress + (uint)s.Position;
            ret.Add(instruction);
        }

        return ret;
    }

    private static WasmInstruction ReadInstruction(this BinaryReader reader, byte op, uint ip, long streamPos)
    {
        var s = reader.BaseStream;
        var ret = new WasmInstruction();

        if (op == 0xFC)
        {
            var sub = s.ReadLEB128Unsigned();
            if (sub > 0x11)
                throw new($"Encountered invalid 0xFC sub-opcode 0x{sub:X} at ip 0x{ip:X}, byte array position {streamPos}.");
            ret.Mnemonic = (WasmMnemonic)(0xFC00u + sub);
            ret.Operands = sub switch
            {
                0x08 or 0x0A or 0x0C or 0x0E => [s.ReadLEB128Unsigned(), s.ReadLEB128Unsigned()],
                0x09 or 0x0B or 0x0D or 0x0F or 0x10 or 0x11 => [s.ReadLEB128Unsigned()],
                _ => [],
            };
            return ret;
        }

        if (op == 0xFD)
        {
            var sub = s.ReadLEB128Unsigned();
            if (sub is >= 0x100 and <= 0x113)
            {
                ret.Mnemonic = WasmMnemonic.SimdRelaxed;
                ret.Operands = [sub];
                return ret;
            }
            if (sub > 0xFF || !IsValidSimdSubOpcode((uint)sub))
                throw new($"Encountered invalid 0xFD SIMD sub-opcode 0x{sub:X} at ip 0x{ip:X}, byte array position {streamPos}.");

            ret.Mnemonic = (WasmMnemonic)(0xFD00u + sub);
            if (sub <= 0x0B || sub is 0x5C or 0x5D)
            {
                ret.Operands = ReadMemArg(s);
            }
            else if (sub is 0x0C or 0x0D)
            {
                var imm = reader.ReadBytes(16);
                if (imm.Length != 16)
                    throw new EndOfStreamException($"Truncated v128 immediate at ip 0x{ip:X}.");
                ret.Operands = [imm];
            }
            else if (sub is >= 0x15 and <= 0x22)
            {
                ret.Operands = [(ulong)reader.ReadByte()];
            }
            else if (sub is >= 0x54 and <= 0x5B)
            {
                var mem = ReadMemArg(s);
                var lane = (ulong)reader.ReadByte();
                ret.Operands = mem.Length == 3 ? [mem[0], mem[1], lane, mem[2]] : [mem[0], mem[1], lane];
            }
            else
            {
                ret.Operands = [];
            }
            return ret;
        }

        if (IsReservedSingleByteOpcode(op))
            throw new($"Encountered invalid opcode 0x{op:X2} at ip 0x{ip:X}, byte array position {streamPos}.");

        var mnemonic = (WasmMnemonic)op;
        ret.Mnemonic = mnemonic;

        if (mnemonic is >= WasmMnemonic.I32Load and <= WasmMnemonic.I64Store32)
        {
            ret.Operands = ReadMemArg(s);
            return ret;
        }

        switch (mnemonic)
        {
            case WasmMnemonic.Block:
            case WasmMnemonic.Loop:
            case WasmMnemonic.If:
            case WasmMnemonic.Try:
                //block type, signed so the shorthand value types decode as negatives (non-negative is a type index)
                ret.Operands = [s.ReadLEB128Signed()];
                break;
            case WasmMnemonic.TryTable:
            {
                var bt = s.ReadLEB128Signed();
                var clauseCount = s.ReadLEB128Unsigned();
                for (var c = 0UL; c < clauseCount; c++)
                {
                    var kind = reader.ReadByte();
                    if (kind is 0 or 1) _ = s.ReadLEB128Unsigned();
                    _ = s.ReadLEB128Unsigned();
                }
                ret.Operands = [bt, clauseCount];
                break;
            }
            case WasmMnemonic.RefNull:
                ret.Operands = [s.ReadLEB128Signed()];
                break;
            case WasmMnemonic.LocalGet:
            case WasmMnemonic.LocalSet:
            case WasmMnemonic.LocalTee:
            case WasmMnemonic.GlobalGet:
            case WasmMnemonic.GlobalSet:
            case WasmMnemonic.TableGet:
            case WasmMnemonic.TableSet:
            case WasmMnemonic.Br:
            case WasmMnemonic.BrIf:
            case WasmMnemonic.BrOnNull:
            case WasmMnemonic.BrOnNonNull:
            case WasmMnemonic.Call:
            case WasmMnemonic.ReturnCall:
            case WasmMnemonic.Catch:
            case WasmMnemonic.Throw:
            case WasmMnemonic.Rethrow:
            case WasmMnemonic.Delegate:
            case WasmMnemonic.RefFunc:
            case WasmMnemonic.MemorySize:
            case WasmMnemonic.MemoryGrow:
                ret.Operands = [s.ReadLEB128Unsigned()];
                break;
            case WasmMnemonic.SelectT:
            {
                var count = s.ReadLEB128Unsigned();
                if (count > (ulong)Math.Max(0, s.Length - s.Position))
                    throw new InvalidDataException("Select type count exceeds remaining input.");
                var types = reader.ReadBytes((int)count);
                ret.Operands = [types];
                break;
            }
            case WasmMnemonic.BrTable:
            {
                var count = s.ReadLEB128Unsigned();
                if (count > (ulong)Math.Max(0, s.Length - s.Position))
                    throw new InvalidDataException("Branch table count exceeds remaining input.");
                var labels = new ulong[count];
                for (var i = 0UL; i < count; i++)
                    labels[i] = s.ReadLEB128Unsigned();

                //Labels, default label
                ret.Operands = [labels, s.ReadLEB128Unsigned()];
                break;
            }
            case WasmMnemonic.CallIndirect:
            case WasmMnemonic.ReturnCallIndirect:
                //Type, table
                ret.Operands = [s.ReadLEB128Unsigned(), s.ReadLEB128Unsigned()];
                break;
            case WasmMnemonic.I32Const:
            case WasmMnemonic.I64Const:
                ret.Operands = [s.ReadLEB128Signed()];
                break;
            case WasmMnemonic.F32Const:
                ret.Operands = [reader.ReadSingle()];
                break;
            case WasmMnemonic.F64Const:
                ret.Operands = [reader.ReadDouble()];
                break;
            default:
                ret.Operands = [];
                break;
        }

        return ret;
    }

    private static object[] ReadMemArg(Stream s)
    {
        var align = s.ReadLEB128Unsigned();
        if ((align & 0x40) != 0)
        {
            var memIdx = s.ReadLEB128Unsigned();
            var off = s.ReadLEB128Unsigned();
            return [align & 0x3FUL, off, memIdx];
        }
        return [align, s.ReadLEB128Unsigned()];
    }

    private static bool IsReservedSingleByteOpcode(byte op) => op switch
    {
        >= 0x14 and <= 0x17 => true,
        0x1A or 0x1B or 0x1C or 0x1F => false,
        0x1D or 0x1E or 0x27 => true,
        >= 0xC5 and <= 0xCF => true,
        >= 0xD7 and <= 0xFB => true,
        0xFE or 0xFF => true,
        _ => false,
    };

    private static bool IsValidSimdSubOpcode(uint sub) => sub switch
    {
        <= 0x99 => true,
        0x9A => false,
        >= 0x9B and <= 0xA1 => true,
        0xA2 => false,
        0xA3 or 0xA4 => true,
        0xA5 or 0xA6 => false,
        >= 0xA7 and <= 0xAE => true,
        0xAF or 0xB0 => false,
        0xB1 => true,
        >= 0xB2 and <= 0xB4 => false,
        >= 0xB5 and <= 0xBA => true,
        0xBB => false,
        >= 0xBC and <= 0xC1 => true,
        0xC2 => false,
        0xC3 or 0xC4 => true,
        0xC5 or 0xC6 => false,
        >= 0xC7 and <= 0xCE => true,
        0xCF or 0xD0 => false,
        0xD1 => true,
        >= 0xD2 and <= 0xD4 => false,
        >= 0xD5 and <= 0xE1 => true,
        0xE2 => false,
        >= 0xE3 and <= 0xED => true,
        0xEE => false,
        >= 0xEF and <= 0xFF => true,
        _ => false,
    };
}
