using System.Text;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>
/// Position-independent fingerprint of a function's instruction stream. Two functions with equal fingerprints
/// compute the same thing: same instruction forms, registers, immediates and displacements; RIP-relative data and
/// external call targets compared by absolute address (shared constants/helpers); internal branches compared by
/// offset from the function start. A byte-sized RIP operand is a wildcard only in the shapes an initialization
/// guard flag takes (a byte load/test/compare, or a store of the constant 0 or 1): every IL2CPP method (and every
/// out-of-line <c>_inline</c> copy) owns a private guard flag, but a byte store of a register value or a
/// read-modify-write touches a real static field whose identity is part of the computation. Trap padding
/// (<c>int3</c>) is skipped rather than ending the fingerprint, so code after a trap is still compared.
/// </summary>
public static class FunctionFingerprint
{
    public static string Compute(IReadOnlyList<Instruction> ins, ulong start, ulong end)
    {
        var sb = new StringBuilder(ins.Count * 24);
        foreach (var i in ins)
        {
            if (i.Mnemonic == Mnemonic.Int3) continue;   // trap padding is not part of the body, but later code is
            sb.Append((int)i.Code).Append(':');
            for (var op = 0; op < i.OpCount; op++)
            {
                switch (i.GetOpKind(op))
                {
                    case OpKind.Register: sb.Append('r').Append((int)i.GetOpRegister(op)); break;
                    case OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64:
                        var t = i.NearBranchTarget;
                        sb.Append(t >= start && t < end ? $"L{t - start:X}" : $"A{t:X}");
                        break;
                    case OpKind.Memory when i.IsIPRelativeMemoryOperand:
                        sb.Append(IsGuardFlagShape(i) ? "Mflag" : $"M{i.IPRelativeMemoryAddress:X}");
                        break;
                    case OpKind.Memory when i.MemoryBase == Register.None && i.MemoryIndex == Register.None && i.MemoryDisplacement32 != 0:
                        sb.Append(IsGuardFlagShape(i) ? "Mflag" : $"M{i.MemoryDisplacement32:X}");
                        break;
                    case OpKind.Memory:
                        sb.Append($"m{(int)i.MemoryBase},{(int)i.MemoryIndex},{i.MemoryIndexScale},{i.MemoryDisplacement64:X},{(int)i.MemorySize},{(int)i.MemorySegment}");
                        break;
                    case OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32 or OpKind.Immediate64 or OpKind.Immediate8_2nd
                        or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32to64:
                        sb.Append('i').Append(i.GetImmediate(op).ToString("X"));
                        break;
                    default:
                        sb.Append('k').Append((int)i.GetOpKind(op)).Append(',').Append((int)i.MemorySegment);
                        break;
                }
                sb.Append(',');
            }
            sb.Append(';');
        }
        return sb.ToString();
    }

    /// <summary>
    /// FNV-1a hash over exactly the token stream <see cref="Compute"/> prints.
    /// Equal fingerprints hash equal, so callers can skip the string build for
    /// bodies whose hash matches no candidate and only verify hash hits with
    /// the full fingerprint — the exact-match standard is unchanged.
    /// </summary>
    public static ulong ComputeHash(IReadOnlyList<Instruction> ins, ulong start, ulong end)
    {
        var hash = 14695981039346656037UL;
        void Mix(ulong value)
        {
            for (var i = 0; i < 8; i++)
            {
                hash ^= (byte)(value >> (i * 8));
                hash *= 1099511628211UL;
            }
        }
        foreach (var i in ins)
        {
            if (i.Mnemonic == Mnemonic.Int3) continue;
            Mix((ulong)(uint)i.Code);
            for (var op = 0; op < i.OpCount; op++)
            {
                switch (i.GetOpKind(op))
                {
                    case OpKind.Register:
                        Mix(1); Mix((ulong)(uint)i.GetOpRegister(op)); break;
                    case OpKind.NearBranch16 or OpKind.NearBranch32 or OpKind.NearBranch64:
                        var t = i.NearBranchTarget;
                        Mix(2); Mix(t >= start && t < end ? t - start : t); Mix(t >= start && t < end ? 1UL : 0UL);
                        break;
                    case OpKind.Memory when i.IsIPRelativeMemoryOperand:
                        Mix(3); Mix(IsGuardFlagShape(i) ? ulong.MaxValue : i.IPRelativeMemoryAddress); break;
                    case OpKind.Memory when i.MemoryBase == Register.None && i.MemoryIndex == Register.None && i.MemoryDisplacement32 != 0:
                        Mix(3); Mix(IsGuardFlagShape(i) ? ulong.MaxValue : i.MemoryDisplacement32); break;
                    case OpKind.Memory:
                        Mix(4);
                        Mix((ulong)(uint)i.MemoryBase); Mix((ulong)(uint)i.MemoryIndex);
                        Mix((ulong)i.MemoryIndexScale); Mix(i.MemoryDisplacement64);
                        Mix((ulong)(uint)i.MemorySize); Mix((ulong)(uint)i.MemorySegment);
                        break;
                    case OpKind.Immediate8 or OpKind.Immediate16 or OpKind.Immediate32 or OpKind.Immediate64 or OpKind.Immediate8_2nd
                        or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate8to64 or OpKind.Immediate32to64:
                        Mix(5); Mix(i.GetImmediate(op)); break;
                    default:
                        Mix(6); Mix((ulong)(uint)i.GetOpKind(op)); Mix((ulong)(uint)i.MemorySegment); break;
                }
            }
            Mix(ulong.MaxValue - 1);
        }
        return hash;
    }

    /// <summary>Whether a byte-sized absolute memory operand can only be an initialization guard flag:
    /// it is read (load/test/compare) or written with the constant 0 or 1. Any other access (register store,
    /// read-modify-write, wider operand) names a real field and must match exactly.</summary>
    internal static bool IsGuardFlagShape(in Instruction i)
    {
        if (i.MemorySize != MemorySize.UInt8) return false;
        return i.Mnemonic switch
        {
            // Byte load into a register (movzx/movsx/mov reg, byte ptr [flag]).
            Mnemonic.Movzx or Mnemonic.Movsx => i.Op0Kind == OpKind.Register,
            Mnemonic.Mov => i.Op0Kind == OpKind.Register
                || i.Op0Kind == OpKind.Memory && i.OpCount >= 2
                   && i.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                   && i.GetImmediate(1) <= 1,
            // Guard test: cmp/test byte ptr [flag], 0 (or a register holding the flag value).
            Mnemonic.Cmp or Mnemonic.Test => true,
            _ => false,
        };
    }
}
