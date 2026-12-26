using System.Buffers.Binary;
using AsmArm64;

namespace Il2CppStudio.Core.Lifting.Arm64;

/// <summary>
/// Pure AAPCS64 named-call identity proofs: thunk shape, vtable slot
/// bounds, GOT page pairing, tail-call frame state, and argument layout.
/// Each proof declines on ambiguity or mismatch; none of them names a
/// call on its own — the translator still needs the metadata identity
/// (registration symbol, vtable entry, delegate field pair) behind it.
/// </summary>
internal static class Arm64NamedCall
{
    /// <summary>Object header size on 64-bit: the adjustor delta that turns
    /// a boxed value-type receiver into its unboxed <c>this</c> address.</summary>
    internal const long AdjustorDelta = 16;

    internal readonly record struct Thunk(ulong ImplVa, long ReceiverDelta);

    /// <summary>
    /// Decodes a direct-branch thunk at <paramref name="va"/> from its raw
    /// instruction words: optional landing-pad hints, an optional
    /// <c>add x0, x0, #delta</c> receiver adjustment, then an unconditional
    /// <c>b impl</c>. Anything else (a real body, a conditional branch, a
    /// different register adjustment, a delta other than the object
    /// header) declines: following it would invent an identity the bytes
    /// do not prove.
    /// </summary>
    internal static Thunk? DecodeThunk(ReadOnlySpan<byte> code, ulong va)
    {
        long delta = 0;
        var sawAdjust = false;
        for (var off = 0; off + 4 <= code.Length && off < 24; off += 4)
        {
            var ins = Arm64Instruction.Decode(BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(off, 4)));
            if (ins.Id == Arm64InstructionId.Invalid) return null;
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP:
                    continue;
                case Arm64Mnemonic.ADD when !sawAdjust && ins.OperandCount >= 3
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Register
                    && ins.GetOperand(1).Kind == Arm64OperandKind.Register
                    && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(0)) == 0
                    && Arm64Lifter.RegKey((Arm64RegisterOperand)ins.GetOperand(1)) == 0
                    && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate:
                    delta = ((Arm64ImmediateOperand)ins.GetOperand(2)).Value;
                    if (ins.OperandCount > 3 && ins.GetOperand(3).Kind == Arm64OperandKind.Shift)
                        delta <<= ((Arm64ShiftOperand)ins.GetOperand(3)).Amount;
                    if (delta != AdjustorDelta) return null;
                    sawAdjust = true;
                    continue;
                case Arm64Mnemonic.B when ins.OperandCount == 1
                    && ins.GetOperand(0).Kind == Arm64OperandKind.Label:
                {
                    var impl = Arm64Lifter.BranchTarget(va + (ulong)off, ins, 0);
                    return impl == 0 || impl == va ? null : new Thunk(impl, delta);
                }
                default:
                    return null;
            }
        }
        return null;
    }

    /// <summary>
    /// A vtable slot load is a dispatch proof only when the slot index is
    /// inside the receiver class descriptor's vtable (offset already
    /// proven a multiple of the 16-byte entry by the place classifier).
    /// A slot outside the declared receiver's count may still resolve
    /// through the hierarchy fallback, but only when that fallback finds
    /// a method carrying exactly this slot — never by proximity.
    /// </summary>
    internal static bool SlotProven(int slot, int vtableCount, bool hierarchyFallbackFound) =>
        slot >= 0 && (slot < vtableCount || hierarchyFallbackFound);

    /// <summary>
    /// Exact GOT pairing for an <c>adrp</c> page plus a scaled
    /// <c>ldr xN, [xM, #lo12]</c> slot load: the displacement must be the
    /// 8-byte-scaled low 12 bits of the slot address. A displacement that
    /// is not 8-aligned, or reaches outside the page, cannot be the GOT
    /// slot the <c>adrp</c> named and declines as klass provenance.
    /// </summary>
    internal static bool GotPairingExact(ulong pageVa, long displacement, ulong slotVa) =>
        (pageVa & 0xFFF) == 0
        && displacement >= 0 && displacement <= 0xFF8 && displacement % 8 == 0
        && pageVa + (ulong)displacement == slotVa;

    /// <summary>
    /// A tail branch is a proven tail call only with the frame restored:
    /// stack pointer back at its entry value, so outgoing stack arguments
    /// sit at <c>[sp]</c> exactly where the callee reads them. A nonzero
    /// delta means the branch still owns frame slots and the stack
    /// argument base is unproven.
    /// </summary>
    internal static bool TailFrameRestored(long spDelta) => spDelta == 0;

    internal enum ArgClass { Int, Float, Hfa, Struct }

    /// <summary>One parameter's native class for layout: integer/pointer,
    /// scalar float, homogeneous float aggregate, or composite struct.
    /// <see cref="Count"/> is the HFA lane count; <see cref="Size"/> the
    /// composite byte size; <see cref="ElemSize"/> the HFA lane size.</summary>
    internal readonly record struct ArgShape(ArgClass Class, int Count = 1, int Size = 8, int ElemSize = 4);

    internal enum ArgPlace { XReg, VReg, Stack }

    /// <summary>Where one argument lives: register index (x or v) or stack
    /// byte offset from the call-site stack pointer.</summary>
    internal readonly record struct ArgAlloc(ArgPlace Place, int Index);

    /// <summary>
    /// AAPCS64 argument layout for a managed call: receiver in x0 (when
    /// present), integer/pointer arguments in x0-x7, float and HFA
    /// arguments in v0-v7, composites of at most 16 bytes in one or two
    /// x registers, larger composites by reference in one x register, and
    /// everything that does not fit on the stack in parameter order at
    /// 8-byte slots (HFA stack slots sized and aligned to their lanes).
    /// The hidden method-info argument is laid out last as an integer.
    /// Returns allocations for receiver (when present), parameters, and
    /// method-info, in that order.
    /// </summary>
    internal static ArgAlloc[] Layout(bool hasReceiver, IReadOnlyList<ArgShape> parameters)
    {
        var result = new List<ArgAlloc>(parameters.Count + 2);
        var x = 0;
        var v = 0;
        var stack = 0;

        ArgAlloc AllocInt(int regs)
        {
            if (x + regs <= 8)
            {
                var a = new ArgAlloc(ArgPlace.XReg, x);
                x += regs;
                return a;
            }
            x = 8;
            var s = new ArgAlloc(ArgPlace.Stack, stack);
            stack += regs * 8;
            return s;
        }

        if (hasReceiver) result.Add(AllocInt(1));
        foreach (var p in parameters)
        {
            switch (p.Class)
            {
                case ArgClass.Float:
                    if (v < 8) result.Add(new ArgAlloc(ArgPlace.VReg, v++));
                    else
                    {
                        result.Add(new ArgAlloc(ArgPlace.Stack, stack));
                        stack += 8;
                    }
                    break;
                case ArgClass.Hfa:
                    if (v + p.Count <= 8)
                    {
                        result.Add(new ArgAlloc(ArgPlace.VReg, v));
                        v += p.Count;
                    }
                    else
                    {
                        v = 8;
                        var align = Math.Max(8, p.ElemSize);
                        stack = (stack + align - 1) & ~(align - 1);
                        result.Add(new ArgAlloc(ArgPlace.Stack, stack));
                        stack += (p.Count * p.ElemSize + 7) & ~7;
                    }
                    break;
                case ArgClass.Struct when p.Size > 16:
                    result.Add(AllocInt(1)); // by reference to a copy
                    break;
                case ArgClass.Struct:
                    result.Add(AllocInt(p.Size > 8 ? 2 : 1));
                    break;
                default:
                    result.Add(AllocInt(1));
                    break;
            }
        }
        result.Add(AllocInt(1)); // hidden method-info
        return [.. result];
    }
}
