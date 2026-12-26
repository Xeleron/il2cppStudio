using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Compiler idioms with an exact managed meaning:
/// <list type="bullet">
/// <item><c>cdq/cqo</c> → RDX = sign(EAX); <c>sub eax,edx; sar eax,1</c> → <c>x / 2</c> (signed division by two).</item>
/// <item><c>cvtps2pd/cvtpd2ps</c> → float↔double conversion of lane 0.</item>
/// <item><c>sqrtss/sqrtsd</c> → <c>Math.Sqrt</c>; <c>maxss/minss</c> → NaN-exact ternary (not <c>Math.Max/Min</c>);
/// <c>andps x, [0x7FFFFFFF mask]</c> → <c>Math.Abs</c>.</item>
/// </list>
/// </summary>
public sealed class ScalarIdioms(RegisterTracker regs, OperandReader ops, OperandWriter writer, CorLibTypeFactory f, VirtualReader reader, MemoryResolver mem)
{
    public bool TryTranslate(EmitContext ctx, in Instruction ins)
    {
        switch (ins.Mnemonic)
        {
            case Mnemonic.Cdq:
                regs.Set(Register.RDX, new BinaryExpr(CilOpCodes.Shr, regs.Get(Register.EAX), new ConstExpr(31, ValueKind.I4), ValueKind.I4));
                return true;
            case Mnemonic.Cqo:
                regs.Set(Register.RDX, new BinaryExpr(CilOpCodes.Shr, regs.Get(Register.RAX), new ConstExpr(63, ValueKind.I8), ValueKind.I8));
                return true;
            case Mnemonic.Sar when ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Immediate8 && ins.Immediate8 == 1
                                   && regs.Get(ins.Op0Register) is BinaryExpr { Left: var x, Right: BinaryExpr { Right: ConstExpr { Value: 31 or 63 } } sign } sub
                                   && sub.Kind == x.Kind && IsSign(sign, x) && IsSub(sub):
                writer.Write(ctx, ins, new BinaryExpr(CilOpCodes.Div, x, new ConstExpr(2, x.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4), x.Kind));
                return true;
            case Mnemonic.Bswap when ins.Op0Kind == OpKind.Register:
            {
                // Exact byte swap of the register's low 16/32/64 bits. This is the instruction's own
                // meaning, not a guessed `BinaryPrimitives.ReverseEndianness`/`IPAddress` call: where
                // the managed source called such a helper the compiler inlined it to this `bswap`, and
                // provenance is unprovable from the instruction alone, so compose the swap from
                // shifts/or instead of inventing a call (which would add noise casts and a `using`).
                var reg = ins.Op0Register;
                var size = reg.GetSize();
                if (size is not (4 or 8)) return false;
                var kind = size == 8 ? ValueKind.I8 : ValueKind.I4;
                var bits = size * 8;
                var src = regs.Get(reg);
                if (src is ConstExpr { Value: var cv })
                {
                    ulong v = size == 8 ? unchecked((ulong)cv) : unchecked((uint)cv);
                    ulong swapped = 0;
                    for (var s = 0; s < bits; s += 8)
                        swapped = (swapped << 8) | ((v >> s) & 0xFFUL);
                    regs.Set(reg, size == 8
                        ? new ConstExpr(unchecked((long)swapped), ValueKind.I8)
                        : new ConstExpr(unchecked((int)swapped), ValueKind.I4));
                    return true;
                }
                Expr ByteAt(int shift) => new BinaryExpr(CilOpCodes.And,
                    new BinaryExpr(CilOpCodes.Shr_Un, src, new ConstExpr(shift, ValueKind.I4), kind),
                    new ConstExpr(0xFF, kind), kind);
                var result = ByteAt(bits - 8);
                for (var s = bits - 16; s >= 0; s -= 8)
                    result = new BinaryExpr(CilOpCodes.Or, result,
                        new BinaryExpr(CilOpCodes.Shl, ByteAt(s), new ConstExpr(bits - 8 - s, ValueKind.I4), kind), kind);
                regs.Set(reg, result);
                return true;
            }
            case Mnemonic.Popcnt or Mnemonic.Lzcnt or Mnemonic.Tzcnt
                when ins.Op0Kind == OpKind.Register && ins.Op0Register.GetSize() is 4 or 8:
            {
                // Exact bit-count semantics, zero input included: the managed
                // API returns the operand width for leading/trailing counts
                // of zero, matching the instruction definition.
                var wide = ins.Op0Register.GetSize() == 8;
                var operandType = wide ? f.UInt64 : f.UInt32;
                var bitName = ins.Mnemonic switch
                {
                    Mnemonic.Popcnt => "PopCount",
                    Mnemonic.Lzcnt => "LeadingZeroCount",
                    _ => "TrailingZeroCount",
                };
                writer.Write(ctx, ins,
                    new BitOperationExpr(bitName, operandType, f.Int32, ops.Read(ins, 1)));
                return true;
            }
            case Mnemonic.Idiv or Mnemonic.Div:
                return TryDivide(ins);
            case Mnemonic.Unpcklps when ins.Op0Kind == OpKind.Register:
            {
                // Low lanes interleave; the upper lanes are the
                // destination's own, kept when its place proves them.
                var dest = ops.Read(ins, 0);
                var merged = MergeUpperLanes(Lane0(dest), Lane0(ops.Read(ins, 1)), dest);
                Diagnostics.ShapeCounters.Hit(
                    $"unpcklps-merge:dest={dest.GetType().Name}/{dest.Kind}:result={merged.GetType().Name}");
                writer.Write(ctx, ins, merged);
                return true;
            }
            case Mnemonic.Unpckhps when ins.Op0Kind == OpKind.Register:
            {
                var dest = ops.Read(ins, 0);
                var src = ops.Read(ins, 1);
                var l0 = SelectLane(dest, 2);
                var l1 = SelectLane(src, 2);
                if (l0 is null || l1 is null) return false;
                var l2 = SelectLane(dest, 3);
                var l3 = SelectLane(src, 3);
                Diagnostics.ShapeCounters.Hit(
                    $"unpckhps-merge:dest={dest.GetType().Name}/{dest.Kind}:src={src.GetType().Name}/{src.Kind}");
                writer.Write(ctx, ins, l2 is not null && l3 is not null
                    ? new PackedFloat4Expr(l0, l1, l2, l3, f.Single)
                    : new PackedFloatsExpr(l0, l1, f.Single));
                return true;
            }
            case Mnemonic.Movss when ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register:
            {
                // Register-to-register movss only writes lane 0: a packed
                // or struct value with one field replaced keeps the
                // rest. The upper lanes are the held place's fields at
                // +4/+8/+12 when the layout proves them; a scalar held
                // value proves no upper lane and declines to the plain
                // move, so a later shuffle rotate stays honest residue
                // instead of inventing lanes.
                var held = regs.Get(ins.Op0Register);
                if (held is PackedFloat4Expr packed4)
                {
                    regs.Set(ins.Op0Register,
                        new PackedFloat4Expr(Lane0(ops.Read(ins, 1)), packed4.Lane1, packed4.Lane2, packed4.Lane3, f.Single));
                    return true;
                }
                var lane1 = SelectLane(held, 1);
                if (lane1 is null) return false;
                var lane0 = ins.Op0Register == ins.Op1Register ? Lane0(held) : Lane0(ops.Read(ins, 1));
                var lane2 = SelectLane(held, 2);
                var lane3 = SelectLane(held, 3);
                Diagnostics.ShapeCounters.Hit(
                    $"movss-merge:held={held.GetType().Name}/{held.Kind}:lanes{(lane2 is not null && lane3 is not null ? 4 : 2)}"
                    + (held is PackedFloatsExpr pf
                        ? $":upperzero{(pf.UpperZero ? "yes" : "no")}:lane0={pf.Lane0.GetType().Name}:lane1={pf.Lane1.GetType().Name}"
                        : ""));
                regs.Set(ins.Op0Register, lane2 is not null && lane3 is not null
                    ? new PackedFloat4Expr(lane0, lane1, lane2, lane3, f.Single)
                    : new PackedFloatsExpr(lane0, lane1, f.Single));
                return true;
            }
            case Mnemonic.Shufps or Mnemonic.Vshufps when ins.OpCount >= 3:
            {
                var imm = (int)ins.GetImmediate(ins.OpCount - 1);
                var a = ops.Read(ins, ins.OpCount == 4 ? 1 : 0);
                var b = ops.Read(ins, ins.OpCount == 4 ? 2 : 1);
                // A 16-byte value permuted as a whole — `movups x,[f]; shufps; movss; shufps; movups [f],x` around one
                // edited field — is a struct rebuild. Keep all four lanes so the store writes each field back.
                if (a is PackedFloat4Expr || (a.Kind == ValueKind.Struct && a.Type is not null))
                {
                    var q0 = SelectLane(a, imm & 3);
                    var q1 = SelectLane(a, (imm >> 2) & 3);
                    var q2 = SelectLane(b, (imm >> 4) & 3);
                    var q3 = SelectLane(b, (imm >> 6) & 3);
                    if (q0 is not null && q1 is not null && q2 is not null && q3 is not null)
                    {
                        writer.Write(ctx, ins, new PackedFloat4Expr(q0, q1, q2, q3, f.Single));
                        return true;
                    }
                }
                if (imm is 0x00 or 0x55 or 0xAA or 0xFF
                    && SelectLane(a, imm & 3, allowNativeFallback: true) is { } singleBroadcast)
                {
                    writer.Write(ctx, ins, singleBroadcast);
                    return true;
                }
                var l0 = SelectLane(a, imm & 3, allowNativeFallback: true);
                var l1 = SelectLane(a, (imm >> 2) & 3, allowNativeFallback: true);
                if (l0 is NativeExpr || l1 is NativeExpr)
                    Diagnostics.ShapeCounters.Hit(
                        $"shufps-lane-decline:imm{imm:X2}:a={a.GetType().Name}/{a.Kind}:b={b.GetType().Name}/{b.Kind}"
                        + $":same{(ReferenceEquals(a, b) ? "yes" : "no")}");
                if (l0 is not null && l1 is not null)
                {
                    writer.Write(ctx, ins, new PackedFloatsExpr(l0, l1, f.Single));
                    return true;
                }
                if ((imm & 3) == 1 && b is PackedFloatsExpr sp1)
                {
                    writer.Write(ctx, ins, sp1.Lane1);
                    return true;
                }
                if (l0 is not null)
                {
                    writer.Write(ctx, ins, l0);
                    return true;
                }
                return false;
            }
            case Mnemonic.Psrldq when ins.Op0Kind == OpKind.Register && ins.Op0Register.IsXMM() && ins.Op1Kind == OpKind.Immediate8:
            {
                var shift = (int)ins.Immediate8;
                var src = regs.Get(ins.Op0Register);
                if (shift == 0) return true;
                switch (src)
                {
                    case StructChunkExpr ch when shift > 0 && shift < ch.Size:
                        regs.Set(ins.Op0Register, new StructChunkExpr(ch.Source, ch.Offset + shift, ch.Size - shift));
                        return true;
                    case StructChunkExpr ch when shift >= ch.Size && shift < 16 && ResolveFieldOffset(ch.Source) is >= 0:
                        regs.Set(ins.Op0Register, new StructChunkExpr(ch.Source, ch.Offset + shift, 16 - shift));
                        return true;
                    case { Kind: ValueKind.Struct, Type: not null } when shift > 0 && shift < mem.ValueSize(src.Type):
                        regs.Set(ins.Op0Register, new StructChunkExpr(src, shift, mem.ValueSize(src.Type) - shift));
                        return true;
                    case PackedFloat4Expr pf4 when shift is 4 or 8 or 12:
                    {
                        Expr z = new FloatExpr(0, single: true);
                        var shifted = shift switch
                        {
                            4 => new PackedFloat4Expr(pf4.Lane1, pf4.Lane2, pf4.Lane3, z, f.Single),
                            8 => new PackedFloat4Expr(pf4.Lane2, pf4.Lane3, z, z, f.Single),
                            _ => new PackedFloat4Expr(pf4.Lane3, z, z, z, f.Single),
                        };
                        regs.Set(ins.Op0Register, shifted);
                        return true;
                    }
                    case PackedFloatsExpr pf when shift == 4:
                        regs.Set(ins.Op0Register, pf.Lane1);
                        return true;
                    case PackedIntsExpr pi when shift == 4:
                        regs.Set(ins.Op0Register, pi.Hi);
                        return true;
                    case PackedLanesExpr pl when shift is > 0 and < 16:
                        if (pl.ShiftRight(shift) is { } shiftedLanes)
                        {
                            regs.Set(ins.Op0Register, shiftedLanes);
                            return true;
                        }
                        return false;
                    case FloatExpr { FullXmmZero: true } when shift > 0:
                        return true;
                    case Const128Expr { Lo: 0, Hi: 0 } when shift is > 0 and < 16:
                        regs.Set(ins.Op0Register, new Const128Expr(0, 0));
                        return true;
                    case FieldExpr fe when shift is > 0 and < 16 && mem.FindFieldOffset(fe) is >= 0 and var fOff:
                        regs.Set(ins.Op0Register, new StructChunkExpr(fe.Instance, fOff + shift, 16 - shift));
                        return true;
                    case VectorConstExpr vc when shift > 0 && shift % 4 == 0:
                    {
                        var k = shift / 4;
                        var shifted = new uint[4];
                        for (var j = 0; j + k < Math.Min(4, vc.Lanes.Count); j++) shifted[j] = vc.Lanes[j + k];
                        regs.Set(ins.Op0Register, new VectorConstExpr(shifted, f.Single));
                        return true;
                    }
                    case NativeExpr ne when shift is > 0 and < 16:
                        regs.Set(ins.Op0Register, new NativeExpr($"({ne.Text} >> {shift * 8})", ValueKind.I4) { Producer = "native-shift" });
                        return true;
                    default:
                        return false;
                }
            }
            case Mnemonic.Unpckhpd when ins.Op0Kind == OpKind.Register:
            {
                var hiSrc = ops.Read(ins, 0);
                Expr? unpacked = hiSrc switch
                {
                    VectorConstExpr vc when vc.Lanes.Count >= 4 => new PackedFloatsExpr(vc.Lane(2), vc.Lane(3), f.Single),
                    PackedFloat4Expr pf4 => new PackedFloatsExpr(pf4.Lane2, pf4.Lane3, f.Single),
                    StructChunkExpr ch when ch.Size > 8 => new StructChunkExpr(ch.Source, ch.Offset + 8, ch.Size - 8),
                    { Kind: ValueKind.Struct, Type: not null } when mem.ValueSize(hiSrc.Type) > 8 =>
                        new StructChunkExpr(hiSrc, 8, mem.ValueSize(hiSrc.Type) - 8),
                    Const128Expr c128 => new ConstExpr(unchecked((long)c128.Hi), ValueKind.I8),
                    _ => null,
                };
                if (unpacked is null) return false;
                writer.Write(ctx, ins, unpacked);
                return true;
            }
            case Mnemonic.Movd when ins.Op0Kind == OpKind.Register && ins.Op0Register.IsGPR32()
                                  && ins.Op1Kind == OpKind.Register && ins.Op1Register.IsXMM()
                                  && regs.Get(ins.Op1Register) is StructChunkExpr chMovd
                                  && ResolveFieldAt(chMovd.Source, chMovd.Offset, 4) is { } f4
                                  && f4.Type is not null && mem.ValueSize(f4.Type) == 4:
                regs.Set(ins.Op0Register, f4);
                return true;
            case Mnemonic.Movlhps when ins.Op0Kind == OpKind.Register:
            {
                // Low lanes preserved, upper lanes are the source's low
                // pair. An unproven destination lane 1 stays residue in
                // the pair rather than claiming the old register image.
                var dest = ops.Read(ins, 0);
                var src = ops.Read(ins, 1);
                var d1 = SelectLane(dest, 1);
                Diagnostics.ShapeCounters.Hit(
                    $"movlhps-merge:dest={dest.GetType().Name}/{dest.Kind}:lane1{(d1 is null ? "decline" : "proven")}");
                writer.Write(ctx, ins, d1 is not null
                    ? new PackedFloat4Expr(Lane0(dest), d1, Lane0(src),
                        SelectLane(src, 1) ?? new NativeExpr($"{src.Describe()}[1]", ValueKind.R4) { Producer = "lane" },
                        f.Single)
                    : new PackedFloatsExpr(Lane0(dest),
                        new NativeExpr($"{dest.Describe()}[1]", ValueKind.R4) { Producer = "lane" }, f.Single));
                return true;
            }
            case Mnemonic.Movhlps when ins.Op0Kind == OpKind.Register:
            {
                var dest = ops.Read(ins, 0);
                var src = ops.Read(ins, 1);
                var l0 = SelectLane(src, 2);
                var l1 = SelectLane(src, 3);
                if (l0 is null || l1 is null) return false;
                Diagnostics.ShapeCounters.Hit(
                    $"movhlps-merge:dest={dest.GetType().Name}/{dest.Kind}:src={src.GetType().Name}/{src.Kind}");
                writer.Write(ctx, ins, MergeUpperLanes(l0, l1, dest));
                return true;
            }
            case Mnemonic.Addps or Mnemonic.Subps or Mnemonic.Mulps or Mnemonic.Divps or Mnemonic.Vaddps or Mnemonic.Vsubps or Mnemonic.Vmulps or Mnemonic.Vdivps:
            {
                var bop = ins.Mnemonic is Mnemonic.Addps or Mnemonic.Vaddps ? CilOpCodes.Add
                    : ins.Mnemonic is Mnemonic.Subps or Mnemonic.Vsubps ? CilOpCodes.Sub
                    : ins.Mnemonic is Mnemonic.Mulps or Mnemonic.Vmulps ? CilOpCodes.Mul : CilOpCodes.Div;
                var aOp = ReadVecOrOperand(ins, ins.OpCount == 3 ? 1 : 0);
                var bOp = ReadVecOrOperand(ins, ins.OpCount - 1);
                if (TryExtract4Lanes(aOp, out var p0, out var p1, out var p2, out var p3)
                    && TryExtract4Lanes(bOp, out var q0, out var q1, out var q2, out var q3))
                {
                    writer.Write(ctx, ins, new PackedFloat4Expr(
                        new BinaryExpr(bop, p0, q0, ValueKind.R4),
                        new BinaryExpr(bop, p1, q1, ValueKind.R4),
                        new BinaryExpr(bop, p2, q2, ValueKind.R4),
                        new BinaryExpr(bop, p3, q3, ValueKind.R4), f.Single));
                    return true;
                }
                var (a0, a1) = Split2(aOp);
                var (b0, b1) = Split2(bOp);
                if (a0 is not null && a1 is not null && b0 is not null && b1 is not null)
                {
                    writer.Write(ctx, ins, new PackedFloatsExpr(new BinaryExpr(bop, a0, b0, ValueKind.R4), new BinaryExpr(bop, a1, b1, ValueKind.R4), f.Single));
                    return true;
                }
                if (TryExtract2Lanes(aOp, out var s0, out var s1)
                    && TryExtract2Lanes(bOp, out var t0, out var t1))
                {
                    writer.Write(ctx, ins, new PackedFloatsExpr(
                        new BinaryExpr(bop, s0, t0, ValueKind.R4),
                        new BinaryExpr(bop, s1, t1, ValueKind.R4), f.Single));
                    return true;
                }
                if (aOp.Kind == ValueKind.R4 && bOp.Kind == ValueKind.R4
                    && aOp is not (PackedFloat4Expr or PackedFloatsExpr or VectorConstExpr)
                    && bOp is not (PackedFloat4Expr or PackedFloatsExpr or VectorConstExpr))
                {
                    writer.Write(ctx, ins, new BinaryExpr(bop, aOp, bOp, ValueKind.R4));
                    return true;
                }
                return false;
            }
            case Mnemonic.Movlps or Mnemonic.Movhps:
                writer.Write(ctx, ins, ops.Read(ins, 1)); return true;
            case Mnemonic.Cvtps2pd:
                writer.Write(ctx, ins, new ConvExpr(ops.Read(ins, 1), f.Double)); return true;
            case Mnemonic.Cvtpd2ps:
                writer.Write(ctx, ins, new ConvExpr(ops.Read(ins, 1), f.Single)); return true;
            case Mnemonic.Sqrtpd:
            {
                // Packed double sqrt: lane-wise Math.Sqrt over the two double lanes;
                // a scalar source is lane 0 only.
                var src = ops.Read(ins, 1);
                if (src is PackedFloatsExpr pf)
                    writer.Write(ctx, ins, new PackedFloatsExpr(
                        new MathCallExpr("Sqrt", f.Double, pf.Lane0),
                        new MathCallExpr("Sqrt", f.Double, pf.Lane1), f.Double));
                else if (src.Kind == ValueKind.R8)
                    writer.Write(ctx, ins, new MathCallExpr("Sqrt", f.Double, src));
                else
                    return false;
                return true;
            }
            case Mnemonic.Cvtdq2pd:
            {
                // Packed int32 -> double conversion of the low two lanes.
                var src = ops.Read(ins, 1);
                if (src is PackedIntsExpr pi)
                    writer.Write(ctx, ins, new PackedFloatsExpr(
                        new ConvExpr(pi.Lo, f.Double), new ConvExpr(pi.Hi, f.Double), f.Double));
                else if (src.Kind == ValueKind.I4)
                    writer.Write(ctx, ins, new ConvExpr(src, f.Double));
                else
                    return false;
                return true;
            }
            case Mnemonic.Sqrtsd:
                writer.Write(ctx, ins, new MathCallExpr("Sqrt", f.Double, ops.Read(ins, 1))); return true;
            case Mnemonic.Sqrtss:
                writer.Write(ctx, ins, new ConvExpr(new MathCallExpr("Sqrt", f.Double, new ConvExpr(ops.Read(ins, 1), f.Double)), f.Single)); return true;
            case Mnemonic.Roundsd or Mnemonic.Roundss when ins.OpCount >= 3 && ins.Op2Kind == OpKind.Immediate8:
            {
                var roundName = (ins.Immediate8 & 3) switch
                {
                    0 => "Round",
                    1 => "Floor",
                    2 => "Ceiling",
                    _ => "Truncate",
                };
                var src = ops.Read(ins, 1);
                Expr result = ins.Mnemonic == Mnemonic.Roundsd
                    ? new MathCallExpr(roundName, f.Double, src)
                    : new ConvExpr(new MathCallExpr(roundName, f.Double, new ConvExpr(src, f.Double)), f.Single);
                writer.Write(ctx, ins, result);
                return true;
            }
            case Mnemonic.Movsldup or Mnemonic.Movshdup when ins.OpCount >= 2:
            {
                var isHigh = ins.Mnemonic == Mnemonic.Movshdup;
                var src = ReadVecOrOperand(ins, 1);
                var l0 = SelectLane(src, 0);
                var l1 = SelectLane(src, 1);
                var l2 = SelectLane(src, 2);
                var l3 = SelectLane(src, 3);
                if (l0 is not null && l1 is not null && l2 is not null && l3 is not null)
                {
                    writer.Write(ctx, ins, isHigh
                        ? new PackedFloat4Expr(l1, l1, l3, l3, f.Single)
                        : new PackedFloat4Expr(l0, l0, l2, l2, f.Single));
                    return true;
                }
                if (l0 is not null && l1 is not null)
                {
                    writer.Write(ctx, ins, isHigh
                        ? new PackedFloatsExpr(l1, l1, f.Single)
                        : new PackedFloatsExpr(l0, l0, f.Single));
                    return true;
                }
                var pick = isHigh ? l1 : l0;
                if (pick is not null)
                {
                    writer.Write(ctx, ins, pick);
                    return true;
                }
                return false;
            }
            case Mnemonic.Haddps when ins.OpCount >= 2:
            {
                var a = ReadVecOrOperand(ins, 0);
                var b = ReadVecOrOperand(ins, 1);
                var ha0 = SelectLane(a, 0);
                var ha1 = SelectLane(a, 1);
                var ha2 = SelectLane(a, 2);
                var ha3 = SelectLane(a, 3);
                var hb0 = SelectLane(b, 0);
                var hb1 = SelectLane(b, 1);
                var hb2 = SelectLane(b, 2);
                var hb3 = SelectLane(b, 3);
                if (ha0 is not null && ha1 is not null)
                {
                    var zero = new FloatExpr(0, single: true);
                    if (ha2 is null && ha3 is null && hb2 is null && hb3 is null
                        && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register)
                    {
                        writer.Write(ctx, ins, new BinaryExpr(CilOpCodes.Add, ha0, ha1, ValueKind.R4));
                        return true;
                    }
                    var r0 = new BinaryExpr(CilOpCodes.Add, ha0, ha1, ValueKind.R4);
                    var r1 = new BinaryExpr(CilOpCodes.Add, ha2 ?? zero, ha3 ?? zero, ValueKind.R4);
                    var r2 = new BinaryExpr(CilOpCodes.Add, hb0 ?? zero, hb1 ?? zero, ValueKind.R4);
                    var r3 = new BinaryExpr(CilOpCodes.Add, hb2 ?? zero, hb3 ?? zero, ValueKind.R4);
                    writer.Write(ctx, ins, new PackedFloat4Expr(r0, r1, r2, r3, f.Single));
                    return true;
                }
                return false;
            }
            case Mnemonic.Maxss or Mnemonic.Minss or Mnemonic.Maxsd or Mnemonic.Minsd:
            {
                // Bare maxss/minss is not Math.Max/Min: on NaN or an equal
                // signed-zero pair the hardware returns the second operand,
                // while Math.Max/Min propagate NaN. The exact form is the
                // ternary a > b ? a : b (max) / a < b ? a : b (min), whose
                // comparison is false on NaN and on equality, selecting the
                // second operand in both cases. Operands materialize first
                // so each evaluates exactly once, and packed upper lanes of
                // the destination survive (only lane 0 is written).
                var t = ins.Mnemonic is Mnemonic.Maxss or Mnemonic.Minss ? f.Single : f.Double;
                var isMax = ins.Mnemonic is Mnemonic.Maxss or Mnemonic.Maxsd;
                var dst = ops.Read(ins, 0);
                var a = MaterializeScalar(ctx, Lane0(dst), t);
                var b = MaterializeScalar(ctx, Lane0(ops.Read(ins, 1)), t);
                Expr lane0 = new CondSelectExpr(
                    new CompareExpr(isMax ? Condition.Gt : Condition.Lt, a, b), a, b, t);
                Expr result = dst switch
                {
                    PackedFloat4Expr pf4 when t == f.Single =>
                        new PackedFloat4Expr(lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3, f.Single),
                    PackedFloatsExpr pf when t == f.Single =>
                        new PackedFloatsExpr(lane0, pf.Lane1, f.Single),
                    _ => lane0,
                };
                Diagnostics.ShapeCounters.Hit($"minmax-nan-exact:{(isMax ? "max" : "min")}");
                writer.Write(ctx, ins, result);
                return true;
            }
            case Mnemonic.Andps or Mnemonic.Andpd when TryMatchAbsMaskOperand(ins, out var isDoubleAbs, out var valOp):
            {
                var src = ops.Read(ins, valOp);
                if (isDoubleAbs)
                    writer.Write(ctx, ins, new MathCallExpr("Abs", f.Double, src));
                else if (src is PackedFloat4Expr pf4)
                    writer.Write(ctx, ins, new PackedFloat4Expr(
                        new MathCallExpr("Abs", f.Single, pf4.Lane0),
                        new MathCallExpr("Abs", f.Single, pf4.Lane1),
                        new MathCallExpr("Abs", f.Single, pf4.Lane2),
                        new MathCallExpr("Abs", f.Single, pf4.Lane3), f.Single));
                else if (src is PackedFloatsExpr pf)
                    writer.Write(ctx, ins, new PackedFloatsExpr(new MathCallExpr("Abs", f.Single, pf.Lane0), new MathCallExpr("Abs", f.Single, pf.Lane1), f.Single));
                else
                    writer.Write(ctx, ins, new MathCallExpr("Abs", f.Single, src));
                return true;
            }
            case Mnemonic.Xorps or Mnemonic.Xorpd when !(ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register)
                                                       && IsFloatSignMask(ins):
            {
                var src = ops.Read(ins, 0);
                if (src is PackedFloatsExpr pf)
                    writer.Write(ctx, ins, new PackedFloatsExpr(new UnaryExpr(CilOpCodes.Neg, pf.Lane0), new UnaryExpr(CilOpCodes.Neg, pf.Lane1), f.Single));
                else
                    writer.Write(ctx, ins, new UnaryExpr(CilOpCodes.Neg, src));
                return true;
            }
            default:
                return false;
        }
    }

    /// <summary>Materializes a non-trivial scalar operand into a local so a
    /// multi-use form (the min/max ternary) evaluates it exactly once.</summary>
    private Expr MaterializeScalar(EmitContext ctx, Expr e, TypeSignature type)
    {
        if (e is LocalExpr or ArgExpr or ConstExpr or FloatExpr) return e;
        var tmp = regs.NewLocal(type);
        Expr.EmitAs(ctx, e, type);
        ctx.IL.Add(CilOpCodes.Stloc, tmp);
        return new LocalExpr(tmp);
    }

    /// <summary>
    /// <c>cdq; idiv r</c> → EAX = x / r, EDX = x % r (and <c>xor edx,edx; div r</c> → unsigned). Only lifted when the high
    /// half is provably the sign (or zero) extension of the dividend, so the 64/32-bit split is exact.
    /// </summary>
    private bool TryDivide(in Instruction ins)
    {
        var wide = ins.OpCount > 0 && (ins.Op0Kind == OpKind.Register ? ins.Op0Register.IsGPR64() : ins.MemorySize.GetSize() == 8);
        var kind = wide ? ValueKind.I8 : ValueKind.I4;
        var x = regs.Get(wide ? Register.RAX : Register.EAX);
        var high = regs.Get(wide ? Register.RDX : Register.EDX);
        var signed = ins.Mnemonic == Mnemonic.Idiv;
        var ok = signed
            ? high is BinaryExpr { Right: ConstExpr { Value: 31 or 63 } } sign && IsSign(sign, x)
            : high is ConstExpr { Value: 0 };
        if (!ok) return false;
        var divisor = ops.Read(ins, 0);
        regs.Set(wide ? Register.RAX : Register.EAX, new BinaryExpr(signed ? CilOpCodes.Div : CilOpCodes.Div_Un, x, divisor, kind));
        regs.Set(wide ? Register.RDX : Register.EDX, new BinaryExpr(signed ? CilOpCodes.Rem : CilOpCodes.Rem_Un, x, divisor, kind));
        return true;
    }

    private Expr ReadVecOrOperand(in Instruction ins, int opIndex)
    {
        if (opIndex == 1 && TryStaticMemAddr(ins, out var addr))
        {
            var span = reader.SliceMemory(addr, 16).Span;
            if (span.Length >= 16)
            {
                var l0 = new FloatExpr(BitConverter.UInt32BitsToSingle(reader.ReadU32(addr)), single: true);
                var l1 = new FloatExpr(BitConverter.UInt32BitsToSingle(reader.ReadU32(addr + 4)), single: true);
                var l2 = new FloatExpr(BitConverter.UInt32BitsToSingle(reader.ReadU32(addr + 8)), single: true);
                var l3 = new FloatExpr(BitConverter.UInt32BitsToSingle(reader.ReadU32(addr + 12)), single: true);
                return new PackedFloat4Expr(l0, l1, l2, l3, f.Single);
            }
        }
        return ops.Read(ins, opIndex);
    }

    private bool TryExtract4Lanes(Expr e, out Expr l0, out Expr l1, out Expr l2, out Expr l3)
    {
        l0 = l1 = l2 = l3 = null!;
        if (e is not (PackedFloat4Expr or VectorConstExpr { Lanes.Count: >= 4 } or { Kind: ValueKind.Struct, Type: not null }))
            return false;
        var s0 = SelectLane(e, 0);
        var s1 = SelectLane(e, 1);
        var s2 = SelectLane(e, 2);
        var s3 = SelectLane(e, 3);
        if (s0 is null || s1 is null || s2 is null || s3 is null) return false;
        l0 = s0; l1 = s1; l2 = s2; l3 = s3;
        return true;
    }

    private bool TryExtract2Lanes(Expr e, out Expr l0, out Expr l1)
    {
        l0 = l1 = null!;
        if (e is not (PackedFloatsExpr or PackedFloat4Expr or VectorConstExpr { Lanes.Count: >= 2 } or { Kind: ValueKind.Struct, Type: not null }))
            return false;
        var s0 = SelectLane(e, 0);
        var s1 = SelectLane(e, 1);
        if (s0 is null || s1 is null) return false;
        l0 = s0; l1 = s1;
        return true;
    }

    private static Expr Lane0(Expr e) => e is PackedFloatsExpr p ? p.Lane0
        : e is PackedFloat4Expr p4 ? p4.Lane0
        : e is VectorConstExpr vc && vc.Lanes.Count > 0 ? vc.Lane(0) : e;

    /// <summary>Low pair plus the held register's proven upper lanes, when its place names them.</summary>
    private Expr MergeUpperLanes(Expr lane0, Expr lane1, Expr held)
    {
        var lane2 = SelectLane(held, 2);
        var lane3 = SelectLane(held, 3);
        return lane2 is not null && lane3 is not null
            ? new PackedFloat4Expr(lane0, lane1, lane2, lane3, f.Single)
            : new PackedFloatsExpr(lane0, lane1, f.Single);
    }

    private Expr? SelectLane(Expr e, int lane, bool allowNativeFallback = false)
    {
        // A value that is already a four-lane pack addresses its lanes directly.
        if (e is PackedFloat4Expr packed)
            return lane switch { 0 => packed.Lane0, 1 => packed.Lane1, 2 => packed.Lane2, 3 => packed.Lane3, _ => null };
        var resolved = lane switch
        {
        0 => e is StructChunkExpr ch0 && ch0.Size >= 4 ? ResolveFieldAt(ch0.Source, ch0.Offset, 4) ?? Lane0(e)
            : StructFieldAt(e, 0) ?? Lane0(e),
        1 => StructFieldAt(e, 4)
            ?? LaneField(e, 1)
            ?? Split2(e).Item2,
        2 or 3 => e switch
        {
            PackedFloatsExpr { UpperZero: true } => new FloatExpr(0, single: true),
            VectorConstExpr vc when lane < vc.Lanes.Count => vc.Lane(lane),
            StructChunkExpr ch when lane * 4 + 4 <= ch.Size => ResolveFieldAt(ch.Source, ch.Offset + lane * 4, 4),
            { Kind: ValueKind.Struct, Type: not null } when lane * 4 + 4 <= mem.ValueSize(e.Type) => ResolveFieldAt(e, lane * 4, 4),
            FieldExpr => LaneField(e, lane),
            _ => null,
        },
        _ => null,
        };
        if (resolved is not null) return resolved;
        if (allowNativeFallback && !e.IsMarker)
        {
            Diagnostics.ShapeCounters.Hit(
                $"lane-decline:lane{lane}:expr={e.GetType().Name}/{e.Kind}:type={mem.TypeCategory(e.Type)}");
            var origin = e is LocalExpr local ? regs.GetSpillOrigin(local.Local) : null;
            Diagnostics.ShapeCounters.Hit(
                $"lane-decline-origin:lane{lane}:expr={e.GetType().Name}"
                + $":origin={origin?.GetType().Name ?? "none"}/{origin?.Kind}:origintype={mem.TypeCategory(origin?.Type)}");
            return lane == 0 ? e : new NativeExpr($"{e.Describe()}[{lane}]", ValueKind.R4) { Producer = "lane" };
        }
        return null;
    }


    /// <summary>
    /// Lane bytes of a float field are the containing value's field at the
    /// lane offset, when that field exists and is itself a float: for a
    /// struct instance the field is resolved on the struct value directly
    /// (a reference-style load cannot address it), for a reference instance
    /// through the ordinary field load. A non-float or missing next field
    /// declines; its bits are never reinterpreted by assumption.
    /// </summary>
    private Expr? LaneField(Expr e, int lane)
    {
        if (e is not FieldExpr fe) return null;
        var fieldOffset = mem.FindFieldOffset(fe);
        if (fieldOffset < 0)
        {
            Diagnostics.ShapeCounters.Hit(
                $"lane-field-decline:lane{lane}:reason=field-offset"
                + $":instance={fe.Instance.GetType().Name}/{fe.Instance.Kind}");
            return null;
        }
        var instance = fe.Instance is AddressExpr address ? address.Target : fe.Instance;
        var resolved = instance is { Kind: ValueKind.Struct, Type: not null }
            ? ResolveFieldAt(instance, fieldOffset + lane * 4, 4)
            : mem.Load(fe.Instance, null, 1, fieldOffset + lane * 4, 4);
        if (resolved is not { Kind: ValueKind.R4 })
        {
            // Generic decline shape only; keep this cheap and allocation
            // light so instrumentation cannot perturb lift budgets.
            Diagnostics.ShapeCounters.Hit(
                $"lane-field-decline:lane{lane}:reason=resolved-form"
                + $":instance={fe.Instance.GetType().Name}/{fe.Instance.Kind}"
                + $":resolved={resolved?.GetType().Name ?? "null"}/{resolved?.Kind}"
                + $":offsetmod{fieldOffset % 16}");
            return null;
        }
        Diagnostics.ShapeCounters.Hit($"lane-field-recovered:lane{lane}");
        return resolved;
    }

    private int ResolveFieldOffset(Expr source) =>
        source.Type is not null ? mem.TypeDefOf(source.Type) : -1;

    private Expr? ResolveFieldAt(Expr structValue, int offset, int desiredSize)
    {
        if (structValue.Type is null) return null;
        var td = mem.TypeDefOf(structValue.Type);
        return td >= 0 ? mem.StructField(structValue, td, offset, desiredSize: desiredSize) : null;
    }

    /// <summary>The float field at <paramref name="offset"/> of a 16-byte value, when it is a struct with such a field.</summary>
    private Expr? StructFieldAt(Expr e, int offset) =>
        e is { Kind: ValueKind.Struct, Type: not null } && offset + 4 <= mem.ValueSize(e.Type)
            ? ResolveFieldAt(e, offset, 4)
            : null;

    private (Expr?, Expr?) Split2(Expr e) => e switch
    {
        PackedFloatsExpr p => (p.Lane0, p.Lane1),
        VectorConstExpr vc when vc.Lanes.Count >= 2 => (vc.Lane(0), vc.Lane(1)),
        StructChunkExpr ch when ch.Size >= 8 && mem.TryLoadFloatPair(new AddressExpr(ch.Source), ch.Offset) is { } sp => (sp.Lane0, sp.Lane1),
        LocalExpr l when Expr.KindOf(l.Type) == ValueKind.Struct && mem.TryLoadFloatPair(new AddressExpr(l), 0) is { } lp => (lp.Lane0, lp.Lane1),
        FloatExpr { Value: 0 } => (new FloatExpr(0, true), new FloatExpr(0, true)),
        ConstExpr { Value: 0 } => (new FloatExpr(0, true), new FloatExpr(0, true)),
        FloatExpr { Kind: ValueKind.R8 } fd => Unpack64ToFloatPair(unchecked((ulong)BitConverter.DoubleToInt64Bits(fd.Value))),
        ConstExpr { Kind: ValueKind.I8 } c => Unpack64ToFloatPair(unchecked((ulong)c.Value)),
        _ => (null, null),
    };

    private static (Expr, Expr) Unpack64ToFloatPair(ulong bits) => (
        new FloatExpr(BitConverter.UInt32BitsToSingle(unchecked((uint)bits)), single: true),
        new FloatExpr(BitConverter.UInt32BitsToSingle(unchecked((uint)(bits >> 32))), single: true));

    private bool TryStaticMemAddr(in Instruction ins, out ulong addr)
    {
        if (ins.Op1Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand && reader.IsMapped(ins.IPRelativeMemoryAddress))
        {
            addr = ins.IPRelativeMemoryAddress;
            return true;
        }
        if (ins.Op1Kind == OpKind.Memory && reader.PointerSize == 4 && ins.MemoryBase == Register.None
            && ins.MemoryIndex == Register.None && ins.MemoryDisplacement32 != 0 && reader.IsMapped(ins.MemoryDisplacement32))
        {
            addr = ins.MemoryDisplacement32;
            return true;
        }
        addr = 0;
        return false;
    }

    private bool TryMatchAbsMaskOperand(in Instruction ins, out bool isDouble, out int valueOperand)
    {
        isDouble = false;
        valueOperand = 0;
        if (TryStaticMemAddr(ins, out var memAddr))
        {
            if (reader.ReadU32(memAddr) == 0x7FFFFFFF) { isDouble = false; valueOperand = 0; return true; }
            if (reader.ReadU64(memAddr) == 0x7FFF_FFFF_FFFF_FFFF) { isDouble = true; valueOperand = 0; return true; }
        }
        if (ins.Op1Kind == OpKind.Register && IsRegAbsMask(regs.Get(ins.Op1Register), out isDouble))
        {
            valueOperand = 0;
            return true;
        }
        if (ins.Op0Kind == OpKind.Register && IsRegAbsMask(regs.Get(ins.Op0Register), out isDouble))
        {
            valueOperand = 1;
            return true;
        }
        return false;
    }

    private static bool IsRegAbsMask(Expr e, out bool isDouble)
    {
        isDouble = false;
        switch (e)
        {
            case VectorConstExpr vc when vc.Lanes.Count >= 2 && vc.Lanes[0] == 0xFFFFFFFFu && vc.Lanes[1] == 0x7FFFFFFFu:
                isDouble = true;
                return true;
            case VectorConstExpr vc when vc.Lanes.Count > 0 && vc.Lanes[0] == 0x7FFFFFFFu:
                return true;
            case ConstExpr ce when (uint)ce.Value == 0x7FFFFFFFu:
                return true;
            case ConstExpr ce when (ulong)ce.Value == 0x7FFF_FFFF_FFFF_FFFFUL:
                isDouble = true;
                return true;
            case FloatExpr fe when (uint)BitConverter.SingleToInt32Bits((float)fe.Value) is 0x7FFFFFFFu:
                return true;
            case FloatExpr { Kind: ValueKind.R8 } fd when (ulong)BitConverter.DoubleToInt64Bits(fd.Value) == 0x7FFF_FFFF_FFFF_FFFFUL:
                isDouble = true;
                return true;
            default:
                return false;
        }
    }

    private bool IsFloatSignMask(in Instruction ins)
    {
        if (TryStaticMemAddr(ins, out var addr))
            return reader.ReadU32(addr) == 0x80000000u || reader.ReadU64(addr) == 0x80000000_00000000UL;
        if (ins.Op1Kind == OpKind.Register)
        {
            var e = regs.Get(ins.Op1Register);
            if (e is VectorConstExpr vc && vc.Lanes.Count > 0 && vc.Lanes[0] == 0x80000000u) return true;
            if (e is FloatExpr fe && ((uint)BitConverter.SingleToInt32Bits((float)fe.Value) == 0x80000000u || (ulong)BitConverter.DoubleToInt64Bits(fe.Value) == 0x80000000_00000000UL)) return true;
            if (e is ConstExpr ce && ((uint)ce.Value == 0x80000000u || (ulong)ce.Value == 0x80000000_00000000UL)) return true;
        }
        return false;
    }

    private static bool IsSub(BinaryExpr e) => e.Op.Code == CilCode.Sub;

    private static bool IsSign(BinaryExpr sign, Expr x) =>
        ReferenceEquals(sign.Left, x) || sign.Left is LocalExpr a && x is LocalExpr b && a.Local == b.Local
        || sign.Left is ConvExpr { Operand: var inner } && (ReferenceEquals(inner, x) || inner is LocalExpr c && x is LocalExpr d && c.Local == d.Local)
        || x is ConvExpr { Operand: var xi } && ReferenceEquals(sign.Left is ConvExpr { Operand: var si } ? si : sign.Left, xi);
}
