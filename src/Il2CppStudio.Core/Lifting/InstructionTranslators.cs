using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Move, arithmetic, SSE and stack-frame instructions. Values are built as expression trees in
/// <see cref="RegisterTracker"/>; only stores to memory emit CIL. <see cref="LastResult"/> records the value of the
/// last flag-setting arithmetic op for the branch translator.
/// </summary>
public sealed class InstructionTranslators(RegisterTracker regs, OperandReader ops, OperandWriter writer, CorLibTypeFactory f, ScalarIdioms? idioms = null)
{
    public Expr? LastResult { get; private set; }
    internal OperandWriter Writer => writer;

    public void ReplaceLastResult(Expr old, Expr replacement)
    {
        if (ReferenceEquals(LastResult, old)) LastResult = replacement;
    }

    public bool Translate(EmitContext ctx, in Instruction ins)
    {
        var m = ins.Mnemonic;
        if (TranslateFrame(ins)) return true;
        if (idioms?.TryTranslate(ctx, ins) == true) return true;
        switch (m)
        {
            case Mnemonic.Mov or Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movapd
                or Mnemonic.Movupd or Mnemonic.Movdqa or Mnemonic.Movdqu or Mnemonic.Movq or Mnemonic.Movd
                or Mnemonic.Movlpd or Mnemonic.Movhpd:
                Write(ctx, ins, MoveTyping.Retype(ins, ops.ReadMoveSource(ctx, ins))); return true;
            case Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd:
            {
                var extSrc = ops.Read(ins, 1);
                Write(ctx, ins, m == Mnemonic.Movzx && (extSrc is PackedBytesExpr || extSrc.Kind == ValueKind.Struct) && !ins.Op0Register.IsGPR64()
                    ? extSrc
                    : new ConvExpr(extSrc, ins.Op0Register.IsGPR64() ? f.Int64 : f.Int32));
                return true;
            }
            case Mnemonic.Cdqe: regs.Set(Register.RAX, new ConvExpr(regs.Get(Register.EAX), f.Int64)); return true;
            case Mnemonic.Cwde: regs.Set(Register.EAX, new ConvExpr(regs.Get(Register.AX), f.Int32)); return true;
            case Mnemonic.Lea:
                Write(ctx, ins, ops.AddressOf(ins)); return true;
            case Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Xorpd or Mnemonic.Pxor when IsSelf(ins):
                Write(ctx, ins, ins.Op0Register.IsXMM() ? new FloatExpr(0, true, fullXmmZero: true) : new ConstExpr(0, ins.Op0Register.IsGPR64() ? ValueKind.I8 : ValueKind.I4));
                return true;
            case Mnemonic.Add: return Binary(ctx, ins, CilOpCodes.Add);
            case Mnemonic.Sub: return Binary(ctx, ins, CilOpCodes.Sub);
            case Mnemonic.Imul or Mnemonic.Mul when ins.OpCount == 1:
            {
                // One-operand multiply: EDX:EAX (32-bit) or RDX:RAX (64-bit)
                // receives the full product. The 64-bit high half is exact
                // Math.BigMul, never a truncated 32-bit form; 8/16-bit forms
                // decline to residue rather than guess the accumulator split.
                var mulWidth = ins.Op0Kind == OpKind.Register
                    ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize();
                if (mulWidth is not (4 or 8))
                {
                    ShapeCounters.Hit($"mulhi-decline:width{mulWidth * 8}");
                    return false;
                }
                var mulRhs = ops.Read(ins, 0);
                ShapeCounters.Hit(
                    $"mulhi:width{mulWidth * 8}:{(m == Mnemonic.Imul ? "signed" : "unsigned")}"
                    + $":const{(mulRhs is ConstExpr || regs.Get(mulWidth == 8 ? Register.RAX : Register.EAX) is ConstExpr ? "yes" : "no")}");
                if (mulWidth == 8)
                {
                    var lhs64 = regs.Get(Register.RAX);
                    regs.Set(Register.RAX, new BinaryExpr(CilOpCodes.Mul, lhs64, mulRhs, ValueKind.I8));
                    regs.Set(Register.RDX, new MulHiExpr(lhs64, mulRhs, signed: m == Mnemonic.Imul, m == Mnemonic.Imul ? f.Int64 : f.UInt64));
                    return true;
                }
                var mulLhs = regs.Get(Register.EAX);
                regs.Set(Register.EAX, new BinaryExpr(CilOpCodes.Mul, mulLhs, mulRhs, ValueKind.I4));
                var wideProd = new BinaryExpr(CilOpCodes.Mul, new ConvExpr(mulLhs, f.Int64), new ConvExpr(mulRhs, f.Int64), ValueKind.I8);
                regs.Set(Register.EDX, new ConvExpr(new BinaryExpr(m == Mnemonic.Imul ? CilOpCodes.Shr : CilOpCodes.Shr_Un, wideProd, new ConstExpr(32, ValueKind.I4), ValueKind.I8), f.Int32));
                return true;
            }
            case Mnemonic.Imul when ins.OpCount == 2: return Binary(ctx, ins, CilOpCodes.Mul);
            case Mnemonic.Imul when ins.OpCount == 3:
                Write(ctx, ins, LastResult = new BinaryExpr(CilOpCodes.Mul, ops.Read(ins, 1), ops.Read(ins, 2), IntKind(ins))); return true;
            case Mnemonic.And: return Binary(ctx, ins, CilOpCodes.And);
            case Mnemonic.Or: return Binary(ctx, ins, CilOpCodes.Or);
            case Mnemonic.Xor: return Binary(ctx, ins, CilOpCodes.Xor);
            case Mnemonic.Shl: return Binary(ctx, ins, CilOpCodes.Shl);
            case Mnemonic.Sar: return Binary(ctx, ins, CilOpCodes.Shr);
            case Mnemonic.Shr: return Binary(ctx, ins, CilOpCodes.Shr_Un);
            case Mnemonic.Rol or Mnemonic.Ror when ins.Op1Kind is OpKind.Immediate8:
                return Rotate(ctx, ins);
            case Mnemonic.Shrd or Mnemonic.Shld when ins.OpCount == 3:
                return DoubleShift(ctx, ins, left: m == Mnemonic.Shld);
            case Mnemonic.Cmpxchg when ins.HasLockPrefix && ins.Op0Kind == OpKind.Memory && ins.Op1Kind == OpKind.Register:
                return CompareExchange(ctx, ins);
            case Mnemonic.Bt when ins.OpCount == 2:
            {
                // CF = selected bit; recorded as a result value for jb/jae/setb.
                var width = (ins.Op0Kind == OpKind.Register ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize()) * 8;
                if (width is not (32 or 64)) return false;
                var kind = width == 64 ? ValueKind.I8 : ValueKind.I4;
                var bit = ops.Read(ins, 1);
                Expr bitIdx = bit is ConstExpr bc
                    ? new ConstExpr(bc.Value & (width - 1), ValueKind.I4)
                    : new BinaryExpr(CilOpCodes.And, bit, new ConstExpr(width - 1, ValueKind.I4), ValueKind.I4);
                var bitValue = new BinaryExpr(CilOpCodes.And,
                    new BinaryExpr(CilOpCodes.Shr_Un, ops.Read(ins, 0), bitIdx, kind),
                    new ConstExpr(1, kind), kind);
                // CF outcome recorded as (bit > 0) for jb/jae/setb mapping.
                LastResult = new CompareExpr(Condition.Gt, bitValue, new ConstExpr(0, kind));
                return true;
            }
            case Mnemonic.Btr or Mnemonic.Bts or Mnemonic.Btc when ins.OpCount == 2:
                return BitTestModify(ctx, ins, setBit: m == Mnemonic.Bts, toggleBit: m == Mnemonic.Btc);
            case Mnemonic.Inc or Mnemonic.Dec:
                Write(ctx, ins, LastResult = new BinaryExpr(m == Mnemonic.Inc ? CilOpCodes.Add : CilOpCodes.Sub, ops.Read(ins, 0), new ConstExpr(1, IntKind(ins)), IntKind(ins)));
                return true;
            case Mnemonic.Neg or Mnemonic.Not:
                Write(ctx, ins, LastResult = new UnaryExpr(m == Mnemonic.Neg ? CilOpCodes.Neg : CilOpCodes.Not, ops.Read(ins, 0))); return true;
            case Mnemonic.Addss or Mnemonic.Addsd: return Float(ctx, ins, CilOpCodes.Add);
            case Mnemonic.Subss or Mnemonic.Subsd: return Float(ctx, ins, CilOpCodes.Sub);
            case Mnemonic.Mulss or Mnemonic.Mulsd: return Float(ctx, ins, CilOpCodes.Mul);
            case Mnemonic.Divss or Mnemonic.Divsd: return Float(ctx, ins, CilOpCodes.Div);
            case Mnemonic.Cvtsi2ss or Mnemonic.Cvtsd2ss or Mnemonic.Cvtdq2ps: Write(ctx, ins, new ConvExpr(ops.Read(ins, 1), f.Single)); return true;
            case Mnemonic.Cvtsi2sd or Mnemonic.Cvtss2sd: Write(ctx, ins, new ConvExpr(ops.Read(ins, 1), f.Double)); return true;
            case Mnemonic.Cvttss2si or Mnemonic.Cvttsd2si or Mnemonic.Cvtss2si or Mnemonic.Cvtsd2si:
                Write(ctx, ins, new ConvExpr(ops.Read(ins, 1), ins.Op0Register.IsGPR64() ? f.Int64 : f.Int32)); return true;
            case Mnemonic.Fld: PushX87(ops.Read(ins, 0)); return true;
            case Mnemonic.Fldz: PushX87(new FloatExpr(0, true)); return true;
            case Mnemonic.Fld1: PushX87(new FloatExpr(1, true)); return true;
            case Mnemonic.Fstp when ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.ST0:
                PopX87(); return true;
            case Mnemonic.Fstp or Mnemonic.Fst when ins.Op0Kind == OpKind.Memory:
                writer.Write(ctx, ins, regs.Get(Register.ST0));
                if (m == Mnemonic.Fstp) PopX87();
                return true;
            case Mnemonic.Fchs:
                regs.Set(Register.ST0, new UnaryExpr(CilOpCodes.Neg, regs.Get(Register.ST0))); return true;
            case Mnemonic.Fadd or Mnemonic.Faddp or Mnemonic.Fiadd:
                return X87BinOp(ins, CilOpCodes.Add, reverse: false, pop: m == Mnemonic.Faddp);
            case Mnemonic.Fsub or Mnemonic.Fsubp or Mnemonic.Fisub:
                return X87BinOp(ins, CilOpCodes.Sub, reverse: false, pop: m == Mnemonic.Fsubp);
            case Mnemonic.Fsubr or Mnemonic.Fsubrp or Mnemonic.Fisubr:
                return X87BinOp(ins, CilOpCodes.Sub, reverse: true, pop: m == Mnemonic.Fsubrp);
            case Mnemonic.Fmul or Mnemonic.Fmulp or Mnemonic.Fimul:
                return X87BinOp(ins, CilOpCodes.Mul, reverse: false, pop: m == Mnemonic.Fmulp);
            case Mnemonic.Fdiv or Mnemonic.Fdivp or Mnemonic.Fidiv:
                return X87BinOp(ins, CilOpCodes.Div, reverse: false, pop: m == Mnemonic.Fdivp);
            case Mnemonic.Fdivr or Mnemonic.Fdivrp or Mnemonic.Fidivr:
                return X87BinOp(ins, CilOpCodes.Div, reverse: true, pop: m == Mnemonic.Fdivrp);
            default: return false;
        }
    }

    internal void PushX87(Expr value)
    {
        if (regs.TryGet(Register.ST0, out var cur)) regs.Set(Register.ST1, cur);
        regs.Set(Register.ST0, value);
    }

    internal void PopX87()
    {
        if (regs.TryGet(Register.ST1, out var st1))
        {
            regs.Set(Register.ST0, st1);
            regs.Clobber(Register.ST1);
        }
        else
        {
            regs.Clobber(Register.ST0);
        }
    }

    private bool X87BinOp(in Instruction ins, CilOpCode op, bool reverse, bool pop)
    {
        if (ins.OpCount == 2 && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.ST1 && ins.Op1Register == Register.ST0)
        {
            var st1 = regs.Get(Register.ST1);
            var st0 = regs.Get(Register.ST0);
            var kind = st1.Kind == ValueKind.R8 || st0.Kind == ValueKind.R8 ? ValueKind.R8 : ValueKind.R4;
            var res = new BinaryExpr(op, reverse ? st0 : st1, reverse ? st1 : st0, kind);
            PopX87();
            regs.Set(Register.ST0, res);
            return true;
        }
        var fi = X87Op(ins);
        if (fi < 0) return false;
        var rhs = ops.Read(ins, fi);
        var cur = regs.Get(Register.ST0);
        var vk = cur.Kind == ValueKind.R8 || rhs.Kind == ValueKind.R8 || ins.MemorySize == MemorySize.Float64 ? ValueKind.R8 : ValueKind.R4;
        regs.Set(Register.ST0, new BinaryExpr(op, reverse ? rhs : cur, reverse ? cur : rhs, vk));
        if (pop) PopX87();
        return true;
    }

    private static int X87Op(in Instruction ins) =>
        ins.OpCount == 1 ? 0
        : ins.OpCount == 2 && ins.Op0Kind == OpKind.Register && ins.Op0Register == Register.ST0 ? 1
        : -1;

    /// <summary>push/pop/sub rsp/add rsp/mov reg,rsp: tracked for stack-slot canonicalization, no CIL.</summary>
    private bool TranslateFrame(in Instruction ins)
    {
        var rspDest = ins.Op0Kind == OpKind.Register && ins.Op0Register is Register.RSP or Register.ESP;
        switch (ins.Mnemonic)
        {
            case Mnemonic.Push:
            {
                // A push is a stack store like any other: tracking its value
                // in the canonical slot lets a later stack-argument read or
                // pop recover it instead of declining as never written.
                // Pushing rsp itself stores the pre-push rsp, which no
                // expression here names, so that form stays untracked.
                var pushed = ins.Op0Kind == OpKind.Register
                        && ins.Op0Register is Register.RSP or Register.ESP
                    ? null : ops.Read(ins, 0);
                regs.RspDelta += ArgumentLocations.PointerSize;
                if (pushed is not null)
                {
                    var key = regs.SlotKey(0);
                    writer.ForgetSlot(key);
                    regs.SetSlot(key, pushed, ArgumentLocations.PointerSize);
                    regs.NoteStoreForm(key, "push");
                }
                else
                {
                    // The untracked push overwrites whatever the slot held.
                    writer.ForgetSlot(regs.SlotKey(0));
                    regs.ClearSlot(regs.SlotKey(0), "push-rsp");
                    regs.NoteStoreForm(null, "push-rsp");
                }
                return true;
            }
            case Mnemonic.Pop:
                if (ins.Op0Kind == OpKind.Register)
                {
                    if (ins.Op0Register is not (Register.RSP or Register.ESP)
                        && !IsCalleeSaved32(ins.Op0Register)
                        && regs.GetSlot(regs.SlotKey(0)) is { } popped)
                        regs.Set(ins.Op0Register, popped);
                    else
                        regs.Clobber(ins.Op0Register);
                }
                regs.RspDelta -= ArgumentLocations.PointerSize;
                return true;
            case Mnemonic.Sub when rspDest && ins.Op1Kind != OpKind.Register:
                regs.RspDelta += unchecked((int)ins.GetImmediate(1)); return true;
            case Mnemonic.Add when rspDest && ins.Op1Kind != OpKind.Register:
                regs.RspDelta -= unchecked((int)ins.GetImmediate(1)); return true;
            case Mnemonic.Sub or Mnemonic.Add when rspDest && ins.Op1Kind == OpKind.Register
                && ArgumentLocations.Abi == NativeAbi.Win64
                && regs.Get(ins.Op1Register) is ConstExpr { Value: >= 0 and <= int.MaxValue and var size }:
                regs.RspDelta += ins.Mnemonic == Mnemonic.Sub ? size : -size;
                return true;
            case Mnemonic.And when rspDest:
                return true;   // dynamic stack realignment (and esp, -16) in Win32 prologues
            case Mnemonic.Mov when ins.Op1Kind == OpKind.Register && ins.Op1Register is Register.RSP or Register.ESP:
                regs.FrameCopy = ins.Op0Register; regs.FrameCopyDelta = regs.RspDelta;
                regs.Set(ins.Op0Register, new StackAddrPlaceholder(-regs.RspDelta)); return true;   // [reg+d] → stack slot
            case Mnemonic.Mov or Mnemonic.Lea when rspDest: return true;   // epilogue restore
            default: return false;
        }
    }

    private static bool IsCalleeSaved32(Register r) => r is Register.EBX or Register.ESI or Register.EDI or Register.EBP;

    private bool Binary(EmitContext ctx, in Instruction ins, CilOpCode op)
    {
        var left = ops.Read(ins, 0);
        var right = ops.Read(ins, 1);
        if (op == CilOpCodes.Shr_Un && left is StructChunkExpr chShr && right is ConstExpr { Value: (8 or 16 or 24) and var shBits }
            && chShr.Offset + (int)(shBits / 8) is var byteOff)
        {
            var resolved = ops.ResolveChunkField(chShr.Source, byteOff, 1);
            Write(ctx, ins, LastResult = resolved ?? new StructChunkExpr(chShr.Source, byteOff, Math.Max(1, chShr.Size - (int)(shBits / 8))));
            return true;
        }
        if (op == CilOpCodes.Shr_Un && ins.Op0Register.IsGPR64()
            && left is PackedIntsExpr pi && right is ConstExpr { Value: 32 })
        {
            Write(ctx, ins, LastResult = new PackedIntsExpr(pi.Hi, new ConstExpr(0, ValueKind.I4)));
            return true;
        }
        if (op == CilOpCodes.Shr_Un && ins.Op0Register.IsGPR64() && right is ConstExpr { Value: 32 }
            && ops.ReadNullableHighWord(left) is { } payload)
        {
            Write(ctx, ins, LastResult = payload);
            return true;
        }
        if (op == CilOpCodes.Add && right is ConstExpr { Value: > 0 and var disp })
        {
            if (ops.TryFieldAddress(left, disp) is { } addr)
            {
                Write(ctx, ins, LastResult = addr);
                return true;
            }
            if (left is AddressExpr ae && ops.TryOffsetArrayElement(ae, disp) is { } rebased)
            {
                Write(ctx, ins, LastResult = rebased);
                return true;
            }
            if (left is BinaryExpr { Op.Code: CilCode.Add, Left: var arrL, Right: var idxR }
                && ops.TryArrayElementAddress(arrL, idxR, disp) is { } arrAddr)
            {
                Write(ctx, ins, LastResult = arrAddr);
                return true;
            }
        }
        // Fold integer constant arithmetic. Beyond tidiness this is what lets ILSpy expand
        // `newarr; ldtoken field; RuntimeHelpers.InitializeArray` into a real array initializer: the helper requires the
        // array length to be a literal, and lifted code routinely computes it as `0 + <n>` from the native sequence.
        var kind = IntKind(ins);
        if (FoldInt(op, left, right, kind) is { } folded)
        {
            Write(ctx, ins, LastResult = folded);
            return true;
        }
        Write(ctx, ins, LastResult = new BinaryExpr(op, left, right, kind));
        return true;
    }

    private static ConstExpr? FoldInt(CilOpCode op, Expr left, Expr right, ValueKind kind)
    {
        if (left is not ConstExpr lc || right is not ConstExpr rc) return null;
        if (lc.Kind is not (ValueKind.I4 or ValueKind.I8) || rc.Kind is not (ValueKind.I4 or ValueKind.I8)) return null;
        if (kind == ValueKind.I4)
        {
            var a = unchecked((int)lc.Value);
            var b = unchecked((int)rc.Value);
            int? r = op.Code switch
            {
                CilCode.Add => unchecked(a + b),
                CilCode.Sub => unchecked(a - b),
                CilCode.Mul => unchecked(a * b),
                CilCode.And => a & b,
                CilCode.Or => a | b,
                CilCode.Xor => a ^ b,
                CilCode.Shl => a << (b & 31),
                CilCode.Shr => a >> (b & 31),
                CilCode.Shr_Un => unchecked((int)((uint)a >> (b & 31))),
                _ => null,
            };
            return r is { } value ? new ConstExpr(value, ValueKind.I4) : null;
        }
        var x = lc.Value;
        var y = rc.Value;
        long? wide = op.Code switch
        {
            CilCode.Add => unchecked(x + y),
            CilCode.Sub => unchecked(x - y),
            CilCode.Mul => unchecked(x * y),
            CilCode.And => x & y,
            CilCode.Or => x | y,
            CilCode.Xor => x ^ y,
            CilCode.Shl => x << (int)(y & 63),
            CilCode.Shr => x >> (int)(y & 63),
            CilCode.Shr_Un => unchecked((long)((ulong)x >> (int)(y & 63))),
            _ => null,
        };
        return wide is { } w ? new ConstExpr(w, ValueKind.I8) : null;
    }

    private bool Float(EmitContext ctx, in Instruction ins, CilOpCode op)
    {
        var single = ins.Mnemonic.ToString().EndsWith("ss", StringComparison.Ordinal);
        Write(ctx, ins, new BinaryExpr(op, ops.Read(ins, 0), ops.Read(ins, 1), single ? ValueKind.R4 : ValueKind.R8));
        return true;
    }

    private static ValueKind IntKind(in Instruction ins) =>
        (ins.Op0Kind == OpKind.Register ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize()) == 8 ? ValueKind.I8 : ValueKind.I4;

    private static bool IsSelf(in Instruction ins) =>
        ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register && ins.Op0Register == ins.Op1Register;

    private bool Rotate(EmitContext ctx, in Instruction ins)
    {
        var bitWidth = (ins.Op0Kind == OpKind.Register ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize()) * 8;
        if (bitWidth is not (8 or 16 or 32 or 64)) return false;
        var count = (int)(ins.GetImmediate(1) % (ulong)bitWidth);
        var val = ops.Read(ins, 0);
        if (count == 0)
        {
            Write(ctx, ins, val);
            return true;
        }
        var kind = bitWidth == 64 ? ValueKind.I8 : ValueKind.I4;
        if (bitWidth < 32)
        {
            var mask = (1L << bitWidth) - 1L;
            val = new BinaryExpr(CilOpCodes.And, val, new ConstExpr(mask, ValueKind.I4), ValueKind.I4);
        }
        var lshift = ins.Mnemonic == Mnemonic.Rol ? count : bitWidth - count;
        var rshift = bitWidth - lshift;
        var left = new BinaryExpr(CilOpCodes.Shl, val, new ConstExpr(lshift, ValueKind.I4), kind);
        var right = new BinaryExpr(CilOpCodes.Shr_Un, val, new ConstExpr(rshift, ValueKind.I4), kind);
        Expr rotated = new BinaryExpr(CilOpCodes.Or, left, right, kind);
        if (bitWidth < 32)
        {
            var mask = (1L << bitWidth) - 1L;
            rotated = new BinaryExpr(CilOpCodes.And, rotated, new ConstExpr(mask, ValueKind.I4), ValueKind.I4);
        }
        Write(ctx, ins, rotated);
        return true;
    }

    private bool DoubleShift(EmitContext ctx, in Instruction ins, bool left)
    {
        var width = (ins.Op0Kind == OpKind.Register ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize()) * 8;
        if (width is not (32 or 64)) return false;
        var kind = width == 64 ? ValueKind.I8 : ValueKind.I4;
        var dst = ops.Read(ins, 0);
        var src = ops.Read(ins, 1);
        var cnt = ops.Read(ins, 2);
        var maskVal = width - 1;

        if (cnt is ConstExpr cc)
        {
            var shift = (int)(cc.Value & maskVal);
            if (shift == 0)
            {
                Write(ctx, ins, LastResult = dst);
                return true;
            }
            var inv = width - shift;
            if (dst is ConstExpr dc && src is ConstExpr sc)
            {
                if (width == 32)
                {
                    var d = unchecked((uint)dc.Value);
                    var s = unchecked((uint)sc.Value);
                    var res32 = left ? (d << shift) | (s >> inv) : (d >> shift) | (s << inv);
                    Write(ctx, ins, LastResult = new ConstExpr(unchecked((int)res32), ValueKind.I4));
                    return true;
                }
                var d64 = unchecked((ulong)dc.Value);
                var s64 = unchecked((ulong)sc.Value);
                var res64 = left ? (d64 << shift) | (s64 >> inv) : (d64 >> shift) | (s64 << inv);
                Write(ctx, ins, LastResult = new ConstExpr(unchecked((long)res64), ValueKind.I8));
                return true;
            }
            var scExpr = new ConstExpr(shift, ValueKind.I4);
            var icExpr = new ConstExpr(inv, ValueKind.I4);
            var partA = new BinaryExpr(left ? CilOpCodes.Shl : CilOpCodes.Shr_Un, dst, scExpr, kind);
            var partB = new BinaryExpr(left ? CilOpCodes.Shr_Un : CilOpCodes.Shl, src, icExpr, kind);
            Write(ctx, ins, LastResult = new BinaryExpr(CilOpCodes.Or, partA, partB, kind));
            return true;
        }

        var masked = new BinaryExpr(CilOpCodes.And, cnt, new ConstExpr(maskVal, ValueKind.I4), ValueKind.I4);
        var remShift = new BinaryExpr(CilOpCodes.Sub, new ConstExpr(width - 1, ValueKind.I4), masked, ValueKind.I4);
        var aExpr = new BinaryExpr(left ? CilOpCodes.Shl : CilOpCodes.Shr_Un, dst, masked, kind);
        var srcPreShift = new BinaryExpr(left ? CilOpCodes.Shr_Un : CilOpCodes.Shl, src, new ConstExpr(1, ValueKind.I4), kind);
        var bExpr = new BinaryExpr(left ? CilOpCodes.Shr_Un : CilOpCodes.Shl, srcPreShift, remShift, kind);
        var combined = new BinaryExpr(CilOpCodes.Or, aExpr, bExpr, kind);
        var condType = kind == ValueKind.I8 ? f.Int64 : f.Int32;
        Write(ctx, ins, LastResult = new CondSelectExpr(new CompareExpr(Condition.Eq, masked, new ConstExpr(0, ValueKind.I4)), dst, combined, condType));
        return true;
    }

    private bool BitTestModify(EmitContext ctx, in Instruction ins, bool setBit, bool toggleBit = false)
    {
        var width = (ins.Op0Kind == OpKind.Register ? ins.Op0Register.GetSize() : ins.MemorySize.GetSize()) * 8;
        if (width is not (32 or 64)) return false;
        var kind = width == 64 ? ValueKind.I8 : ValueKind.I4;
        var dst = ops.Read(ins, 0);
        var bit = ops.Read(ins, 1);

        Expr bitIdx = bit is ConstExpr bc
            ? new ConstExpr(bc.Value & (width - 1), ValueKind.I4)
            : new BinaryExpr(CilOpCodes.And, bit, new ConstExpr(width - 1, ValueKind.I4), ValueKind.I4);
        Expr mask = bitIdx is ConstExpr bci
            ? new ConstExpr(width == 64 ? 1L << (int)bci.Value : unchecked((int)(1u << (int)bci.Value)), kind)
            : new BinaryExpr(CilOpCodes.Shl, new ConstExpr(1, kind), bitIdx, kind);
        Expr updated = toggleBit
            ? new BinaryExpr(CilOpCodes.Xor, dst, mask, kind)
            : setBit
                ? new BinaryExpr(CilOpCodes.Or, dst, mask, kind)
                : new BinaryExpr(CilOpCodes.And, dst,
                    mask is ConstExpr mc ? new ConstExpr(~mc.Value, kind) : new UnaryExpr(CilOpCodes.Not, mask), kind);
        Write(ctx, ins, updated);
        return true;
    }

    /// <summary>
    /// Inline <c>lock cmpxchg [addr], src</c> with the comparand in RAX: the inlined
    /// <c>Interlocked.CompareExchange(ref location, value, comparand)</c>. Two proven
    /// forms: (1) the address resolves to a typed lvalue (field/static/array
    /// element/local) whose type width matches the operand size and both value and
    /// comparand are passable as that type; (2) pointer form — the address is
    /// proven address arithmetic over non-native expressions and value/comparand
    /// prove the exchanged kind (reference/long/int), emitted as
    /// <c>CompareExchange(ref *(T*)addr, value, comparand)</c>, the exact native
    /// semantics with the unsafe pointer visible. Native/marker operands decline
    /// to visible residue. The result (original value) lands in RAX and ZF is
    /// recorded as the equality comparison for the following cmov/branch.
    /// </summary>
    private bool CompareExchange(EmitContext ctx, in Instruction ins)
    {
        var size = ins.MemorySize.GetSize();
        if (size is not (4 or 8)) return false;
        var addressExpr = ops.AddressOf(ins);
        if (addressExpr is MarkerExpr { Marker: MarkerKind.StaticFields } staticBase)
            addressExpr = ops.TryFieldAddress(staticBase, unchecked((long)ins.MemoryDisplacement64));
        if (addressExpr is not AddressExpr { Target: LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr } address)
        {
            var baseExpr = regs.Get(ins.MemoryBase);
            var disp = unchecked((long)ins.MemoryDisplacement64);
            if (baseExpr is LocalExpr baseLocal)
            {
                var prov = regs.GetLocalProvenance(baseLocal.Local);
                var origin = regs.GetSpillOrigin(baseLocal.Local);
                ShapeCounters.Hit($"cas-decline:base-provenance:{prov.Kind}:origin={origin?.GetType().Name ?? "none"}/{origin?.Kind.ToString() ?? "-"}");
            }
            ShapeCounters.Hit($"cas-decline:address:{addressExpr?.GetType().Name ?? "null"}"
                + (addressExpr is AddressExpr ae ? $":{ae.Target.GetType().Name}" : "")
                + $":base={baseExpr.GetType().Name}/{baseExpr.Kind}/{baseExpr.Type?.ElementType.ToString() ?? "notype"}"
                + $":disp{(disp == 0 ? "0" : disp is > 0 and <= 64 ? "small" : disp > 64 ? "large" : "neg")}"
                + $":idx{(ins.MemoryIndex == Register.None ? "no" : $"scale{ins.MemoryIndexScale}")}:size{size}");
            return CompareExchangePointer(ctx, ins, addressExpr, size);
        }
        var type = address.Target.Type;
        if (type is ByReferenceTypeSignature byRef) type = byRef.BaseType;
        if (type is null or GenericParameterSignature)
        {
            ShapeCounters.Hit($"cas-decline:type:{(type is null ? "null" : "generic-param")}");
            return false;
        }
        var kind = Expr.KindOf(type);
        var widthOk = kind switch
        {
            ValueKind.Ref => size == 8,
            ValueKind.I4 or ValueKind.R4 => size == 4,
            ValueKind.I8 or ValueKind.R8 => size == 8,
            _ => false,
        };
        if (!widthOk)
        {
            ShapeCounters.Hit($"cas-decline:width:{kind}:{size}");
            return false;
        }
        var value = ops.Read(ins, 1);
        var comparand = regs.Get(size == 4 ? Register.EAX : Register.RAX);
        if (kind == ValueKind.Ref)
        {
            // Per-arm provenance: a long spill proven reference-or-null on every
            // arm passes as the reference it holds, via its typed view.
            value = regs.ProvenanceRefView(value) ?? value;
            comparand = regs.ProvenanceRefView(comparand) ?? comparand;
        }
        bool Passable(Expr e) => kind == ValueKind.Ref
            ? e is ConstExpr { Value: 0 } || e is not (MarkerExpr or NativeExpr) && e.Kind == ValueKind.Ref
            : e is not (MarkerExpr or NativeExpr) && e.Kind == kind;
        if (!Passable(value) || !Passable(comparand))
        {
            ShapeCounters.Hit($"cas-decline:passable:{kind}:value={value.GetType().Name}/{value.Kind}:comparand={comparand.GetType().Name}/{comparand.Kind}");
            return false;
        }
        ShapeCounters.Hit($"cas-recovered:{kind}");
        return EmitCompareExchange(ctx, () => address.Emit(ctx), type, kind, value, comparand);
    }

    /// <summary>
    /// Pointer-form compare-exchange: address arithmetic that did not resolve to a
    /// typed lvalue (a long spill holding the address, base+index+displacement over
    /// a native structure) still has exact managed semantics when value and
    /// comparand prove the exchanged kind. Declines when any operand is native or
    /// a marker, or the kind has no Interlocked overload.
    /// </summary>
    private bool CompareExchangePointer(EmitContext ctx, in Instruction ins, Expr? addressExpr, int size)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_POINTER_CAS") == "1") return false;
        if (addressExpr is null or MarkerExpr or NativeExpr)
        {
            ShapeCounters.Hit($"cas-decline:pointer-address:{addressExpr?.GetType().Name ?? "null"}");
            return false;
        }
        if (ContainsNative(addressExpr))
        {
            ShapeCounters.Hit("cas-decline:pointer-address-contains-native");
            return false;
        }
        var value = ops.Read(ins, 1);
        var comparand = regs.Get(size == 4 ? Register.EAX : Register.RAX);
        value = regs.ProvenanceRefView(value) ?? value;
        comparand = regs.ProvenanceRefView(comparand) ?? comparand;
        bool Clean(Expr e) => e is not (MarkerExpr or NativeExpr) && !ContainsNative(e);
        if (!Clean(value) || !Clean(comparand))
        {
            ShapeCounters.Hit($"cas-decline:pointer-operand:value={value.GetType().Name}/{value.Kind}:comparand={comparand.GetType().Name}/{comparand.Kind}");
            if (comparand is NativeExpr nativeComparand)
                ShapeCounters.Hit($"cas-decline:comparand-native-shape:{(nativeComparand.Text.StartsWith("*(", StringComparison.Ordinal) ? "deref" : nativeComparand.Text.StartsWith("global_", StringComparison.Ordinal) ? "global" : nativeComparand.Text.Length <= 4 ? "register" : "other")}");
            return false;
        }

        var f = ctx.Module.CorLibTypeFactory;
        TypeSignature? type;
        ValueKind kind;
        if (size == 8 && IsRefOperand(value) && IsRefOperand(comparand))
        {
            kind = ValueKind.Ref;
            type = value.Type is { } vt && Expr.KindOf(vt) == ValueKind.Ref ? vt : f.Object;
        }
        else if (size == 8 && value.Kind == ValueKind.I8 && comparand.Kind == ValueKind.I8)
        {
            kind = ValueKind.I8;
            type = f.Int64;
        }
        else if (size == 4 && value.Kind == ValueKind.I4 && comparand.Kind == ValueKind.I4)
        {
            kind = ValueKind.I4;
            type = f.Int32;
        }
        else
        {
            ShapeCounters.Hit($"cas-decline:pointer-kind:size{size}:value={value.Kind}:comparand={comparand.Kind}");
            return false;
        }
        ShapeCounters.Hit($"cas-recovered-pointer:{kind}");
        return EmitCompareExchange(ctx, () =>
        {
            addressExpr.Emit(ctx);
            if (addressExpr.Kind is ValueKind.I8 or ValueKind.I4)
                ctx.IL.Add(CilOpCodes.Conv_I);
        }, type, kind, value, comparand);

        static bool IsRefOperand(Expr e) =>
            e is ConstExpr { Value: 0 } || e.Kind == ValueKind.Ref;
    }

    private static bool ContainsNative(Expr expr) => expr switch
    {
        NativeExpr or MarkerExpr => true,
        BinaryExpr b => ContainsNative(b.Left) || ContainsNative(b.Right),
        UnaryExpr u => ContainsNative(u.Operand),
        ConvExpr c => ContainsNative(c.Operand),
        AddressExpr a => ContainsNative(a.Target),
        FieldExpr fld => ContainsNative(fld.Instance),
        ArrayElementExpr ae => ContainsNative(ae.Array) || ContainsNative(ae.Index),
        _ => false,
    };

    private bool EmitCompareExchange(EmitContext ctx, Action emitAddress, TypeSignature type,
        ValueKind kind, Expr value, Expr comparand)
    {
        var interlocked = new TypeReference(ctx.Module, ctx.Module.CorLibTypeFactory.CorLibScope,
            "System.Threading", "Interlocked");
        IMethodDescriptor method;
        if (kind == ValueKind.Ref)
        {
            var parameter = new GenericParameterSignature(GenericParameterType.Method, 0);
            var signature = MethodSignature.CreateStatic(parameter, 1,
                [new ByReferenceTypeSignature(parameter), parameter, parameter]);
            method = new MethodSpecification(new MemberReference(interlocked, "CompareExchange", signature),
                new GenericInstanceMethodSignature([type]));
        }
        else
        {
            var signature = MethodSignature.CreateStatic(type,
                [new ByReferenceTypeSignature(type), type, type]);
            method = new MemberReference(interlocked, "CompareExchange", signature);
        }
        emitAddress();
        Expr.EmitAs(ctx, value, type);
        Expr.EmitAs(ctx, comparand, type);
        ctx.IL.Add(CilOpCodes.Call, method);
        var resultLocal = regs.NewLocal(type);
        ctx.IL.Add(CilOpCodes.Stloc, resultLocal);
        var result = new LocalExpr(resultLocal);
        regs.Set(Register.RAX, result);
        LastResult = new CompareExpr(Condition.Ne, result, comparand);
        return true;
    }

    private void Write(EmitContext ctx, in Instruction ins, Expr value) => writer.Write(ctx, ins, value);
}
