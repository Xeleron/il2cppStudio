using System.Globalization;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm32;

public sealed partial class Arm32Lifter
{
    private sealed partial class Translator
    {
        private void TranslateOne(EmitContext ctx, in Arm32Insn ins)
        {
            var m = ins.Mnemonic;
            if (m is "dmb" or "dsb" or "isb" or "clrex")
            {
                // Memory/exclusive-monitor barriers are ordering semantics; keep them visible residue
                // instead of silently dropping them.
                Unsupported++;
                ctx.IL.Add(CilOpCodes.Ldstr, $"{m} {ins.Operands}".Trim());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                return;
            }
            if (m is "push" or "vpush" or "pop" or "vpop" or "nop" or "pld")
            {
                if (m is "push" or "vpush" or "pop" or "vpop")
                {
                    var delta = Math.Max(4, (ins.Operands.Split(',').Length) * (m.StartsWith('v') ? 8 : 4));
                    _spDelta += m.EndsWith("push") ? delta : -delta;
                }
                return;
            }
            if (m is "udf" or "bkpt")
            {
                ctx.IL.Add(CilOpCodes.Ldnull);
                ctx.IL.Add(CilOpCodes.Throw);
                return;
            }
            if (m is "bl" or "blx")
            {
                if (TryParseHexOrDec(ins.Operands, out var target))
                    EmitCallTarget(ctx, target);
                else if (_regs.TryGetValue(ins.Operands.Trim(), out var targetExpr) && targetExpr is ConstExpr tc && tc.Value != 0)
                    EmitCallTarget(ctx, unchecked((uint)tc.Value));
                else if (_regs.TryGetValue(ins.Operands.Trim(), out var mExpr) && mExpr is MarkerExpr { Marker: MarkerKind.MethodInfo } mi)
                {
                    var (miIdx, spIdx) = mi.Usage switch
                    {
                        { Kind: MetadataUsageKind.MethodDef } md => (md.Index, -1),
                        { Kind: MetadataUsageKind.MethodRef } mr when (uint)mr.Index < (uint)_sym.Registration.MethodSpecs.Count =>
                            (_sym.Registration.MethodSpecs[mr.Index].MethodDefinitionIndex, mr.Index),
                        _ => (mi.Index, -1),
                    };
                    if (!EmitManagedCall(ctx, miIdx, spIdx))
                    {
                        Unresolved++;
                        ctx.IL.Add(CilOpCodes.Ldstr, $"arm32_indirect@{ins.Address:X}");
                        Emit4Args(ctx);
                        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                        _regs["r0"] = StoreI64ToI32(ctx);
                    }
                }
                else
                {
                    Unresolved++;
                    ctx.IL.Add(CilOpCodes.Ldstr, $"arm32_indirect@{ins.Address:X}");
                    Emit4Args(ctx);
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
                    _regs["r0"] = StoreI64ToI32(ctx);
                }
                _flagKind = Arm32FlagKind.Unknown;
                _flagL = _flagR = null;
                return;
            }
            if (m is "vmrs" or "vmsr")
            {
                // FPSCR transfer: the destination register (vmrs) must not keep its stale value, and
                // writing FPSCR (vmsr) changes rounding/exception state. Both stay visible residue.
                Unsupported++;
                var vmOps = SplitArgs(ins.Operands);
                if (m == "vmrs" && vmOps.Length >= 1 && IsRegisterName(vmOps[0]))
                    _regs[vmOps[0]] = new NativeExpr($"unhandled:{m}", ValueKind.I4);
                else
                {
                    ctx.IL.Add(CilOpCodes.Ldstr, $"{m} {ins.Operands}".Trim());
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                }
                return;
            }

            var baseMnem = StripConditionSuffix(m, out var condSuffix);
            var setsFlags = false;
            var flagSetting = baseMnem is "movs" or "adds" or "subs" or "adcs" or "sbcs" or "rsbs" or "muls" or "ands" or "orrs" or "eors" or "bics" or "mvns" or "lsls" or "lsrs" or "asrs" or "rors";
            var flagSettingMnemonic = flagSetting ? baseMnem : null;
            if (flagSetting)
            {
                setsFlags = baseMnem is "adds" or "subs";
                baseMnem = baseMnem[..^1];
            }

            CilInstructionLabel? skipCond = null;
            if (condSuffix is not null && BuildBranchCondition(ins, condSuffix) is { } condExpr)
            {
                if (baseMnem == "mov")
                {
                    var parts = SplitArgs(ins.Operands);
                    if (parts.Length >= 2)
                    {
                        var dst = parts[0];
                        var cur = _regs.TryGetValue(dst, out var existing) ? existing : new ConstExpr(0, ValueKind.I4);
                        var newVal = parts.Length == 3 ? ReadShiftedOperand(ins, parts, 1) : ReadOperand(ins, parts[1], preferFloat: false);
                        var t = newVal.Type ?? cur.Type ?? _f.Int32;
                        var l = NewLocal(t);
                        var elseLbl = new CilInstructionLabel();
                        var endLbl = new CilInstructionLabel();
                        condExpr.Emit(ctx);
                        ctx.IL.Add(CilOpCodes.Brfalse, elseLbl);
                        Expr.EmitAs(ctx, newVal, t);
                        ctx.IL.Add(CilOpCodes.Stloc, l);
                        ctx.IL.Add(CilOpCodes.Br, endLbl);
                        elseLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                        Expr.EmitAs(ctx, cur, t);
                        ctx.IL.Add(CilOpCodes.Stloc, l);
                        endLbl.Instruction = ctx.IL.Add(CilOpCodes.Nop);
                        _regs[dst] = new LocalExpr(l);
                        return;
                    }
                }
                skipCond = new CilInstructionLabel();
                condExpr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Brfalse, skipCond);
            }

            var ops = SplitArgs(ins.Operands);
            switch (baseMnem)
            {
                case "mov" or "movw" when ops.Length is 2 or 3:
                {
                    var val = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], preferFloat: false);
                    if (ops[0] == "sp")
                    {
                        if (val is StackAddrPlaceholder sp) _spDelta = -sp.Key;
                    }
                    else if (ops[1] == "sp" && ops.Length == 2)
                    {
                        var spSlot = new StackAddrPlaceholder(-_spDelta);
                        _regs[ops[0]] = spSlot;
                        if (ops[0] == "fp") _fpSlotKey = spSlot.Key;
                    }
                    else
                    {
                        _regs[ops[0]] = val;
                    }
                    break;
                }
                case "movt" when ops.Length == 2:
                    if (TryParseImm(ops[1], out var hi16))
                    {
                        var lo16 = _regs.TryGetValue(ops[0], out var prev) && prev is ConstExpr lc ? (uint)lc.Value & 0xFFFFu : 0u;
                        _regs[ops[0]] = new ConstExpr(unchecked((int)(((uint)hi16 << 16) | lo16)), ValueKind.I4);
                    }
                    break;
                case "mvn" when ops.Length is 2 or 3:
                {
                    var rhs = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], preferFloat: false);
                    _regs[ops[0]] = rhs is ConstExpr rc
                        ? new ConstExpr(unchecked((int)~(uint)rc.Value), ValueKind.I4)
                        : new UnaryExpr(CilOpCodes.Not, rhs);
                    break;
                }
                case "vmov" or "vmov.f32" or "vmov.f64" when ops.Length == 2:
                {
                    // Preserve softfp int <-> single typing seamlessly without losing float or int type info!
                    var dst = ops[0];
                    var src = ops[1];
                    if (src.StartsWith('#'))
                    {
                        _regs[dst] = ReadOperand(ins, src, preferFloat: true, isDouble: baseMnem == "vmov.f64" || dst.StartsWith('d'));
                    }
                    else
                    {
                        var srcExpr = ReadReg(src);
                        if (dst.StartsWith('s') && srcExpr is ConstExpr cBits && cBits.Value != 0)
                            _regs[dst] = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cBits.Value)), true);
                        else if (dst.StartsWith('d') && srcExpr is ConstExpr cZero && cZero.Value == 0)
                            _regs[dst] = new FloatExpr(0d, false);
                        else
                            _regs[dst] = srcExpr;
                    }
                    break;
                }
                case "vmov" or "vmov.i32" or "vmov.i16" or "vmov.i8" or "vmov.i64" when ops.Length == 2 && ops[0].StartsWith('q'):
                {
                    var val = ReadOperand(ins, ops[1], preferFloat: false);
                    _regs[ops[0]] = val;
                    if (int.TryParse(ops[0][1..], out var qIdx))
                    {
                        _regs[$"d{qIdx * 2}"] = val;
                        _regs[$"d{qIdx * 2 + 1}"] = val;
                    }
                    break;
                }
                case "vmov" or "vmov.i32" or "vmov.i16" or "vmov.i8" or "vmov.i64" when ops.Length == 2:
                    _regs[ops[0]] = ReadOperand(ins, ops[1], preferFloat: false);
                    break;
                case "vmov" when ops.Length == 3:
                {
                    // `vmov dN, rLo, rHi` OR `vmov rLo, rHi, dN`
                    if (ops[0].StartsWith('d'))
                    {
                        var lo = ReadReg(ops[1]);
                        var hi = ReadReg(ops[2]);
                        _regs[ops[0]] = CombineDoublePair(lo, hi);
                    }
                    else if (ops[2].StartsWith('d'))
                    {
                        var d = ReadReg(ops[2]);
                        if (d is FloatExpr fe && fe.Kind == ValueKind.R8)
                        {
                            var bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(fe.Value));
                            _regs[ops[0]] = new ConstExpr(unchecked((int)(uint)bits), ValueKind.I4);
                            _regs[ops[1]] = new ConstExpr(unchecked((int)(uint)(bits >> 32)), ValueKind.I4);
                        }
                        else
                        {
                            _regs[ops[0]] = new DoubleToHalfExpr(d, false);
                            _regs[ops[1]] = new DoubleToHalfExpr(d, true);
                        }
                    }
                    break;
                }
                case "add" when ops.Length is 3 or 4:
                {
                    if (ops.Length == 3 && ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adj)) { _spDelta -= adj; break; }
                    if (ops.Length == 3 && ops[1] == "pc")
                    {
                        var off = ReadOperand(ins, ops[2], false) is ConstExpr c ? c.Value : 0;
                        var targetVa = unchecked((uint)((long)PcVal(ins.Address) + off));
                        if (_v16InitFlags.Contains(targetVa)) _regs[ops[0]] = new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{targetVa:X}");
                        else if (_v16Usages.TryGetValue(targetVa, out var u16)) _regs[ops[0]] = UsageValue(u16);
                        else if (_sym.TryGetUsage(targetVa, out var u)) _regs[ops[0]] = UsageValue(u);
                        else _regs[ops[0]] = new ConstExpr(targetVa, ValueKind.I4);
                        break;
                    }
                    if (ops.Length == 3 && ops[1] == "sp" && TryParseImm(ops[2], out var spOff))
                    {
                        var spSlot = new StackAddrPlaceholder(spOff - _spDelta);
                        _regs[ops[0]] = spSlot;
                        if (ops[0] == "fp") _fpSlotKey = spSlot.Key;
                        break;
                    }
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    if (l is ConstExpr lc && r is ConstExpr rcAdd)
                    {
                        var sum = unchecked(lc.Value + rcAdd.Value);
                        _regs[ops[0]] = new ConstExpr(sum, ValueKind.I4);
                        if (setsFlags)
                        {
                            var carry = ((ulong)(uint)lc.Value + (ulong)(uint)rcAdd.Value) >> 32;
                            _carryExpr = new ConstExpr((long)carry, ValueKind.I4);
                            _carryIsBorrow = false;
                        }
                    }
                    else if (l is StackAddrPlaceholder lsp && r is ConstExpr rcSp)
                    {
                        _regs[ops[0]] = new StackAddrPlaceholder(lsp.Key + rcSp.Value);
                    }
                    else if (r is ConstExpr rc && _mem.ResolveFieldAddress(l, rc.Value) is { } fa)
                    {
                        _regs[ops[0]] = fa;
                    }
                    else
                    {
                        var addRes = new BinaryExpr(CilOpCodes.Add, l, r, ValueKind.I4);
                        if (setsFlags)
                        {
                            var sumLoc = NewLocal(_f.UInt32);
                            Expr.EmitAs(ctx, l, _f.UInt32);
                            Expr.EmitAs(ctx, r, _f.UInt32);
                            ctx.IL.Add(CilOpCodes.Add);
                            ctx.IL.Add(CilOpCodes.Stloc, sumLoc);
                            var sumE = new LocalExpr(sumLoc);
                            _regs[ops[0]] = sumE;
                            _carryExpr = new CompareExpr(Condition.LtUn, sumE, l);
                            _carryIsBorrow = false;
                        }
                        else
                        {
                            _regs[ops[0]] = addRes;
                        }
                    }
                    break;
                }
                case "adc" when ops.Length is 3 or 4:
                {
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    var sum = (l is ConstExpr lc && r is ConstExpr rc)
                        ? new ConstExpr(unchecked(lc.Value + rc.Value), ValueKind.I4)
                        : (Expr)new BinaryExpr(CilOpCodes.Add, l, r, ValueKind.I4);
                    if (_carryExpr is not null && !_carryIsBorrow)
                        _regs[ops[0]] = _carryExpr is ConstExpr { Value: 0 } ? sum : new BinaryExpr(CilOpCodes.Add, sum, _carryExpr, ValueKind.I4);
                    else
                        _regs[ops[0]] = sum;
                    break;
                }
                case "sub" or "rsb" when ops.Length is 3 or 4:
                {
                    var isRsb = baseMnem == "rsb";
                    if (!isRsb && ops.Length == 3 && ops[0] == "sp" && ops[1] == "sp" && TryParseImm(ops[2], out var adj)) { _spDelta += adj; break; }
                    if (!isRsb && ops.Length == 3 && ops[0] == "sp" && ReadOperand(ins, ops[1], false) is StackAddrPlaceholder sp && TryParseImm(ops[2], out var spAdj))
                    {
                        _spDelta = -(sp.Key - spAdj);
                        break;
                    }
                    var rawL = ReadOperand(ins, ops[1], false);
                    var rawR = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    var sl = isRsb ? rawR : rawL;
                    var sr = isRsb ? rawL : rawR;
                    if (setsFlags || flagSettingMnemonic == "rsbs")
                    {
                        // subs/rsbs flags are a full compare of the subtraction operands.
                        _flagKind = Arm32FlagKind.Compare;
                        _flagL = sl;
                        _flagR = sr;
                    }
                    if (sl is ConstExpr slc && sr is ConstExpr src)
                    {
                        _regs[ops[0]] = new ConstExpr(unchecked(slc.Value - src.Value), ValueKind.I4);
                        if (setsFlags)
                        {
                            _carryExpr = new ConstExpr((uint)slc.Value < (uint)src.Value ? 1L : 0L, ValueKind.I4);
                            _carryIsBorrow = true;
                        }
                    }
                    else if (sl is StackAddrPlaceholder ssp && sr is ConstExpr sRc)
                    {
                        _regs[ops[0]] = new StackAddrPlaceholder(ssp.Key - sRc.Value);
                    }
                    else
                    {
                        if (setsFlags)
                        {
                            var diffLoc = NewLocal(_f.UInt32);
                            Expr.EmitAs(ctx, sl, _f.UInt32);
                            Expr.EmitAs(ctx, sr, _f.UInt32);
                            ctx.IL.Add(CilOpCodes.Sub);
                            ctx.IL.Add(CilOpCodes.Stloc, diffLoc);
                            _regs[ops[0]] = new LocalExpr(diffLoc);
                            _carryExpr = new CompareExpr(Condition.LtUn, sl, sr);
                            _carryIsBorrow = true;
                        }
                        else
                        {
                            _regs[ops[0]] = new BinaryExpr(CilOpCodes.Sub, sl, sr, ValueKind.I4);
                        }
                    }
                    break;
                }
                case "sbc" when ops.Length is 3 or 4:
                {
                    var l = ReadOperand(ins, ops[1], false);
                    var r = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    var diff = new BinaryExpr(CilOpCodes.Sub, l, r, ValueKind.I4);
                    if (_carryExpr is not null && _carryIsBorrow)
                        _regs[ops[0]] = _carryExpr is ConstExpr { Value: 0 } ? diff : new BinaryExpr(CilOpCodes.Sub, diff, _carryExpr, ValueKind.I4);
                    else
                        _regs[ops[0]] = diff;
                    break;
                }
                case "sxtb" or "uxtb" or "sxth" or "uxth" when ops.Length >= 2:
                {
                    var src = ReadOperand(ins, ops[1], false);
                    if (baseMnem == "uxtb" && src is BinaryExpr { Op.Code: CilCode.And, Right: ConstExpr { Value: 1 } })
                        _regs[ops[0]] = src;
                    else
                    {
                        var targetSig = baseMnem switch
                        {
                            "sxtb" => _f.SByte,
                            "uxtb" => _f.Byte,
                            "sxth" => _f.Int16,
                            _ => _f.UInt16,
                        };
                        _regs[ops[0]] = new ConvExpr(src, targetSig);
                    }
                    break;
                }
                case "sxtab" or "uxtab" or "sxtah" or "uxtah" when ops.Length >= 3:
                {
                    var baseVal = ReadOperand(ins, ops[1], false);
                    var src = ReadOperand(ins, ops[2], false);
                    var targetSig = baseMnem is "sxtab" ? _f.SByte : baseMnem is "uxtab" ? _f.Byte : baseMnem is "sxtah" ? _f.Int16 : _f.UInt16;
                    _regs[ops[0]] = new BinaryExpr(CilOpCodes.Add, baseVal, new ConvExpr(src, targetSig), ValueKind.I4);
                    break;
                }
                case "bfc" when ops.Length == 3 && TryParseImm(ops[1], out var lsb) && TryParseImm(ops[2], out var width):
                {
                    var cur = ReadReg(ops[0]);
                    var mask = width >= 32 ? 0xFFFFFFFFu : (((1u << (int)width) - 1u) << (int)lsb);
                    var keep = unchecked((int)~mask);
                    _regs[ops[0]] = cur is ConstExpr cc
                        ? new ConstExpr(unchecked(cc.Value & keep), ValueKind.I4)
                        : new BinaryExpr(CilOpCodes.And, cur, new ConstExpr(keep, ValueKind.I4), ValueKind.I4);
                    break;
                }
                case "bfi" when ops.Length == 4 && TryParseImm(ops[2], out var bfiLsb) && TryParseImm(ops[3], out var bfiW):
                {
                    var dst = ReadReg(ops[0]);
                    var src = ReadReg(ops[1]);
                    var mask = bfiW >= 32 ? 0xFFFFFFFFu : (((1u << (int)bfiW) - 1u) << (int)bfiLsb);
                    var unmasked = bfiW >= 32 ? 0xFFFFFFFFu : ((1u << (int)bfiW) - 1u);
                    var cleared = new BinaryExpr(CilOpCodes.And, dst, new ConstExpr(unchecked((int)~mask), ValueKind.I4), ValueKind.I4);
                    var part = new BinaryExpr(CilOpCodes.And, src, new ConstExpr(unchecked((int)unmasked), ValueKind.I4), ValueKind.I4);
                    var shifted = bfiLsb == 0 ? (Expr)part : new BinaryExpr(CilOpCodes.Shl, part, new ConstExpr((int)bfiLsb, ValueKind.I4), ValueKind.I4);
                    _regs[ops[0]] = new BinaryExpr(CilOpCodes.Or, cleared, shifted, ValueKind.I4);
                    break;
                }
                case "ubfx" or "sbfx" when ops.Length == 4 && TryParseImm(ops[2], out var fxLsb) && TryParseImm(ops[3], out var fxW):
                {
                    var src = ReadReg(ops[1]);
                    if (baseMnem == "ubfx")
                    {
                        var shifted = fxLsb == 0 ? src : new BinaryExpr(CilOpCodes.Shr_Un, src, new ConstExpr((int)fxLsb, ValueKind.I4), ValueKind.I4);
                        var mask = fxW >= 32 ? 0xFFFFFFFFu : ((1u << (int)fxW) - 1u);
                        _regs[ops[0]] = fxW >= 32 ? shifted : new BinaryExpr(CilOpCodes.And, shifted, new ConstExpr(unchecked((int)mask), ValueKind.I4), ValueKind.I4);
                    }
                    else
                    {
                        var lsh = Math.Max(0, 32 - (int)fxLsb - (int)fxW);
                        var rsh = Math.Max(0, 32 - (int)fxW);
                        var s1 = lsh == 0 ? src : new BinaryExpr(CilOpCodes.Shl, src, new ConstExpr(lsh, ValueKind.I4), ValueKind.I4);
                        _regs[ops[0]] = rsh == 0 ? s1 : new BinaryExpr(CilOpCodes.Shr, s1, new ConstExpr(rsh, ValueKind.I4), ValueKind.I4);
                    }
                    break;
                }
                case "mul" or "and" or "orr" or "eor" or "bic" or "lsl" or "lsr" or "asr" or "sdiv" or "udiv" when ops.Length is 3 or 4:
                {
                    var al = ReadOperand(ins, ops[1], false);
                    var ar = ops.Length == 4 ? ReadShiftedOperand(ins, ops, 2) : ReadOperand(ins, ops[2], false);
                    if (baseMnem == "and" && ar is ConstExpr { Value: 1 } && (al is MarkerExpr { Marker: MarkerKind.InitFlag } || al.Type?.FullName == "System.Boolean"))
                    {
                        _regs[ops[0]] = al;
                        break;
                    }
                    if (baseMnem == "bic")
                    {
                        var inv = ar is ConstExpr ac ? (Expr)new ConstExpr(unchecked((int)~(uint)ac.Value), ValueKind.I4) : new UnaryExpr(CilOpCodes.Not, ar);
                        _regs[ops[0]] = (al is ConstExpr lc && inv is ConstExpr ic)
                            ? new ConstExpr(lc.Value & ic.Value, ValueKind.I4)
                            : new BinaryExpr(CilOpCodes.And, al, inv, ValueKind.I4);
                        break;
                    }
                    if (al is ConstExpr c1 && ar is ConstExpr c2 && baseMnem is "and" or "orr" or "eor" or "lsl" or "lsr" or "asr" or "mul")
                    {
                        var folded = baseMnem switch
                        {
                            "mul" => unchecked(c1.Value * c2.Value),
                            "and" => c1.Value & c2.Value,
                            "orr" => c1.Value | c2.Value,
                            "eor" => c1.Value ^ c2.Value,
                            "lsl" => unchecked((int)((uint)c1.Value << (int)(c2.Value & 31))),
                            "lsr" => unchecked((int)((uint)c1.Value >> (int)(c2.Value & 31))),
                            _ => c1.Value >> (int)(c2.Value & 31),
                        };
                        _regs[ops[0]] = new ConstExpr(folded, ValueKind.I4);
                        break;
                    }
                    var cil = baseMnem switch
                    {
                        "mul" => CilOpCodes.Mul, "and" => CilOpCodes.And, "orr" => CilOpCodes.Or, "eor" => CilOpCodes.Xor,
                        "lsl" => CilOpCodes.Shl, "asr" => CilOpCodes.Shr, "sdiv" => CilOpCodes.Div, "udiv" => CilOpCodes.Div_Un, _ => CilOpCodes.Shr_Un,
                    };
                    _regs[ops[0]] = new BinaryExpr(cil, al, ar, ValueKind.I4);
                    break;
                }
                case "mla" or "mls" when ops.Length == 4:
                {
                    var rn = ReadOperand(ins, ops[1], false);
                    var rm = ReadOperand(ins, ops[2], false);
                    var ra = ReadOperand(ins, ops[3], false);
                    var prod = new BinaryExpr(CilOpCodes.Mul, rn, rm, ValueKind.I4);
                    _regs[ops[0]] = baseMnem == "mla"
                        ? new BinaryExpr(CilOpCodes.Add, prod, ra, ValueKind.I4)
                        : new BinaryExpr(CilOpCodes.Sub, ra, prod, ValueKind.I4);
                    break;
                }
                case "umull" or "smull" when ops.Length == 4:
                {
                    var isSigned = baseMnem == "smull";
                    var rn = ReadOperand(ins, ops[2], false);
                    var rm = ReadOperand(ins, ops[3], false);
                    var mulLoc = NewLocal(isSigned ? _f.Int64 : _f.UInt64);
                    Expr.EmitAs(ctx, rn, isSigned ? _f.Int64 : _f.UInt32);
                    if (!isSigned) ctx.IL.Add(CilOpCodes.Conv_U8);
                    Expr.EmitAs(ctx, rm, isSigned ? _f.Int64 : _f.UInt32);
                    if (!isSigned) ctx.IL.Add(CilOpCodes.Conv_U8);
                    ctx.IL.Add(CilOpCodes.Mul);
                    ctx.IL.Add(CilOpCodes.Stloc, mulLoc);
                    var prodExpr = new LocalExpr(mulLoc);
                    _regs[ops[0]] = new Half64Expr(prodExpr, false);
                    _regs[ops[1]] = new Half64Expr(prodExpr, true);
                    break;
                }
                case "vadd.f32" or "vsub.f32" or "vmul.f32" or "vdiv.f32" or "vadd.f64" or "vsub.f64" or "vmul.f64" or "vdiv.f64" when ops.Length == 3:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var cil = baseMnem[..4] switch
                    {
                        "vadd" => CilOpCodes.Add, "vsub" => CilOpCodes.Sub, "vmul" => CilOpCodes.Mul, _ => CilOpCodes.Div,
                    };
                    _regs[ops[0]] = new BinaryExpr(cil, ReadOperand(ins, ops[1], true, isD), ReadOperand(ins, ops[2], true, isD), isD ? ValueKind.R8 : ValueKind.R4);
                    break;
                }
                case "vnmul.f32" or "vnmul.f64" when ops.Length == 3:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var prod = new BinaryExpr(CilOpCodes.Mul, ReadOperand(ins, ops[1], true, isD), ReadOperand(ins, ops[2], true, isD), isD ? ValueKind.R8 : ValueKind.R4);
                    _regs[ops[0]] = new UnaryExpr(CilOpCodes.Neg, prod);
                    break;
                }
                case "vneg.f32" or "vneg.f64" when ops.Length == 2:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var v = ReadOperand(ins, ops[1], true, isD);
                    _regs[ops[0]] = v is FloatExpr fe ? new FloatExpr(-fe.Value, !isD) : new UnaryExpr(CilOpCodes.Neg, v);
                    break;
                }
                case "vabs.f32" or "vabs.f64" or "vsqrt.f32" or "vsqrt.f64" when ops.Length == 2:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var isAbs = baseMnem.StartsWith("vabs", StringComparison.Ordinal);
                    var arg = ReadOperand(ins, ops[1], true, isD);
                    var sysMath = new TypeReference(_f.CorLibScope, "System", "Math");
                    var ft = isD ? _f.Double : _f.Single;
                    var mathParamType = isD || !isAbs ? _f.Double : _f.Single;
                    var mr = new MemberReference(sysMath, isAbs ? "Abs" : "Sqrt", MethodSignature.CreateStatic(mathParamType, [mathParamType]));
                    var loc = NewLocal(ft);
                    Expr.EmitAs(ctx, arg, mathParamType);
                    ctx.IL.Add(CilOpCodes.Call, mr);
                    if (!isD && !isAbs) ctx.IL.Add(CilOpCodes.Conv_R4);
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                    _regs[ops[0]] = new LocalExpr(loc);
                    break;
                }
                case "vmla.f32" or "vmls.f32" or "vnmla.f32" or "vnmls.f32" or "vmla.f64" or "vmls.f64" or "vnmla.f64" or "vnmls.f64" when ops.Length == 3:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var vk = isD ? ValueKind.R8 : ValueKind.R4;
                    var d = ReadOperand(ins, ops[0], true, isD);
                    var n = ReadOperand(ins, ops[1], true, isD);
                    var m2 = ReadOperand(ins, ops[2], true, isD);
                    var prod = new BinaryExpr(CilOpCodes.Mul, n, m2, vk);
                    _regs[ops[0]] = baseMnem[..^4] switch
                    {
                        "vmla" => new BinaryExpr(CilOpCodes.Add, d, prod, vk),
                        "vmls" => new BinaryExpr(CilOpCodes.Sub, d, prod, vk),
                        "vnmls" => new BinaryExpr(CilOpCodes.Sub, prod, d, vk),
                        _ => new UnaryExpr(CilOpCodes.Neg, new BinaryExpr(CilOpCodes.Add, d, prod, vk)),
                    };
                    break;
                }
                case "vcvt.f32.s32" or "vcvt.f32.u32" or "vcvt.s32.f32" or "vcvt.u32.f32"
                    or "vcvt.f64.s32" or "vcvt.f64.u32" or "vcvt.s32.f64" or "vcvt.u32.f64"
                    or "vcvt.f64.f32" or "vcvt.f32.f64" or "vcvtr.s32.f32" or "vcvtr.s32.f64" when ops.Length == 2:
                {
                    var srcPreferFloat = !baseMnem.EndsWith(".s32", StringComparison.Ordinal) && !baseMnem.EndsWith(".u32", StringComparison.Ordinal);
                    var srcIsDouble = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    var src = ReadOperand(ins, ops[1], srcPreferFloat, srcIsDouble);
                    // Undo softfp bitcast if src was moved from an integer register cleanly
                    if (!srcPreferFloat && src is FloatExpr feBits && feBits.Kind == ValueKind.R4)
                        src = new ConstExpr(BitConverter.SingleToInt32Bits((float)feBits.Value), ValueKind.I4);
                    var targetSig = baseMnem switch
                    {
                        "vcvt.f32.s32" or "vcvt.f32.u32" or "vcvt.f32.f64" => _f.Single,
                        "vcvt.f64.s32" or "vcvt.f64.u32" or "vcvt.f64.f32" => _f.Double,
                        "vcvt.u32.f32" or "vcvt.u32.f64" => _f.UInt32,
                        _ => _f.Int32,
                    };
                    _regs[ops[0]] = new ConvExpr(src, targetSig);
                    break;
                }
                case "cmp" when ops.Length is 2 or 3:
                    _flagKind = Arm32FlagKind.Compare;
                    _flagL = ReadOperand(ins, ops[0], false);
                    _flagR = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], false);
                    break;
                case "cmn" when ops.Length is 2 or 3:
                {
                    // Flags come from the sum; only its sign/zero are modeled exactly.
                    var cmnL = ReadOperand(ins, ops[0], false);
                    var cmnR = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], false);
                    _flagKind = Arm32FlagKind.ResultSignZero;
                    _flagL = new BinaryExpr(CilOpCodes.Add, cmnL, cmnR, ValueKind.I4);
                    _flagR = new ConstExpr(0, ValueKind.I4);
                    break;
                }
                case "tst" or "teq" when ops.Length is 2 or 3:
                {
                    var tl = ReadOperand(ins, ops[0], false);
                    var tr = ops.Length == 3 ? ReadShiftedOperand(ins, ops, 1) : ReadOperand(ins, ops[1], false);
                    _flagKind = Arm32FlagKind.ResultSignZero;
                    if (baseMnem == "tst" && tr is ConstExpr { Value: 1 } && (tl is MarkerExpr { Marker: MarkerKind.InitFlag } || tl.Type?.FullName == "System.Boolean"
                        || tl is BinaryExpr { Op.Code: CilCode.And, Right: ConstExpr { Value: 1 } }))
                    {
                        _flagL = tl;
                    }
                    else
                    {
                        _flagL = new BinaryExpr(baseMnem == "tst" ? CilOpCodes.And : CilOpCodes.Xor, tl, tr, ValueKind.I4);
                    }
                    _flagR = new ConstExpr(0, ValueKind.I4);
                    break;
                }
                case "vcmp.f32" or "vcmpe.f32" or "vcmp.f64" or "vcmpe.f64" when ops.Length == 2:
                {
                    var isD = baseMnem.EndsWith(".f64", StringComparison.Ordinal);
                    _flagKind = Arm32FlagKind.FloatCompare;
                    _flagL = ReadOperand(ins, ops[0], true, isD);
                    _flagR = ReadOperand(ins, ops[1], true, isD);
                    break;
                }
                case "vld1.32" or "vld1.64" or "vld1.8" when ops.Length >= 2:
                {
                    var firstD = ops[0].Trim('{', '}', ' ').Split(',')[0].Trim();
                    ParseMem(string.Join(", ", ops[1..]), out var bReg, out _, out var disp);
                    var bExpr = ReadReg(bReg);
                    if (bExpr is AddressExpr ae && disp == 0)
                        _regs[firstD] = ae.Target;
                    else if (bExpr is StackAddrPlaceholder sp && _slots.TryGetValue(sp.Key + disp, out var sv))
                        _regs[firstD] = sv;
                    break;
                }
                case "vst1.32" or "vst1.64" or "vst1.8" when ops.Length >= 2:
                {
                    var regsIn = ops[0].Trim('{', '}', ' ').Split(',');
                    var srcVal = ReadReg(regsIn[0].Trim());
                    ParseMem(string.Join(", ", ops[1..]), out var bReg, out _, out var disp);
                    var bExpr = ReadReg(bReg);
                    if (bExpr is StackAddrPlaceholder sp)
                    {
                        var totalWords = regsIn.Length * 2;
                        for (var wi = 0; wi < totalWords; wi++)
                            _slots[sp.Key + disp + wi * 4L] = srcVal;
                    }
                    else if (bExpr.Kind == ValueKind.Ref && _mem.TypeDefOf(bExpr.Type) is >= 0)
                    {
                        _mem.Store(ctx, bExpr, null, 1, disp, regsIn.Length * 8, srcVal);
                    }
                    break;
                }
                case "vldmia" or "vldm" or "vstmia" or "vstm" when ops.Length >= 2:
                {
                    var baseToken = ops[0].TrimEnd('!');
                    var baseExpr = ReadReg(baseToken);
                    var regList = ExpandVfpRegList(string.Join(", ", ops[1..]));
                    var isLoad = baseMnem.StartsWith("vld", StringComparison.Ordinal);
                    var off = 0L;
                    for (var ri = 0; ri < regList.Count; ri++)
                    {
                        var isF = regList[ri].StartsWith('s');
                        var sz = isF ? 4 : 8;
                        if (isLoad)
                        {
                            _regs[regList[ri]] = baseExpr is StackAddrPlaceholder sp
                                ? ReadFrameOrSlot(sp.Key + off, isF ? ValueKind.R4 : ValueKind.R8)
                                : (_mem.Load(baseExpr, null, 1, off, sz) ?? new NativeExpr($"*({baseExpr.Describe()}+0x{off:X})", isF ? ValueKind.R4 : ValueKind.R8));
                        }
                        else
                        {
                            var val = ReadReg(regList[ri]);
                            if (baseExpr is StackAddrPlaceholder sp) _slots[sp.Key + off] = val;
                            else _mem.Store(ctx, baseExpr, null, 1, off, sz, val);
                        }
                        off += sz;
                    }
                    break;
                }
                case "ldr" or "ldrb" or "ldrh" or "ldrsh" or "ldrsb" or "vldr" when ops.Length >= 2:
                {
                    var dst = ops[0];
                    var isD = baseMnem == "vldr" && dst.StartsWith('d');
                    var size = baseMnem is "ldrb" or "ldrsb" ? 1 : baseMnem is "ldrh" or "ldrsh" ? 2 : isD ? 8 : 4;
                    var isF = baseMnem == "vldr" || dst.StartsWith('s') || dst.StartsWith('d');
                    var memStr = string.Join(", ", ops[1..]);
                    _regs[dst] = LoadMemory(ins.Address, memStr, size, isF, isD);
                    break;
                }
                case "str" or "strb" or "strh" or "vstr" when ops.Length >= 2:
                {
                    var isD = baseMnem == "vstr" && ops[0].StartsWith('d');
                    var isF = baseMnem == "vstr" || ops[0].StartsWith('s') || ops[0].StartsWith('d');
                    var size = baseMnem == "strb" ? 1 : baseMnem == "strh" ? 2 : isD ? 8 : 4;
                    var memStr = string.Join(", ", ops[1..]);
                    StoreMemory(ctx, ins, memStr, size, ReadOperand(ins, ops[0], isF, isD));
                    break;
                }
                default:
                {
                    // Unsupported instruction: its destination must not keep the stale previous
                    // value, and any memory/ordering effect stays visible residue.
                    Unsupported++;
                    _notes.Add($"unsupported instruction at 0x{ins.Address - _sym.Registration.Reader.ImageBase:X}: {m} {ins.Operands}");
                    ctx.IL.Add(CilOpCodes.Ldstr, $"{m} {ins.Operands}".Trim());
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                    if (ops.Length >= 1 && IsRegisterName(ops[0]))
                        _regs[ops[0]] = new NativeExpr($"unhandled:{baseMnem}",
                            ops[0].StartsWith('d') ? ValueKind.R8 : ops[0].StartsWith('s') ? ValueKind.R4 : ValueKind.I4);
                    _flagKind = Arm32FlagKind.Unknown;
                    _flagL = _flagR = null;
                    break;
                }
            }

            // Flag-setting data-processing instructions update NZCV from their result (subs is a
            // full compare of its operands). A conditionally executed flag update is not modeled:
            // the flags afterwards are unknown rather than the unconditional result.
            if (flagSettingMnemonic is not null || baseMnem is "cmp" or "cmn" or "tst" or "teq"
                || baseMnem.StartsWith("vcmp", StringComparison.Ordinal))
            {
                if (condSuffix is not null)
                {
                    _flagKind = Arm32FlagKind.Unknown;
                    _flagL = _flagR = null;
                }
                else if (flagSettingMnemonic is not null and not ("subs" or "rsbs") && ops.Length >= 1
                         && ops[0] is not ("sp" or "pc")
                         && _regs.TryGetValue(ops[0], out var flagResult))
                {
                    _flagKind = Arm32FlagKind.ResultSignZero;
                    _flagL = flagResult;
                    _flagR = new ConstExpr(0, ValueKind.I4);
                }
            }

            if (skipCond is not null) skipCond.Instruction = ctx.IL.Add(CilOpCodes.Nop);
        }

        private Expr ReadShiftedOperand(in Arm32Insn ins, string[] ops, int startIdx)
        {
            var rm = ReadOperand(ins, ops[startIdx], false);
            if (startIdx + 1 >= ops.Length) return rm;
            var shiftSpec = ops[startIdx + 1].Trim();
            if (shiftSpec.Equals("rrx", StringComparison.OrdinalIgnoreCase))
                return new BinaryExpr(CilOpCodes.Shr_Un, rm, new ConstExpr(1, ValueKind.I4), ValueKind.I4);
            var spIdx = shiftSpec.IndexOf(' ');
            if (spIdx <= 0) return rm;
            var shiftOp = shiftSpec[..spIdx].Trim().ToLowerInvariant();
            var amountExpr = ReadOperand(ins, shiftSpec[(spIdx + 1)..].Trim(), false);
            if (amountExpr is ConstExpr { Value: 0 }) return rm;

            if (rm is ConstExpr rc && amountExpr is ConstExpr ac)
            {
                var sh = (int)(ac.Value & 31);
                var v = shiftOp switch
                {
                    "lsl" => unchecked((int)((uint)rc.Value << sh)),
                    "lsr" => unchecked((int)((uint)rc.Value >> sh)),
                    "asr" => rc.Value >> sh,
                    "ror" => unchecked((int)(((uint)rc.Value >> sh) | ((uint)rc.Value << (32 - sh)))),
                    _ => rc.Value,
                };
                return new ConstExpr(v, ValueKind.I4);
            }
            if (shiftOp == "ror" && amountExpr is ConstExpr rac)
            {
                var sh = (int)(rac.Value & 31);
                var hiPart = new BinaryExpr(CilOpCodes.Shr_Un, rm, new ConstExpr(sh, ValueKind.I4), ValueKind.I4);
                var loPart = new BinaryExpr(CilOpCodes.Shl, rm, new ConstExpr(32 - sh, ValueKind.I4), ValueKind.I4);
                return new BinaryExpr(CilOpCodes.Or, hiPart, loPart, ValueKind.I4);
            }
            var cil = shiftOp switch
            {
                "lsl" => CilOpCodes.Shl,
                "asr" => CilOpCodes.Shr,
                _ => CilOpCodes.Shr_Un,
            };
            return new BinaryExpr(cil, rm, amountExpr, ValueKind.I4);
        }

        private Expr ReadFrameOrSlot(long key, ValueKind fallbackKind)
        {
            if (_pendingNewObjAtSlot.TryGetValue(key, out var pending))
                return pending;
            if (_constSlotValues.TryGetValue(key, out var constVal))
                return constVal;
            if (_blockLocalSlotValues.TryGetValue(key, out var localVal))
                return localVal;
            if (_frameAnalyzer.PromotedKeys.Contains(key))
                return new LocalExpr(GetOrCreatePromotedLocal(key, null, fallbackKind));
            if (_promotedLocals.TryGetValue(key, out var existingLoc))
                return new LocalExpr(existingLoc);
            return _slots.GetValueOrDefault(key) ?? new NativeExpr($"stack[0x{key:X}]", fallbackKind);
        }

    }
}
