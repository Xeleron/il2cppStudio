using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using E = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting.AsmJs;

public sealed partial class AsmJsLifter
{
    private sealed partial class MethodEmitter
    {
        // ------------------------------------------------------------------ expressions

        private JsVal? EmitExpr(AsmJsExpr expr, bool discard)
        {
            switch (expr)
            {
                case IntLitExpr il:
                    return discard ? null : new JsVal(new ConstExpr(il.Value, ValueKind.I4), ValueKind.I4);

                case FloatLitExpr fl:
                    return discard ? null : new JsVal(new FloatExpr(fl.Value, single: false), ValueKind.R8);

                case VarExpr v:
                    if (v.Name == _asmJs.StackTopVar)
                        return new JsVal(new FrameAddrExpr(_frameOffset), ValueKind.I4);
                    if (_asmJs.FloatZeroVars.Contains(v.Name))
                        return discard ? null : new JsVal(new FloatExpr(0f, single: true), ValueKind.R4);
                    if (_vars.TryGetValue(v.Name, out var found))
                        return found;
                    return discard ? null : new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);

                case AssignExpr a:
                    return EmitAssign(a, discard);

                case IndexExpr ix:
                    return EmitHeapLoad(ix);

                case CallExpr call:
                    return EmitCall(call, discard);

                case UnaryExpr u:
                    return EmitUnary(u, discard);

                case BinaryExpr b:
                    return EmitBinary(b, discard);

                case CondExpr c:
                    return EmitCondExpr(c, discard);

                default:
                    Fallbacks++;
                    return new JsVal(new NativeExpr(expr.ToString() ?? "asmjs"), ValueKind.I4);
            }
        }

        private JsVal? EmitAssign(AssignExpr assign, bool discard)
        {
            if (assign.Target is VarExpr v)
            {
                // Skip parameter type coercion boilerplate like `a = a | 0;`
                if (IsSameVarCoercion(v.Name, assign.Value) && _vars.ContainsKey(v.Name))
                    return discard ? null : _vars[v.Name];

                var rhs = EmitExpr(assign.Value, discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
                if (v.Name == _asmJs.StackTopVar)
                {
                    if (rhs.Expr is FrameAddrExpr fa)
                        _frameOffset = fa.Offset;
                    return discard ? null : rhs;
                }

                // Store symbolically if constant/marker/frame/address OR pure parameter expression unchanged;
                // only store into CLR local when runtime expression has side effects or non-trivial computation (except pure FieldExpr/Const/Marker).
                if (rhs.Disp != 0 || rhs.Expr is FrameAddrExpr or AddressExpr or MarkerExpr or StringExpr or ConstExpr or FloatExpr or ArgExpr or IndirectStructExpr or ThisStructExpr)
                {
                    _vars[v.Name] = rhs;
                    return discard ? null : rhs;
                }

                // Runtime expression (call result, arithmetic, loaded field): store in typed CLR local so it isn't re-evaluated twice!
                if (rhs.Expr is LocalExpr existingLoc)
                {
                    _vars[v.Name] = rhs;
                    return discard ? null : rhs;
                }

                var targetType = PickStorageType(rhs, _vars.GetValueOrDefault(v.Name));
                var loc = _boundLocals.TryGetValue(v.Name, out var curLoc) && SignatureComparer.Default.Equals(curLoc.VariableType, targetType)
                    ? curLoc : NewLocal(targetType);
                _boundLocals[v.Name] = loc;
                Expr.EmitAs(_ctx, rhs.Expr, loc.VariableType);
                _ctx.IL.Add(CilOpCodes.Stloc, loc);
                var stored = new JsVal(new LocalExpr(loc), Expr.KindOf(loc.VariableType), rhs.Pointee, rhs.Disp);
                _vars[v.Name] = stored;
                return discard ? null : stored;
            }

            if (assign.Target is IndexExpr ix)
            {
                var rhs = EmitExpr(assign.Value, discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
                EmitHeapStore(ix, rhs);
                return discard ? null : rhs;
            }

            Fallbacks++;
            return null;
        }

        private bool IsSameVarCoercion(string name, AsmJsExpr rhs) => rhs switch
        {
            BinaryExpr { Op: "|", Left: VarExpr lv, Right: IntLitExpr { Value: 0 } } => lv.Name == name,
            UnaryExpr { Op: "+", Operand: VarExpr lv } => lv.Name == name,
            CallExpr { Callee: VarExpr fv, Args: [VarExpr av] } when fv.Name == _asmJs.FroundVar => av.Name == name,
            _ => false,
        };

        private JsVal? EmitUnary(UnaryExpr u, bool discard)
        {
            var inner = EmitExpr(u.Operand, discard: false);
            if (inner is null) return null;
            if (discard) return null;

            switch (u.Op)
            {
                case "+":
                    if (inner.Expr is FloatExpr f) return new JsVal(new FloatExpr(f.Value, single: false), ValueKind.R8);
                    if (inner.Expr is ConstExpr c) return new JsVal(new FloatExpr(c.Value, single: false), ValueKind.R8);
                    if (inner.Expr.Kind == ValueKind.R8) return inner;
                    return new JsVal(new ConvExpr(inner.Expr, _f.Double), ValueKind.R8);

                case "-":
                    if (inner.Expr is ConstExpr ci) return new JsVal(new ConstExpr(-ci.Value, ValueKind.I4), ValueKind.I4);
                    if (inner.Expr is FloatExpr fi) return new JsVal(new FloatExpr(-fi.Value, fi.Kind == ValueKind.R4), fi.Kind);
                    return new JsVal(new Lifting.UnaryExpr(CilOpCodes.Neg, inner.Expr), inner.Kind);

                case "~":
                    if (inner.Expr is ConstExpr ct) return new JsVal(new ConstExpr(~ct.Value, ValueKind.I4), ValueKind.I4);
                    return new JsVal(new Lifting.UnaryExpr(CilOpCodes.Not, inner.Expr), ValueKind.I4);

                case "!":
                    if (inner.Expr is CompareExpr ce)
                        return new JsVal(new CompareExpr(NegateCondition(ce), ce.Left, ce.Right), ValueKind.I4);
                    return new JsVal(new CompareExpr(Condition.Eq, inner.Expr, new ConstExpr(0, ValueKind.I4)), ValueKind.I4);
            }
            return inner;
        }

        private JsVal? EmitBinary(BinaryExpr b, bool discard)
        {
            if (b.Op == ",")
            {
                EmitExpr(b.Left, discard: true);
                return EmitExpr(b.Right, discard);
            }

            var left = EmitExpr(b.Left, discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
            var right = EmitExpr(b.Right, discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
            if (discard) return null;

            // `expr | 0` in asm.js is an i32 type tag — preserve FrameAddr / Address / Marker / Ref / Bool / Float!
            if (b.Op == "|" && right.Expr is ConstExpr { Value: 0 })
                return left;
            if (b.Op == ">>>" && right.Expr is ConstExpr { Value: 0 })
                return left;

            // Pointer / FrameAddr + constant displacement
            if (b.Op == "+")
            {
                if (left.Expr is FrameAddrExpr fa && right.Expr is ConstExpr rc)
                    return new JsVal(new FrameAddrExpr(fa.Offset + unchecked((int)rc.Value)), ValueKind.I4);
                if (right.Expr is FrameAddrExpr fb && left.Expr is ConstExpr lc)
                    return new JsVal(new FrameAddrExpr(fb.Offset + unchecked((int)lc.Value)), ValueKind.I4);

                if (right.Expr is ConstExpr rcPtr && (left.Expr.Kind is ValueKind.Ref or ValueKind.Struct || left.Expr is AddressExpr or IndirectStructExpr or ThisStructExpr or NewObjExpr || left.Pointee is not null))
                    return left.WithDisp(unchecked((int)rcPtr.Value));
                if (left.Expr is ConstExpr lcPtr && (right.Expr.Kind is ValueKind.Ref or ValueKind.Struct || right.Expr is AddressExpr or IndirectStructExpr or ThisStructExpr or NewObjExpr || right.Pointee is not null))
                    return right.WithDisp(unchecked((int)lcPtr.Value));
            }
            if (b.Op == "-" && right.Expr is ConstExpr subC)
            {
                if (left.Expr is FrameAddrExpr fa)
                    return new JsVal(new FrameAddrExpr(fa.Offset - unchecked((int)subC.Value)), ValueKind.I4);
            }

            // Constant integer folding
            if (left.Expr is ConstExpr lci && right.Expr is ConstExpr rci)
            {
                var l32 = unchecked((int)lci.Value);
                var r32 = unchecked((int)rci.Value);
                long? folded = b.Op switch
                {
                    "+" => l32 + r32,
                    "-" => l32 - r32,
                    "*" => l32 * r32,
                    "&" => l32 & r32,
                    "|" => l32 | r32,
                    "^" => l32 ^ r32,
                    "<<" => l32 << (r32 & 31),
                    ">>" => l32 >> (r32 & 31),
                    ">>>" => (uint)l32 >> (r32 & 31),
                    _ => null,
                };
                if (folded is { } fv)
                    return new JsVal(new ConstExpr(fv, ValueKind.I4), ValueKind.I4);
            }

            // Comparisons
            Condition? cond = b.Op switch
            {
                "==" or "===" => Condition.Eq,
                "!=" or "!==" => Condition.Ne,
                "<" => IsUnsignedExpr(b.Left, b.Right) ? Condition.LtUn : Condition.Lt,
                "<=" => IsUnsignedExpr(b.Left, b.Right) ? Condition.LeUn : Condition.Le,
                ">" => IsUnsignedExpr(b.Left, b.Right) ? Condition.GtUn : Condition.Gt,
                ">=" => IsUnsignedExpr(b.Left, b.Right) ? Condition.GeUn : Condition.Ge,
                _ => null,
            };
            if (cond is { } cOp)
                return new JsVal(new CompareExpr(cOp, left.Expr, right.Expr), ValueKind.I4);

            var outKind = left.Kind == ValueKind.R8 || right.Kind == ValueKind.R8 ? ValueKind.R8
                : left.Kind == ValueKind.R4 || right.Kind == ValueKind.R4 ? ValueKind.R4
                : ValueKind.I4;

            var cilOp = b.Op switch
            {
                "+" => CilOpCodes.Add,
                "-" => CilOpCodes.Sub,
                "*" => CilOpCodes.Mul,
                "/" => IsUnsignedExpr(b.Left, b.Right) ? CilOpCodes.Div_Un : CilOpCodes.Div,
                "%" => IsUnsignedExpr(b.Left, b.Right) ? CilOpCodes.Rem_Un : CilOpCodes.Rem,
                "&" => CilOpCodes.And,
                "|" => CilOpCodes.Or,
                "^" => CilOpCodes.Xor,
                "<<" => CilOpCodes.Shl,
                ">>" => CilOpCodes.Shr,
                ">>>" => CilOpCodes.Shr_Un,
                _ => throw new NotSupportedException($"asm.js binary op '{b.Op}'"),
            };

            return new JsVal(new Lifting.BinaryExpr(cilOp, left.Expr, right.Expr, outKind), outKind);
        }

        private JsVal? EmitCondExpr(CondExpr c, bool discard)
        {
            if (TryEvalConstInt(c.Condition, out var constCond))
                return EmitExpr(constCond != 0 ? c.Then : c.Else, discard);

            var elseLbl = new CilInstructionLabel();
            var endLbl = new CilInstructionLabel();
            EmitBranchIfFalse(c.Condition, elseLbl);
            var tVal = EmitExpr(c.Then, discard);
            if (discard)
            {
                _ctx.IL.Add(CilOpCodes.Br, endLbl);
                elseLbl.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                EmitExpr(c.Else, discard: true);
                endLbl.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
                return null;
            }
            var tType = tVal is not null ? PickStorageType(tVal, null) : _f.Int32;
            var resLoc = NewLocal(tType);
            if (tVal is not null)
            {
                Expr.EmitAs(_ctx, tVal.Expr, resLoc.VariableType);
                _ctx.IL.Add(CilOpCodes.Stloc, resLoc);
            }
            _ctx.IL.Add(CilOpCodes.Br, endLbl);
            elseLbl.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            var eVal = EmitExpr(c.Else, discard: false);
            if (eVal is not null)
            {
                Expr.EmitAs(_ctx, eVal.Expr, resLoc.VariableType);
                _ctx.IL.Add(CilOpCodes.Stloc, resLoc);
            }
            endLbl.Instruction = _ctx.IL.Add(CilOpCodes.Nop);
            return new JsVal(new LocalExpr(resLoc), Expr.KindOf(resLoc.VariableType));
        }

        private void EmitBranchIfFalse(AsmJsExpr cond, CilInstructionLabel falseTarget)
        {
            if (TryEvalConstInt(cond, out var cVal))
            {
                if (cVal == 0) _ctx.IL.Add(CilOpCodes.Br, falseTarget);
                return;
            }
            if (cond is UnaryExpr { Op: "!", Operand: var inner })
            {
                EmitBranchIfTrue(inner, falseTarget);
                return;
            }
            var val = EmitExpr(cond, discard: false);
            if (val is null)
            {
                _ctx.IL.Add(CilOpCodes.Br, falseTarget);
                return;
            }
            if (val.Expr is CompareExpr cmp)
            {
                if (cmp.Condition == Condition.Ne && cmp.Right is ConstExpr { Value: 0 })
                {
                    Expr.EmitAs(_ctx, cmp.Left, cmp.Left.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                    _ctx.IL.Add(CilOpCodes.Brfalse, falseTarget);
                    return;
                }
                if (cmp.Condition == Condition.Eq && cmp.Right is ConstExpr { Value: 0 })
                {
                    Expr.EmitAs(_ctx, cmp.Left, cmp.Left.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                    _ctx.IL.Add(CilOpCodes.Brtrue, falseTarget);
                    return;
                }
            }
            val.Expr.Emit(_ctx);
            _ctx.IL.Add(CilOpCodes.Brfalse, falseTarget);
        }

        private void EmitBranchIfTrue(AsmJsExpr cond, CilInstructionLabel trueTarget)
        {
            if (TryEvalConstInt(cond, out var cVal))
            {
                if (cVal != 0) _ctx.IL.Add(CilOpCodes.Br, trueTarget);
                return;
            }
            if (cond is UnaryExpr { Op: "!", Operand: var inner })
            {
                EmitBranchIfFalse(inner, trueTarget);
                return;
            }
            var val = EmitExpr(cond, discard: false);
            if (val is null) return;
            val.Expr.Emit(_ctx);
            _ctx.IL.Add(CilOpCodes.Brtrue, trueTarget);
        }

        // ------------------------------------------------------------------ heap load/store

        private (Expr Base, int Disp, int Size, HeapViewKind View) DecodeHeapAccess(IndexExpr ix)
        {
            if (ix.Target is not VarExpr arr || !_asmJs.HeapViews.TryGetValue(arr.Name, out var view))
                throw new InvalidOperationException($"Unsupported heap target '{ix.Target}'");

            var shift = ViewShift(view);
            var size = 1 << shift;

            var addrExpr = ix.Index;
            // Unwrap (addr >> shift) or (addr >>> shift) when shift matches view element size
            if (shift > 0 && addrExpr is BinaryExpr { Op: ">>" or ">>>", Left: var innerAddr, Right: IntLitExpr rs } && rs.Value == shift)
            {
                var baseVal = EmitExpr(innerAddr, discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
                return (baseVal.Expr, baseVal.Disp, size, view);
            }

            if (TryEvalConstInt(addrExpr, out var constIdx))
            {
                var byteAddr = unchecked((int)((uint)constIdx << shift));
                return (new ConstExpr(byteAddr, ValueKind.I4), 0, size, view);
            }

            var dynamicIdx = EmitExpr(addrExpr, discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);
            if (dynamicIdx.Expr is ConstExpr dc)
            {
                var byteAddr = unchecked((int)((uint)dc.Value << shift));
                return (new ConstExpr(byteAddr, ValueKind.I4), 0, size, view);
            }
            if (shift == 0)
                return (dynamicIdx.Expr, dynamicIdx.Disp, size, view);

            // Scaled heap base address: base + (index << shift)
            return (new Lifting.BinaryExpr(CilOpCodes.Shl, dynamicIdx.Expr, new ConstExpr(shift, ValueKind.I4), ValueKind.I4), 0, size, view);
        }

        private JsVal EmitHeapLoad(IndexExpr ix)
        {
            var (baseExpr, disp, size, view) = DecodeHeapAccess(ix);
            var viewKind = KindOfView(view);

            if (baseExpr is ConstExpr constAddr && disp == 0)
            {
                var addr32 = unchecked((int)constAddr.Value);
                if (_globalUsages.TryGetValue(addr32, out var gu))
                    return new JsVal(ExprForUsage(gu), ValueKind.I4);
                if (_sym.TryGetUsage((ulong)(uint)addr32, out var ru))
                    return new JsVal(ExprForUsage(ru), ValueKind.I4);
            }

            if (baseExpr is FrameAddrExpr fa)
            {
                var loaded = FrameLoad(fa.Offset + disp, size, view);
                return new JsVal(loaded, loaded.Kind);
            }

            Expr? resolved = null;
            if (baseExpr is IndirectStructExpr || baseExpr is AddressExpr || baseExpr.IsMarker
                || (baseExpr.Type is { } t && (Expr.KindOf(t) is ValueKind.Ref or ValueKind.Struct)))
            {
                resolved = _mem.Load(baseExpr.Type is not null && Expr.KindOf(baseExpr.Type) == ValueKind.Struct && baseExpr is not IndirectStructExpr && baseExpr is not AddressExpr
                    ? new AddressExpr(baseExpr) : baseExpr, null, 0, disp, size);
            }
            else
            {
                resolved = _mem.Load(baseExpr, null, 0, disp, size);
            }

            if (resolved is not null)
                return new JsVal(resolved, resolved.Kind);

            // Fallback: typed scalar read if pointer/address couldn't resolve to a CLR field
            var native = new NativeExpr($"mem[{baseExpr.Describe()}+0x{disp:X}:{size}]", viewKind);
            Fallbacks++;
            return new JsVal(native, viewKind);
        }

        private void EmitHeapStore(IndexExpr ix, JsVal value)
        {
            var (baseExpr, disp, size, view) = DecodeHeapAccess(ix);

            if (baseExpr is FrameAddrExpr fa)
            {
                FrameStore(fa.Offset + disp, size, view, value);
                return;
            }

            var targetBase = baseExpr.Type is { } t && Expr.KindOf(t) == ValueKind.Struct
                && baseExpr is not IndirectStructExpr && baseExpr is not AddressExpr
                ? new AddressExpr(baseExpr)
                : baseExpr;

            if (_mem.Store(_ctx, targetBase, null, 0, disp, size, value.Expr))
                return;

            if (baseExpr is AddressExpr addr && disp == 0)
            {
                addr.Emit(_ctx);
                value.Expr.Emit(_ctx);
                IndirectExpr.EmitStore(_ctx, addr.Target.Type ?? _f.Int32);
                return;
            }

            Fallbacks++;
            _ctx.IL.Add(CilOpCodes.Ldstr, $"*({baseExpr.Describe()}+0x{disp:X}) = {value.Expr.Describe()}");
            _ctx.IL.Add(CilOpCodes.Call, _stub.Intrinsics.Stmt);
        }

        // ------------------------------------------------------------------ frame slots & struct reconstruction

        private FrameSlot? StructSlotCovering(int offset) =>
            _slots.Values.FirstOrDefault(s => s.StructType is not null && offset >= s.Offset && offset < s.Offset + s.Size);

        private Expr FrameLoad(int offset, int size, HeapViewKind view)
        {
            if (StructSlotCovering(offset) is { } covering)
            {
                var rel = offset - covering.Offset;
                if (_mem.Load(new AddressExpr(new LocalExpr(covering.Local!)), null, 0, rel, size) is { } loaded)
                    return loaded;
            }
            if (_slots.TryGetValue(offset, out var ex) && ex.StructType is null && ex.Size == size && ex.Local is not null)
            {
                if (ex.ConstBits is { } cb && view == HeapViewKind.Float32)
                    return new FloatExpr(BitConverter.Int32BitsToSingle(cb), single: true);
                return new LocalExpr(ex.Local);
            }
            var loc = NewLocal(TypeOfView(view));
            _slots[offset] = new FrameSlot(offset) { Size = size, Local = loc, ScalarUsed = true };
            return new LocalExpr(loc);
        }

        private void FrameStore(int offset, int size, HeapViewKind view, JsVal value)
        {
            if (StructSlotCovering(offset) is { } covering)
            {
                if (_mem.Store(_ctx, new AddressExpr(new LocalExpr(covering.Local!)), null, 0, offset - covering.Offset, size, value.Expr))
                    return;
            }

            var wantType = value.Expr.Type is { } et && Expr.KindOf(et) is ValueKind.R4 or ValueKind.R8 or ValueKind.Ref
                ? et
                : value.Expr.Kind == ValueKind.R4 ? _f.Single
                : value.Expr.Kind == ValueKind.R8 ? _f.Double
                : TypeOfView(view);

            if (!_slots.TryGetValue(offset, out var slot) || slot.StructType is not null || slot.Size != size
                || !SignatureComparer.Default.Equals(slot.Local!.VariableType, wantType))
            {
                slot = new FrameSlot(offset) { Size = size, Local = NewLocal(wantType), ScalarUsed = true };
                _slots[offset] = slot;
            }
            slot.ConstBits = value.Expr is ConstExpr c ? unchecked((int)c.Value) : null;
            Expr.EmitAs(_ctx, value.Expr, slot.Local!.VariableType);
            _ctx.IL.Add(CilOpCodes.Stloc, slot.Local);
        }

        private Expr StructLValue(int offset, TypeSignature type, bool preserveExisting)
        {
            if (StructSlotCovering(offset) is { } covering)
            {
                var rel = offset - covering.Offset;
                if (rel == 0 && SignatureComparer.Default.Equals(covering.StructType, type))
                    return new LocalExpr(covering.Local!);
                if (rel > 0 && _mem.StructField(new LocalExpr(covering.Local!), _mem.TypeDefOf(covering.StructType!), rel) is FieldExpr fe)
                    return fe;
            }

            var size = _mem.ValueSize(type);
            var overlapping = _slots.Where(kv => kv.Value.Offset < offset + size && offset < kv.Value.Offset + kv.Value.Size).ToList();
            var preserved = preserveExisting
                ? overlapping.Select(kv => kv.Value).Where(s => s.StructType is null && s.ScalarUsed && s.Local is not null).OrderBy(s => s.Offset).ToList()
                : [];
            foreach (var kv in overlapping) _slots.Remove(kv.Key);

            var state = new FrameSlot(offset) { Size = size, StructType = type, Local = NewLocal(type) };
            _slots[offset] = state;

            if (preserved.Count > 0)
            {
                var destTd = _mem.TypeDefOf(type);
                var localExpr = new LocalExpr(state.Local);
                foreach (var s in preserved)
                {
                    var rel = s.Offset - offset;
                    if (rel < 0 || rel >= size) continue;
                    var destField = destTd >= 0 ? _mem.StructField(localExpr, destTd, rel) : null;
                    Expr srcExpr = s.ConstBits is { } cb && (destField?.Type is { } dt ? Expr.KindOf(dt) is ValueKind.R4 or ValueKind.R8 or ValueKind.I4 : Expr.KindOf(s.Local!.VariableType) is ValueKind.I4 or ValueKind.I8)
                        ? new ConstExpr(cb, ValueKind.I4, true)
                        : new LocalExpr(s.Local!);
                    _mem.Store(_ctx, new AddressExpr(localExpr), null, 0, rel, s.Size, srcExpr);
                }
            }
            return new LocalExpr(state.Local);
        }

    }
}
