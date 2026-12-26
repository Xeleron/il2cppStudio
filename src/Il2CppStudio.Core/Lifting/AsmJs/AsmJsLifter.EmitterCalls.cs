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
        // ------------------------------------------------------------------ calls

        private JsVal? EmitCall(CallExpr call, bool discard)
        {
            if (call.Callee is VarExpr fnVar)
            {
                // 1. Math.fround (ea)
                if (fnVar.Name == _asmJs.FroundVar && call.Args.Count >= 1)
                {
                    var arg = EmitExpr(call.Args[0], discard: false) ?? new JsVal(new FloatExpr(0f, true), ValueKind.R4);
                    if (discard) return null;
                    if (arg.Expr is FloatExpr fl)
                        return new JsVal(new FloatExpr((float)fl.Value, single: true), ValueKind.R4);
                    if (arg.Expr is ConstExpr cl)
                        return new JsVal(new FloatExpr(cl.Value, single: true), ValueKind.R4);
                    if (arg.Expr.Kind == ValueKind.R4)
                        return arg;
                    if (arg.Expr is ConvExpr cv && cv.Operand.Kind == ValueKind.R4)
                        return new JsVal(cv.Operand, ValueKind.R4);
                    return new JsVal(new ConvExpr(arg.Expr, _f.Single), ValueKind.R4);
                }

                // 2. Math.* aliases
                if (_asmJs.MathAliases.TryGetValue(fnVar.Name, out var mathName))
                {
                    var mathArgs = call.Args.Select(a => EmitExpr(a, discard: false)?.Expr ?? new FloatExpr(0d, false)).ToArray();
                    if (discard) return null;
                    if (mathName == "imul" && mathArgs.Length >= 2)
                        return new JsVal(new Lifting.BinaryExpr(CilOpCodes.Mul, mathArgs[0], mathArgs[1], ValueKind.I4), ValueKind.I4);
                    var pascal = mathName switch
                    {
                        "floor" => "Floor",
                        "ceil" => "Ceiling",
                        "abs" => "Abs",
                        "sqrt" => "Sqrt",
                        "pow" => "Pow",
                        "cos" => "Cos",
                        "sin" => "Sin",
                        "tan" => "Tan",
                        "acos" => "Acos",
                        "asin" => "Asin",
                        "atan" => "Atan",
                        "atan2" => "Atan2",
                        "exp" => "Exp",
                        "log" => "Log",
                        "min" => "Min",
                        "max" => "Max",
                        _ => null,
                    };
                    if (pascal is not null)
                        return new JsVal(new MathCallExpr(pascal, _f.Double, mathArgs), ValueKind.R8);
                }

                // 3. v16 Metadata / ClassInit / NullCheck helpers
                var helper = _asmJs.ClassifyHelper(fnVar.Name);
                if (helper is AsmJsHelperKind.ClassInit or AsmJsHelperKind.NullCheck)
                    return null;
                if (helper is AsmJsHelperKind.V16MethodInfo or AsmJsHelperKind.V16TypeInfo or AsmJsHelperKind.V16StringLiteral)
                {
                    if (call.Args.Count >= 1 && TryEvalConstInt(call.Args[0], out var idx)
                        && TryUsageFromHelper(helper, unchecked((int)idx), out var usage))
                    {
                        return new JsVal(ExprForUsage(usage), ValueKind.I4);
                    }
                }

                // 4. Direct managed / native function in module
                if (_asmJs.TryGetFuncVa(fnVar.Name, out var targetVa))
                    return EmitDirectOrIndirectTargetCall(targetVa, fnVar.Name, call.Args, discard);
            }
            else if (call.Callee is IndexExpr { Target: VarExpr tableVar } tableIdx)
            {
                var unwrapped = UnwrapMask(tableIdx.Index);
                if (TryEvalConstInt(unwrapped, out var slot)
                    && _asmJs.TryResolveIndirectTable(tableVar.Name, unchecked((int)slot), out var targetVa))
                {
                    return EmitDirectOrIndirectTargetCall(targetVa, $"{tableVar.Name}[{slot}]", call.Args, discard);
                }
            }

            // Evaluate args so side effects aren't dropped, then emit fallback CallNative
            var rawArgs = new List<Expr>(call.Args.Count);
            foreach (var a in call.Args)
                rawArgs.Add(EmitExpr(a, discard: false)?.Expr ?? new ConstExpr(0, ValueKind.I4));
            UnresolvedCalls++;
            Fallbacks++;
            return EmitCallNativeFallback(call.Callee.ToString() ?? "fn", rawArgs, discard);
        }

        private JsVal? EmitDirectOrIndirectTargetCall(ulong targetVa, string calleeLabel, IReadOnlyList<AsmJsExpr> rawAstArgs, bool discard)
        {
            var evalArgs = new JsVal[rawAstArgs.Count];
            for (var i = 0; i < rawAstArgs.Count; i++)
                evalArgs[i] = EmitExpr(rawAstArgs[i], discard: false) ?? new JsVal(new ConstExpr(0, ValueKind.I4), ValueKind.I4);

            var candidates = _sym.Map.CandidatesAt(targetVa);
            if (candidates.Count == 0)
            {
                // An unknown call taking a single metadata marker is not elided on shape alone: the
                // same shape is an allocation whose classification was missed, and deleting it would
                // silently drop the constructed object. It stays visible native residue.
                UnresolvedCalls++;
                Fallbacks++;
                return EmitCallNativeFallback(calleeLabel, evalArgs.Select(e => e.Expr).ToList(), discard);
            }

            // Determine receiver info for ICF disambiguation
            var c0 = candidates[0];
            var shape0 = MethodShape.Create(_md, _reg, _stubs, _mem, _module, c0.MethodIndex, c0.MethodSpecIndex, forCallSite: true);
            Expr? recvCandidate = null;
            int recvTd = -1;
            if (!shape0.IsStatic)
            {
                var thisArgPos = shape0.HasReturnBuffer ? 1 : 0;
                if (thisArgPos < evalArgs.Length)
                {
                    recvCandidate = evalArgs[thisArgPos].Expr;
                    recvTd = recvCandidate switch
                    {
                        NewObjExpr n => _mem.TypeDefOf(n.Type),
                        AddressExpr a => _mem.TypeDefOf(a.Target.Type),
                        _ => _mem.TypeDefOf(recvCandidate.Type),
                    };
                }
            }

            var chosen = IcfResolver.Choose(
                candidates,
                recvTd,
                _md,
                _reg,
                _sym.Names,
                log: _ctx.InfoLog,
                receiverIsNewObject: recvCandidate is NewObjExpr,
                receiverType: recvCandidate?.Type,
                stubs: _stubs,
                module: _module);
            _ctx.RecordAliasNote(chosen);

            if (chosen is null)
            {
                UnresolvedCalls++;
                Fallbacks++;
                return EmitCallNativeFallback(calleeLabel, evalArgs.Select(e => e.Expr).ToList(), discard);
            }
            var chosenMethodIndex = chosen.MethodIndex;
            var specIndex = chosen.MethodSpecIndex;

            // Check trailing const MethodInfo* for exact generic instantiation (GetComponent<Renderer>(), etc.)
            if (evalArgs.Length > 0 && evalArgs[^1].Expr is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } mu }
                && (uint)mu.Index < (uint)_reg.MethodSpecs.Count
                && _reg.MethodSpecs[mu.Index].MethodDefinitionIndex == chosenMethodIndex)
            {
                specIndex = mu.Index;
            }

            var shape = MethodShape.Create(_md, _reg, _stubs, _mem, _module, chosenMethodIndex, specIndex, forCallSite: true);
            var target = _stubs.MethodRefFor(_module, chosenMethodIndex, specIndex);
            if (target is null)
            {
                UnresolvedCalls++;
                Fallbacks++;
                return EmitCallNativeFallback(calleeLabel, evalArgs.Select(e => e.Expr).ToList(), discard);
            }

            var jsArgIdx = 0;
            JsVal? retPtrVal = null;
            if (shape.HasReturnBuffer)
            {
                if (jsArgIdx < evalArgs.Length) retPtrVal = evalArgs[jsArgIdx++];
            }

            JsVal? thisVal = null;
            if (!shape.IsStatic)
            {
                if (jsArgIdx < evalArgs.Length) thisVal = evalArgs[jsArgIdx++];
                if (thisVal is not null)
                    CallEmitter.RebindReceiverGeneric(ref target, ref shape, thisVal.Expr, _md, _reg, _stubs, _mem, _module, chosenMethodIndex, specIndex);
            }
            else if (_md.Version.StaticMethodsTakeDummyThis)
            {
                if (jsArgIdx < evalArgs.Length) jsArgIdx++;
            }

            // Emit `this`
            if (!shape.IsStatic && thisVal is not null)
            {
                var baseTarget = target is MethodSpecification ms ? ms.Method : target;
                var thisTargetType = baseTarget is MemberReference { Parent: TypeSpecification { Signature: { } ts } }
                    ? ts
                    : _stubs.TypeRefFor(_module, _md.Methods[chosenMethodIndex].DeclaringType)?.ToTypeSignature(shape.DeclaringIsValueType)
                    ?? _f.Object;
                if (shape.DeclaringIsValueType)
                {
                    if (thisVal.Expr is FrameAddrExpr fa)
                    {
                        var lv = StructLValue(fa.Offset, thisTargetType, preserveExisting: true);
                        _ctx.IL.Add(CilOpCodes.Ldloca, ((LocalExpr)lv).Local);
                    }
                    else if (thisVal.Expr is LocalExpr le && Expr.KindOf(le.Type) == ValueKind.Struct)
                    {
                        _ctx.IL.Add(CilOpCodes.Ldloca, le.Local);
                    }
                    else if (thisVal.Expr is AddressExpr ae)
                    {
                        ae.Emit(_ctx);
                    }
                    else
                    {
                        thisVal.Expr.Emit(_ctx);
                    }
                }
                else
                {
                    Expr.EmitAs(_ctx, thisVal.Expr, thisTargetType);
                }
            }

            // Emit managed arguments
            foreach (var pType in shape.Parameters)
            {
                if (jsArgIdx >= evalArgs.Length)
                {
                    EmitDefaultValue(pType);
                    continue;
                }

                if (pType is ByReferenceTypeSignature br)
                {
                    var arg = evalArgs[jsArgIdx++];
                    EmitByRefArg(arg, br.BaseType);
                }
                else if (MethodShape.PassedByPointer(pType, _mem))
                {
                    var arg = evalArgs[jsArgIdx++];
                    EmitStructArg(arg, pType);
                }
                else if (Expr.KindOf(pType) == ValueKind.I8 && jsArgIdx + 1 < evalArgs.Length)
                {
                    var lo = evalArgs[jsArgIdx++];
                    var hi = evalArgs[jsArgIdx++];
                    Expr.EmitAs(_ctx, new FramePairExpr(lo.Expr, hi.Expr), pType);
                }
                else
                {
                    var arg = evalArgs[jsArgIdx++];
                    Expr.EmitAs(_ctx, arg.Expr, pType);
                }
            }

            _ctx.IL.Add(CilOpCodes.Call, target);

            // Handle return value / return buffer
            var retKind = Expr.KindOf(shape.ReturnType);
            if (retKind == ValueKind.Void)
                return null;

            if (shape.HasReturnBuffer && retPtrVal is not null)
            {
                if (retPtrVal.Expr is FrameAddrExpr rfa)
                {
                    var lv = (LocalExpr)StructLValue(rfa.Offset, shape.ReturnType, preserveExisting: false);
                    _ctx.IL.Add(CilOpCodes.Stloc, lv.Local);
                    return discard ? null : new JsVal(lv, ValueKind.Struct);
                }
                if (retPtrVal.Expr is AddressExpr { Target: LocalExpr rl })
                {
                    _ctx.IL.Add(CilOpCodes.Stloc, rl.Local);
                    return discard ? null : new JsVal(rl, ValueKind.Struct);
                }
                var tmpBuf = NewLocal(shape.ReturnType);
                _ctx.IL.Add(CilOpCodes.Stloc, tmpBuf);
                return discard ? null : new JsVal(new LocalExpr(tmpBuf), ValueKind.Struct);
            }

            if (discard)
            {
                _ctx.IL.Add(CilOpCodes.Pop);
                return null;
            }

            var resLocal = NewLocal(shape.ReturnType);
            _ctx.IL.Add(CilOpCodes.Stloc, resLocal);
            return new JsVal(new LocalExpr(resLocal), Expr.KindOf(shape.ReturnType));
        }

        private void EmitByRefArg(JsVal arg, TypeSignature elemType)
        {
            if (arg.Expr is FrameAddrExpr fa)
            {
                if (Expr.KindOf(elemType) == ValueKind.Struct)
                {
                    var lv = (LocalExpr)StructLValue(fa.Offset, elemType, preserveExisting: true);
                    _ctx.IL.Add(CilOpCodes.Ldloca, lv.Local);
                    return;
                }
                if (_slots.TryGetValue(fa.Offset, out var slot) && slot.Local is not null)
                {
                    _ctx.IL.Add(CilOpCodes.Ldloca, slot.Local);
                    return;
                }
                var tmp = NewLocal(elemType);
                _slots[fa.Offset] = new FrameSlot(fa.Offset) { Size = _mem.ValueSize(elemType), Local = tmp, ScalarUsed = true };
                _ctx.IL.Add(CilOpCodes.Ldloca, tmp);
                return;
            }
            if (arg.Expr is LocalExpr le)
            {
                _ctx.IL.Add(CilOpCodes.Ldloca, le.Local);
                return;
            }
            arg.Expr.Emit(_ctx);
        }

        private void EmitStructArg(JsVal arg, TypeSignature structType)
        {
            if (arg.Expr is FrameAddrExpr fa)
            {
                var lv = StructLValue(fa.Offset, structType, preserveExisting: true);
                Expr.EmitAs(_ctx, lv, structType);
                return;
            }
            if (arg.Expr is AddressExpr ae && ae.Target.Type is not null && SignatureComparer.Default.Equals(ae.Target.Type, structType))
            {
                ae.Target.Emit(_ctx);
                return;
            }
            if (arg.Expr is IndirectStructExpr ise)
            {
                ise.Emit(_ctx);
                return;
            }
            Expr.EmitAs(_ctx, arg.Expr, structType);
        }

        private JsVal? EmitCallNativeFallback(string callee, List<Expr> args, bool discard)
        {
            _ctx.IL.Add(CilOpCodes.Ldstr, callee);
            for (var i = 0; i < 4; i++)
            {
                if (i < args.Count && args[i] is not FrameAddrExpr) Expr.EmitAs(_ctx, args[i], _f.Int64);
                else _ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            }
            _ctx.IL.Add(CilOpCodes.Call, _stub.Intrinsics.CallNative);
            if (discard)
            {
                _ctx.IL.Add(CilOpCodes.Pop);
                return null;
            }
            var loc = NewLocal(_f.Int64);
            _ctx.IL.Add(CilOpCodes.Stloc, loc);
            return new JsVal(new LocalExpr(loc), ValueKind.I8);
        }

        private void EmitReturnValue(AsmJsExpr? retExpr)
        {
            var retType = _shape.ReturnType;
            if (_shape.HasReturnBuffer && _retBuf is not null)
            {
                _ctx.IL.Add(CilOpCodes.Ldloc, _retBuf);
                _ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            if (Expr.KindOf(retType) == ValueKind.Void)
            {
                if (retExpr is not null) EmitExpr(retExpr, discard: true);
                _ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            if (retExpr is null)
            {
                EmitDefaultValue(retType);
                _ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            var v = EmitExpr(retExpr, discard: false);
            if (v is null) EmitDefaultValue(retType);
            else Expr.EmitAs(_ctx, v.Expr, retType);
            _ctx.IL.Add(CilOpCodes.Ret);
        }

        private void EmitDefaultValue(TypeSignature ret)
        {
            switch (Expr.KindOf(ret))
            {
                case ValueKind.R4: _ctx.IL.Add(CilOpCodes.Ldc_R4, 0f); break;
                case ValueKind.R8: _ctx.IL.Add(CilOpCodes.Ldc_R8, 0d); break;
                case ValueKind.I8: _ctx.IL.Add(CilOpCodes.Ldc_I8, 0L); break;
                case ValueKind.Ref: _ctx.IL.Add(CilOpCodes.Ldnull); break;
                case ValueKind.Struct:
                    var loc = NewLocal(ret);
                    _ctx.IL.Add(CilOpCodes.Ldloca, loc);
                    _ctx.IL.Add(CilOpCodes.Initobj, ret.ToTypeDefOrRef());
                    _ctx.IL.Add(CilOpCodes.Ldloc, loc);
                    break;
                default: _ctx.IL.Add(CilOpCodes.Ldc_I4_0); break;
            }
        }

        // ------------------------------------------------------------------ small utilities

        private CilLocalVariable NewLocal(TypeSignature type)
        {
            var loc = new CilLocalVariable(type);
            _def.CilMethodBody!.LocalVariables.Add(loc);
            return loc;
        }

    }
}
