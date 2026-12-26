using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    private void EmitCallTarget(EmitContext ctx, ulong targetVa, ulong pc)
    {
        if (_sym.Map.SymbolAt(targetVa) is not null)
        {
            var candidates = _sym.Map.CandidatesAt(targetVa);
            for (var r = 7; r >= 0; r--)
            {
                if (GetRegRaw(r) is not MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } mu }) continue;
                if (mu.Kind == MetadataUsageKind.MethodRef && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count)
                {
                    var spec = _sym.Registration.MethodSpecs[mu.Index];
                    var sShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, spec.MethodDefinitionIndex, mu.Index, forCallSite: true);
                    var expR = (!sShape.IsStatic ? 1 : 0) + sShape.Parameters.Count(p => !IsHfa(p, out _, out _) && !MethodShape.IsFloat(p));
                    if (r == expR && EmitManagedCall(ctx, spec.MethodDefinitionIndex, mu.Index, null)) return;
                }
                else if (mu.Kind == MetadataUsageKind.MethodDef && (uint)mu.Index < (uint)_sym.Metadata.Methods.Length && candidates.Count > 1)
                {
                    var sShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, mu.Index, -1, forCallSite: true);
                    var expR = (!sShape.IsStatic ? 1 : 0) + sShape.Parameters.Count(p => !IsHfa(p, out _, out _) && !MethodShape.IsFloat(p));
                    if (r == expR && EmitManagedCall(ctx, mu.Index, -1, null)) return;
                }
            }
            var x0 = GetRegRaw(0);
            var recvTd = x0 switch
            {
                NewObjExpr n => _mem.TypeDefOf(n.Type),
                AddressExpr a => _mem.TypeDefOf(a.Target.Type),
                _ => _mem.TypeDefOf(x0.Type),
            };
            var recvType = x0 switch
            {
                NewObjExpr n => n.Type,
                AddressExpr a => a.Target.Type,
                _ => x0.Type,
            };
            var icfCtx = new IcfCallContext(
                CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                CallerMethodIndex: _shape.MethodIndex,
                CrossCallerProfile: _helpers?.IcfProfile);
            var s = IcfResolver.Choose(candidates, recvTd, _sym.Metadata, _sym.Registration, _sym.Names, ctx.InfoLog,
                receiverIsNewObject: x0 is NewObjExpr { IsMaterialized: false }
                                     || (_method.Name == ".ctor" && x0 is ArgExpr { Parameter.Index: -1 } or AddressExpr { Target: ThisStructExpr }),
                receiverType: recvType, stubs: _stubs, module: _module,
                context: icfCtx);
            ctx.RecordAliasNote(s);
            if (s is not null && EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex, null)) return;
        }

        // Runtime helpers via anchor map or heuristic argument shape
        if (_helpers is not null)
        {
            var kind = _helpers.KindOf(targetVa);
            if (kind is Runtime.RuntimeHelperKind.WriteBarrier or Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.ScopeCleanup)
            {
                Elided++;
                var a0 = GetRegRaw(0);
                ClobberVolatiles();
                if (kind == Runtime.RuntimeHelperKind.MetadataInit && a0 is MarkerExpr or StringExpr) _regs[0] = a0;
                return;
            }
            if (kind == Runtime.RuntimeHelperKind.ObjectNew && GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } ou } ouExpr && _stubs.ToSig(_module, ou.Index) is { } ot)
            {
                Elided++;
                ClobberVolatiles();
                var td = ouExpr.Index >= 0 ? _stubs.GetTypeDef(ouExpr.Index) : (_mem.TypeDefOf(ot) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
                _regs[0] = new NewObjExpr(ot, td, new RegisterTracker(_body, _f));
                return;
            }
            if (_helpers.ExportNames.TryGetValue(targetVa, out var exp) && BuildArm64Math(exp) is { } mathExpr)
            {
                var res = NewLocal(mathExpr.Type!);
                mathExpr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, res);
                ClobberVolatiles();
                _regs[32] = new LocalExpr(res);
                return;
            }
        }
        if (GetRegRaw(0) is AddressExpr { Target: FieldExpr or StaticFieldExpr or ArrayElementExpr } && ClassifyNativeHelper(targetVa) == Arm64HelperKind.WriteBarrier)
        {
            Elided++;
            ClobberVolatiles();
            return;
        }
        var detectedKind = ClassifyNativeHelper(targetVa);
        if (detectedKind == Arm64HelperKind.NoReturn)
        {
            Elided++;
            var ex = GetRegRaw(0);
            if (ex.Kind == ValueKind.Ref && IsExceptionType(ex.Type))
                ex.Emit(ctx);
            else
                ctx.IL.Add(CilOpCodes.Ldnull);
            ClobberVolatiles();
            ctx.IL.Add(CilOpCodes.Throw);
            return;
        }
        if (detectedKind == Arm64HelperKind.Unbox)
        {
            var unboxUsage = (GetRegRaw(1) as MarkerExpr)?.Usage
                ?? ((GetRegRaw(1) as MarkerExpr)?.Base as MarkerExpr)?.Usage
                ?? (_flagRight as MarkerExpr)?.Usage
                ?? ((_flagRight as MarkerExpr)?.Base as MarkerExpr)?.Usage;
            if (unboxUsage is { Kind: MetadataUsageKind.TypeInfo } uu
                && _stubs.ToSig(_module, uu.Index) is { IsValueType: true } unboxSig)
            {
                Elided++;
                Expr.EmitAs(ctx, GetRegRaw(0), _f.Object);
                ctx.IL.Add(CilOpCodes.Unbox_Any, unboxSig.ToTypeDefOrRef());
                var unboxedLoc = NewLocal(unboxSig);
                ctx.IL.Add(CilOpCodes.Stloc, unboxedLoc);
                ClobberVolatiles();
                _regs[0] = new AddressExpr(new LocalExpr(unboxedLoc));
                return;
            }
        }
        if (detectedKind is Arm64HelperKind.WriteBarrier or Arm64HelperKind.ClassInit or Arm64HelperKind.ArrayCheck)
        {
            Elided++;
            var a0k = GetRegRaw(0);
            ClobberVolatiles();
            if (detectedKind == Arm64HelperKind.ClassInit && a0k is MarkerExpr or StringExpr)
                _regs[0] = a0k;
            return;
        }
        if (detectedKind == Arm64HelperKind.MathfRoundToInt)
        {
            var mIdx = FindStaticMethodIndex(_sym.Model, "UnityEngine.Mathf", "RoundToInt", 1);
            if (mIdx >= 0 && EmitManagedCall(ctx, mIdx, -1, null))
            {
                Elided++;
                return;
            }
            Elided++;
            var rounded = new ConvExpr(
                new MathCallExpr("Round", _f.Double, new ConvExpr(GetRegRaw(32), _f.Double)),
                _f.Int32);
            var loc = NewLocal(_f.Int32);
            rounded.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(loc);
            return;
        }
        if (detectedKind == Arm64HelperKind.Vector3Distance)
        {
            var mIdx = FindStaticMethodIndex(_sym.Model, "UnityEngine.Vector3", "Distance", 2);
            if (mIdx >= 0 && EmitManagedCall(ctx, mIdx, -1, null))
            {
                Elided++;
                return;
            }
            Elided++;
            var dx = new BinaryExpr(CilOpCodes.Sub, GetRegRaw(32), GetRegRaw(35), ValueKind.R4);
            var dy = new BinaryExpr(CilOpCodes.Sub, GetRegRaw(33), GetRegRaw(36), ValueKind.R4);
            var dz = new BinaryExpr(CilOpCodes.Sub, GetRegRaw(34), GetRegRaw(37), ValueKind.R4);
            var d2 = new BinaryExpr(CilOpCodes.Add,
                new BinaryExpr(CilOpCodes.Add,
                    new BinaryExpr(CilOpCodes.Mul, dx, dx, ValueKind.R4),
                    new BinaryExpr(CilOpCodes.Mul, dy, dy, ValueKind.R4),
                    ValueKind.R4),
                new BinaryExpr(CilOpCodes.Mul, dz, dz, ValueKind.R4),
                ValueKind.R4);
            var dist = new ConvExpr(new MathCallExpr("Sqrt", _f.Double, new ConvExpr(d2, _f.Double)), _f.Single);
            var loc = NewLocal(_f.Single);
            dist.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Stloc, loc);
            ClobberVolatiles();
            _regs[32] = new LocalExpr(loc);
            return;
        }
        if (GetRegRaw(1) is MarkerExpr { Marker: MarkerKind.ElementClass })
        {
            Elided++;
            var v0 = GetRegRaw(0);
            ClobberVolatiles();
            _regs[0] = v0;
            return;
        }
        var symName = _helpers?.ExportNames.GetValueOrDefault(targetVa) ?? _symbolNames?.GetValueOrDefault(targetVa);
        if (symName is not null)
        {
            // Decline modf when the out-pointer cannot be resolved to a store target, so the
            // call stays visible residue instead of silently dropping the integral part.
            if (symName is "modf" or "modff" && GetRegRaw(0) is StackAddrPlaceholder or AddressExpr)
            {
                var isSingle = symName == "modff";
                var floatSig = isSingle ? _f.Single : _f.Double;
                var intPartPtr = GetRegRaw(0);
                // Materialize the value before storing the integral part: the out-pointer may
                // alias the memory the value was read from.
                var valLocal = NewLocal(floatSig);
                Expr.EmitAs(ctx, GetRegRaw(32), floatSig);
                ctx.IL.Add(CilOpCodes.Stloc, valLocal);
                var valExpr = new LocalExpr(valLocal);
                Expr valD = isSingle ? new ConvExpr(valExpr, _f.Double) : valExpr;
                Expr truncD = new MathCallExpr("Truncate", _f.Double, valD);
                Expr truncTyped = isSingle ? new ConvExpr(truncD, _f.Single) : truncD;
                var intLocal = NewLocal(floatSig);
                Expr.EmitAs(ctx, truncTyped, floatSig);
                ctx.IL.Add(CilOpCodes.Stloc, intLocal);
                var intLocalExpr = new LocalExpr(intLocal);
                bool stored;
                if (intPartPtr is StackAddrPlaceholder modfSp)
                {
                    StoreStackSlot(ctx, modfSp.Key, isSingle ? 4 : 8, intLocalExpr);
                    stored = true;
                }
                else
                {
                    stored = _mem.Store(ctx, (AddressExpr)intPartPtr, null, 1, 0, isSingle ? 4 : 8, intLocalExpr);
                }
                if (stored)
                {
                    Elided++;
                    var frac = new BinaryExpr(CilOpCodes.Sub, valExpr, intLocalExpr, isSingle ? ValueKind.R4 : ValueKind.R8);
                    var fracLocal = NewLocal(floatSig);
                    Expr.EmitAs(ctx, frac, floatSig);
                    ctx.IL.Add(CilOpCodes.Stloc, fracLocal);
                    ClobberVolatiles();
                    _regs[32] = new LocalExpr(fracLocal);
                    return;
                }
            }
            if (BuildArm64Math(symName) is { } symMath)
            {
                Elided++;
                var res = NewLocal(symMath.Type!);
                symMath.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, res);
                ClobberVolatiles();
                _regs[32] = new LocalExpr(res);
                return;
            }
        }
        if (GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } u } uExpr
            && _stubs.ToSig(_module, u.Index) is { } sig)
        {
            if (sig is SzArrayTypeSignature arrSig && _regs.TryGetValue(1, out var lenExpr) && !lenExpr.IsMarker)
            {
                Elided++;
                Expr.EmitAs(ctx, lenExpr, _f.Int32);
                ctx.IL.Add(CilOpCodes.Newarr, arrSig.BaseType.ToTypeDefOrRef());
                var arrLocal = NewLocal(arrSig);
                ctx.IL.Add(CilOpCodes.Stloc, arrLocal);
                ClobberVolatiles();
                _regs[0] = new LocalExpr(arrLocal);
                return;
            }
            if (sig.IsValueType && _regs.TryGetValue(1, out var boxArg) && boxArg is AddressExpr or StackAddrPlaceholder)
            {
                Elided++;
                var valExpr = boxArg is AddressExpr ae
                    ? ae.Target
                    : LoadStackSlot(((StackAddrPlaceholder)boxArg).Key, Math.Max(1, _mem.ValueSize(sig)), MethodShape.IsFloat(sig));
                Expr.EmitAs(ctx, valExpr, sig);
                ctx.IL.Add(CilOpCodes.Box, sig.ToTypeDefOrRef());
                var boxLocal = NewLocal(_f.Object);
                ctx.IL.Add(CilOpCodes.Stloc, boxLocal);
                ClobberVolatiles();
                _regs[0] = new LocalExpr(boxLocal);
                return;
            }
            if (!sig.IsValueType && sig is not SzArrayTypeSignature and not ArrayTypeSignature)
            {
                Elided++;
                ClobberVolatiles();
                var td = uExpr.Index >= 0 ? _stubs.GetTypeDef(uExpr.Index) : (_mem.TypeDefOf(sig) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
                _regs[0] = new NewObjExpr(sig, td, new RegisterTracker(_body, _f));
                return;
            }
            if (sig.IsValueType && !_regs.ContainsKey(1))
            {
                Elided++;
                ClobberVolatiles();
                return;
            }
        }
        if (GetRegRaw(1) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } cu }
            && _stubs.ToSig(_module, cu.Index) is { IsValueType: false } castSig)
        {
            Elided++;
            Expr.EmitAs(ctx, GetRegRaw(0), _f.Object);
            ctx.IL.Add(CilOpCodes.Isinst, castSig.ToTypeDefOrRef());
            var castLocal = NewLocal(castSig);
            ctx.IL.Add(CilOpCodes.Stloc, castLocal);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(castLocal);
            return;
        }
        if (GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.MethodInfo or MarkerKind.Il2CppType or MarkerKind.StaticFields })
        {
            Elided++;
            ClobberVolatiles();
            return;
        }

        Unresolved++;
        var name = _helpers?.ExportNames.GetValueOrDefault(targetVa)
            ?? _symbolNames?.GetValueOrDefault(targetVa)
            ?? $"sub_{targetVa - _sym.Registration.Reader.ImageBase:X}";
        ctx.IL.Add(CilOpCodes.Ldstr, name);
        EmitFourCallNativeArgs(ctx);
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
        var tmp = NewLocal(_f.Int64);
        ctx.IL.Add(CilOpCodes.Stloc, tmp);
        ClobberVolatiles();
        _regs[0] = new LocalExpr(tmp);
        _ = pc;
    }

}
