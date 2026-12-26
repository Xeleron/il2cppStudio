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
        Counter($"arm64-call:direct:symbol{(_sym.Map.SymbolAt(targetVa) is null ? "no" : "yes")}:cands{Math.Min(_sym.Map.CandidatesAt(targetVa).Count, 9)}");
        // Thunk following: a proven b-only thunk names its implementation;
        // an adjustor thunk (add x0,x0,#16; b impl) additionally proves
        // the receiver is boxed and the implementation takes the unboxed
        // address. Alias annotation transfers only on successful emission
        // of the implementation identity.
        if (_thunkDepth < 4
            && Arm64NamedCall.DecodeThunk(_sym.Registration.Reader.Slice(targetVa, 24), targetVa) is { } thunk
            && thunk.ImplVa != targetVa)
        {
            if (thunk.ReceiverDelta == 0)
            {
                Counter("arm64-call:direct:thunk-follow");
                _thunkDepth++;
                try { EmitCallTarget(ctx, thunk.ImplVa, pc); }
                finally { _thunkDepth--; }
                return;
            }
            if (TryEmitAdjustorCall(ctx, thunk.ImplVa)) return;
            Counter("arm64-call:direct:adjustor-decline");
        }
        if (_sym.Map.SymbolAt(targetVa) is not null)
        {
            var candidates = _sym.Map.CandidatesAt(targetVa);
            // MethodInfo marker proof at its exact layout position
            // (register or stack slot), for spec and definition usages.
            foreach (var (marker, markerAlloc) in MethodInfoMarkers())
            {
                if (marker.Usage is not { } mu) continue;
                if (mu.Kind == MetadataUsageKind.MethodRef
                    && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count)
                {
                    var spec = _sym.Registration.MethodSpecs[mu.Index];
                    if (MarkerAtLayoutPosition(spec.MethodDefinitionIndex, mu.Index, markerAlloc)
                        && EmitManagedCall(ctx, spec.MethodDefinitionIndex, mu.Index, null)) return;
                }
                else if (mu.Kind == MetadataUsageKind.MethodDef
                    && (uint)mu.Index < (uint)_sym.Metadata.Methods.Length && candidates.Count > 1
                    && candidates.Any(c => c.MethodIndex == mu.Index))
                {
                    if (MarkerAtLayoutPosition(mu.Index, -1, markerAlloc)
                        && EmitManagedCall(ctx, mu.Index, -1, null)) return;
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
            var fresh = x0 is NewObjExpr { IsMaterialized: false }
                || (_method.Name == ".ctor" && x0 is ArgExpr { Parameter.Index: -1 } or AddressExpr { Target: ThisStructExpr });
            var icfCtx = new IcfCallContext(
                CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                CallerMethodIndex: _shape.MethodIndex,
                ReturnValueUsed: ReturnRegisterUsed(),
                CrossCallerProfile: _icfProfile ?? _helpers?.IcfProfile,
                NativeArguments: NativeIntRegisterEvidence(),
                ReceiverIsFreshAllocation: fresh,
                NativeArgumentsAreIntRegisters: true);
            var s = IcfResolver.Choose(candidates, recvTd, _sym.Metadata, _sym.Registration, _sym.Names, ctx.InfoLog,
                receiverIsNewObject: fresh,
                receiverType: recvType, stubs: _stubs, module: _module,
                context: icfCtx);
            Counter($"arm64-call:direct:icf{(s is null ? "decline" : "choose")}:alias{(s?.AliasNote is null ? "no" : "yes")}");
            if (s is not null && EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex, null))
            {
                ctx.RecordAliasNote(s);
                return;
            }
            if (s is not null) Counter("arm64-call:direct:icf-emit-fail");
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
        // Body-proven allocation identity: the type witness is the
        // descriptor argument; without it the allocation type is unknown
        // and the call stays residue rather than inventing a type.
        if (detectedKind == Arm64HelperKind.ObjectNew
            && GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } nu } nuExpr
            && _stubs.ToSig(_module, nu.Index) is { IsValueType: false } newSig
            && newSig is not SzArrayTypeSignature and not ArrayTypeSignature)
        {
            Elided++;
            ClobberVolatiles();
            var td = nuExpr.Index >= 0 ? _stubs.GetTypeDef(nuExpr.Index)
                : (_mem.TypeDefOf(newSig) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
            _regs[0] = new NewObjExpr(newSig, td, new RegisterTracker(_body, _f));
            Counter("arm64-call:direct:body-proven-object-new");
            return;
        }
        // Body-proven cast identity: throwing vs null-returning form was
        // decided by caller guard evidence at seed time; the target type
        // witness is the descriptor argument.
        if (detectedKind is Arm64HelperKind.Cast or Arm64HelperKind.IsInst
            && GetRegRaw(1) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } tu }
            && _stubs.ToSig(_module, tu.Index) is { IsValueType: false } targetSig)
        {
            Elided++;
            Expr.EmitAs(ctx, GetRegRaw(0), _f.Object);
            ctx.IL.Add(detectedKind == Arm64HelperKind.Cast ? CilOpCodes.Castclass : CilOpCodes.Isinst,
                targetSig.ToTypeDefOrRef());
            var castLoc = NewLocal(targetSig);
            ctx.IL.Add(CilOpCodes.Stloc, castLoc);
            ClobberVolatiles();
            _regs[0] = new LocalExpr(castLoc);
            Counter($"arm64-call:direct:body-proven-{(detectedKind == Arm64HelperKind.Cast ? "cast" : "isinst")}");
            return;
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

        // PLT veneer / exported-name identity for runtime helpers whose
        // managed meaning is proven by name plus argument shape. Copy
        // routines stay residue here (place-typed emission owns them).
        var pltName = _helpers?.ExportNames.GetValueOrDefault(targetVa)
            ?? _symbolNames?.GetValueOrDefault(targetVa);
        if (pltName is not null && TryEmitNamedHelper(ctx, pltName)) return;
        Counter($"arm64-call:direct:unresolved-args:head{HeadShape(_sym.Registration.Reader, targetVa)}:x0{GetRegRaw(0).GetType().Name}{(GetRegRaw(0) is MarkerExpr mx0 ? "/" + mx0.Marker : "")}:x1{GetRegRaw(1).GetType().Name}{(GetRegRaw(1) is MarkerExpr mx1 ? "/" + mx1.Marker : "")}:x2{GetRegRaw(2).GetType().Name}");
        Counter($"arm64-call:direct:unresolved-head:{HeadShape(_sym.Registration.Reader, targetVa)}:export{(_helpers?.ExportNames.ContainsKey(targetVa) == true || _symbolNames?.ContainsKey(targetVa) == true ? "yes" : "no")}");
        Counter($"arm64-call:direct:unresolved:symbol{(_sym.Map.SymbolAt(targetVa) is null ? "no" : "yes")}:export{(_helpers?.ExportNames.ContainsKey(targetVa) == true || _symbolNames?.ContainsKey(targetVa) == true ? "yes" : "no")}:helper{ClassifyNativeHelper(targetVa)}:x0{GetRegRaw(0).GetType().Name}:x1{GetRegRaw(1).GetType().Name}");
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


    private IEnumerable<(MarkerExpr Marker, Arm64NamedCall.ArgAlloc Alloc)> MethodInfoMarkers()
    {
        for (var r = 0; r < 8; r++)
            if (_regs.TryGetValue(r, out var e) && e is MarkerExpr { Marker: MarkerKind.MethodInfo } m)
                yield return (m, new Arm64NamedCall.ArgAlloc(Arm64NamedCall.ArgPlace.XReg, r));
        foreach (var (key, e) in _slots)
            if (e is MarkerExpr { Marker: MarkerKind.MethodInfo } m && key + _spDelta >= 0)
                yield return (m, new Arm64NamedCall.ArgAlloc(
                    Arm64NamedCall.ArgPlace.Stack, (int)(key + _spDelta)));
    }

    private bool MarkerAtLayoutPosition(int methodIndex, int specIndex, Arm64NamedCall.ArgAlloc alloc)
    {
        if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            methodIndex, specIndex, forCallSite: true);
        var layout = Arm64NamedCall.Layout(!shape.IsStatic,
            shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        return layout[^1] == alloc;
    }

    private IReadOnlyList<IcfNativeArgument?> NativeIntRegisterEvidence()
    {
        var args = new IcfNativeArgument?[8];
        for (var r = 0; r < 8; r++)
        {
            if (!_regs.TryGetValue(r, out var expr)) continue;
            args[r] = expr switch
            {
                ConstExpr c => new IcfNativeArgument(Kind: c.Kind, IsConstant: true, ConstantValue: c.Value),
                MarkerExpr or NativeExpr or StackAddrPlaceholder => null,
                AddressExpr a => new IcfNativeArgument(a.Target.Type, a.Target.Kind,
                    _mem.TypeDefOf(a.Target.Type)),
                NewObjExpr n => new IcfNativeArgument(n.Type, ValueKind.Ref, _mem.TypeDefOf(n.Type)),
                _ when expr.Type is not null => new IcfNativeArgument(expr.Type, expr.Kind,
                    _mem.TypeDefOf(expr.Type)),
                _ => null,
            };
        }
        return args;
    }

    private bool? ReturnRegisterUsed()
    {
        if (_curInsns is null) return null;
        var defs = new List<int>();
        var reads = new List<int>();
        for (var k = _curInsnIdx + 1; k < Math.Min(_curInsns.Count, _curInsnIdx + 9); k++)
        {
            var ins = _curInsns[k].Ins;
            if (ins.Mnemonic is Arm64Mnemonic.B or Arm64Mnemonic.BR or Arm64Mnemonic.RET) return null;
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (reads.Contains(0) || reads.Contains(32)) return true;
            if (defs.Contains(0) && defs.Contains(32)) return false;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR) return null;
        }
        return null;
    }

    private bool TryEmitAdjustorCall(EmitContext ctx, ulong implVa)
    {
        var x0 = GetRegRaw(0);
        if (x0.Kind != ValueKind.Ref || x0.Type is null || x0 is MarkerExpr or NativeExpr or ConstExpr)
            return false;
        var candidates = _sym.Map.CandidatesAt(implVa);
        if (candidates.Count == 0) return false;
        var recvTd = _mem.TypeDefOf(x0.Type);
        var s = IcfResolver.Choose(candidates, recvTd, _sym.Metadata, _sym.Registration, _sym.Names,
            ctx.InfoLog, receiverType: x0.Type, stubs: _stubs, module: _module,
            context: new IcfCallContext(
                CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length
                    ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                CallerMethodIndex: _shape.MethodIndex,
                CrossCallerProfile: _icfProfile ?? _helpers?.IcfProfile,
                NativeArguments: NativeIntRegisterEvidence(),
                NativeArgumentsAreIntRegisters: true));
        if (s is null) return false;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module,
            s.MethodIndex, s.MethodSpecIndex, forCallSite: true);
        if (shape.IsStatic || !shape.DeclaringIsValueType) return false;
        var declTd = (uint)s.MethodIndex < (uint)_sym.Metadata.Methods.Length
            ? _sym.Metadata.Methods[s.MethodIndex].DeclaringType : -1;
        var declSig = declTd >= 0 ? _stubs.TypeRefFor(_module, declTd)?.ToTypeSignature(true) : null;
        if (declSig is null) return false;
        // Receiver must be the boxed value type, a base of it, or an
        // interface it implements; anything else declines.
        if (recvTd >= 0 && declTd >= 0 && recvTd != declTd
            && !_mem.IsStrictDerivedFrom(declTd, recvTd)
            && !_sym.Metadata.TypeDefinitions[recvTd].IsInterface
            && x0.Type.FullName is not ("System.Object" or "System.ValueType" or "System.Enum"))
            return false;
        Counter("arm64-call:direct:adjustor");
        var unboxed = new UnboxAddressExpr(x0, declSig);
        if (!EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex, unboxed)) return false;
        ctx.RecordAliasNote(s);
        return true;
    }

    private bool TryEmitNamedHelper(EmitContext ctx, string name)
    {
        if (name.Contains("wbarrier", StringComparison.OrdinalIgnoreCase)
            || name.Contains("runtime_class_init", StringComparison.OrdinalIgnoreCase)
            || name.Contains("metadata_init", StringComparison.OrdinalIgnoreCase))
        {
            Elided++;
            var a0 = GetRegRaw(0);
            ClobberVolatiles();
            if (a0 is MarkerExpr or StringExpr) _regs[0] = a0;
            Counter("arm64-call:direct:plt-helper-elided");
            return true;
        }
        if (name == "il2cpp_object_new"
            && GetRegRaw(0) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } ou } ouExpr
            && _stubs.ToSig(_module, ou.Index) is { } ot)
        {
            Elided++;
            ClobberVolatiles();
            var td = ouExpr.Index >= 0 ? _stubs.GetTypeDef(ouExpr.Index)
                : (_mem.TypeDefOf(ot) is >= 0 and var tdi ? _stubs.GetTypeDef(tdi) : null);
            _regs[0] = new NewObjExpr(ot, td, new RegisterTracker(_body, _f));
            Counter("arm64-call:direct:plt-object-new");
            return true;
        }
        if (name is "abort" or "__stack_chk_fail"
            || name.Contains("raise_exception", StringComparison.Ordinal)
            || name.Contains("il2cpp_codegen_raise_", StringComparison.Ordinal))
        {
            Elided++;
            var ex = GetRegRaw(0);
            if (ex.Kind == ValueKind.Ref && IsExceptionType(ex.Type)) ex.Emit(ctx);
            else ctx.IL.Add(CilOpCodes.Ldnull);
            ClobberVolatiles();
            ctx.IL.Add(CilOpCodes.Throw);
            Counter("arm64-call:direct:plt-noreturn");
            return true;
        }
        return false;
    }

    /// <summary>Managed pointer to a boxed value: <c>unbox</c>, not a copy.</summary>
    private sealed class UnboxAddressExpr(Expr value, TypeSignature targetType) : Expr
    {
        public override TypeSignature Type => targetType.MakeByReferenceType();
        public override ValueKind Kind => ValueKind.Native;
        internal override string DescribeAddress() => $"unbox({value.DescribeAddress()}, {targetType.Name})";
        public override void Emit(EmitContext ctx)
        {
            Expr.EmitAs(ctx, value, ctx.Module.CorLibTypeFactory.Object);
            ctx.IL.Add(CilOpCodes.Unbox, TypeToken(targetType));
        }
    }
}
