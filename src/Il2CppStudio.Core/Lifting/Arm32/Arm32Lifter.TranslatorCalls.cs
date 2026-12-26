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
        private void EmitCallTarget(EmitContext ctx, ulong targetVa)
        {
            if (_sym.Map.SymbolAt(targetVa) is not null)
            {
                var r0 = ReadReg("r0");
                var recvType = r0 is NewObjExpr no ? no.Type : r0 is AddressExpr ae ? ae.Target.Type : r0.Type;
                var td = _mem.TypeDefOf(recvType);
                var icfCtx = new IcfCallContext(
                    CallerTypeDef: (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1,
                    CallerMethodIndex: _shape.MethodIndex,
                    CrossCallerProfile: _helpers?.IcfProfile);
                var s = IcfResolver.Choose(_sym.Map.CandidatesAt(targetVa), td, _sym.Metadata, _sym.Registration, _sym.Names, ctx.InfoLog,
                    receiverIsNewObject: r0 is NewObjExpr { IsMaterialized: false },
                    receiverType: recvType, stubs: _stubs, module: _module,
                    context: icfCtx);
                ctx.RecordAliasNote(s);
                if (s is not null && EmitManagedCall(ctx, s.MethodIndex, s.MethodSpecIndex)) return;
            }

            var helperKind = _classifier.ClassifyWithSymbol(targetVa, out var symName);
            switch (helperKind)
            {
                case Arm32HelperKind.ClassInit:
                {
                    var r0 = _regs.TryGetValue("r0", out var r0e) && r0e is MarkerExpr ? r0e : null;
                    Elided++;
                    ClobberVolatiles();
                    if (r0 is not null) _regs["r0"] = r0;
                    return;
                }
                case Arm32HelperKind.NullCheck or Arm32HelperKind.WriteBarrier
                    or Arm32HelperKind.V16MethodInfo or Arm32HelperKind.V16TypeInfo or Arm32HelperKind.V16StringLiteral
                    or Arm32HelperKind.V16Il2CppType or Arm32HelperKind.V16FieldInfo or Arm32HelperKind.ArrayElementStoreCheck:
                    Elided++;
                    ClobberVolatiles();
                    return;

                case Arm32HelperKind.IdentityPassThrough:
                {
                    var pass = ReadReg("r0");
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = pass;
                    return;
                }

                case Arm32HelperKind.ObjectNew:
                {
                    var r0 = ReadReg("r0");
                    if (ResolveTypeSigFromArg(r0, out var ot, out var otd))
                    {
                        Elided++;
                        ClobberVolatiles();
                        _regs["r0"] = new NewObjExpr(ot!, otd, new RegisterTracker(_body, _f));
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.ArrayNew:
                {
                    var r0 = ReadReg("r0");
                    var len = ReadReg("r1");
                    if (ResolveTypeSigFromArg(r0, out var arrSig, out _) && arrSig is SzArrayTypeSignature sz)
                    {
                        Elided++;
                        Expr.EmitAs(ctx, len, _f.Int32);
                        ctx.IL.Add(CilOpCodes.Newarr, Expr.TypeToken(sz.BaseType));
                        var arrLoc = NewLocal(sz);
                        ctx.IL.Add(CilOpCodes.Stloc, arrLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(arrLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.ArrayNew2:
                {
                    var r0 = ReadReg("r0");
                    var d0 = ReadReg("r1");
                    var d1 = ReadReg("r2");
                    if (ResolveTypeSigFromArg(r0, out var arrSig, out _) && arrSig is ArrayTypeSignature mdArr)
                    {
                        Elided++;
                        Expr.EmitAs(ctx, d0, _f.Int32);
                        Expr.EmitAs(ctx, d1, _f.Int32);
                        var ctor = new MemberReference(new TypeSpecification(mdArr), ".ctor",
                            MethodSignature.CreateInstance(_f.Void, [_f.Int32, _f.Int32]));
                        ctx.IL.Add(CilOpCodes.Newobj, ctor);
                        var arrLoc = NewLocal(mdArr);
                        ctx.IL.Add(CilOpCodes.Stloc, arrLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(arrLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.Array2DAddress:
                {
                    var arr = ReadReg("r0");
                    var i0 = ReadReg("r1");
                    var i1 = ReadReg("r2");
                    var elemType = arr.Type is ArrayTypeSignature a2 ? a2.BaseType : _f.Object;
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = new Array2DElementPtrExpr(arr, i0, i1, elemType);
                    return;
                }

                case Arm32HelperKind.InitObj:
                {
                    var tArg = ReadReg("r0");
                    var ptrArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var initType, out _))
                    {
                        Elided++;
                        if (ptrArg is StackAddrPlaceholder sp)
                        {
                            var loc = GetOrCreatePromotedLocal(sp.Key, initType, Expr.KindOf(initType));
                            if (initType is GenericParameterSignature || Expr.KindOf(initType) == ValueKind.Struct)
                            {
                                ctx.IL.Add(CilOpCodes.Ldloca, loc);
                                ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(initType));
                            }
                            else
                            {
                                EmitDefaultValueForType(ctx, initType);
                                ctx.IL.Add(CilOpCodes.Stloc, loc);
                            }
                        }
                        else if (ptrArg.Type is ByReferenceTypeSignature || ptrArg is AddressExpr)
                        {
                            ptrArg.Emit(ctx);
                            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(initType));
                        }
                        ClobberVolatiles();
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.Box:
                {
                    var tArg = ReadReg("r0");
                    var ptrArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var boxType, out _))
                    {
                        Elided++;
                        Expr val = ptrArg is StackAddrPlaceholder sp
                            ? ReadFrameOrSlot(sp.Key, Expr.KindOf(boxType))
                            : ptrArg;
                        Expr.EmitAs(ctx, val, boxType);
                        ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(boxType));
                        var boxLoc = NewLocal(_f.Object);
                        ctx.IL.Add(CilOpCodes.Stloc, boxLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(boxLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.Unbox or Arm32HelperKind.UnboxNullable:
                {
                    var obj = ReadReg("r0");
                    var tArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var valSig, out _))
                    {
                        Elided++;
                        Expr.EmitAs(ctx, obj, _f.Object);
                        ctx.IL.Add(CilOpCodes.Unbox_Any, Expr.TypeToken(valSig));
                        var unboxLoc = NewLocal(valSig);
                        ctx.IL.Add(CilOpCodes.Stloc, unboxLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new AddressExpr(new LocalExpr(unboxLoc));
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.IsInst or Arm32HelperKind.Castclass:
                {
                    var obj = ReadReg("r0");
                    var tArg = ReadReg("r1");
                    if (ResolveTypeSigFromArg(tArg, out var targetSig, out _))
                    {
                        Elided++;
                        Expr.EmitAs(ctx, obj, _f.Object);
                        ctx.IL.Add(helperKind == Arm32HelperKind.IsInst ? CilOpCodes.Isinst : CilOpCodes.Castclass, Expr.TypeToken(targetSig));
                        var resLoc = NewLocal(targetSig);
                        ctx.IL.Add(CilOpCodes.Stloc, resLoc);
                        ClobberVolatiles();
                        _regs["r0"] = new LocalExpr(resLoc);
                        return;
                    }
                    break;
                }

                case Arm32HelperKind.IsAssignableFrom:
                {
                    // Runtime type check helper: the result is not modeled, so it stays visible
                    // residue instead of a fabricated constant false.
                    Unresolved++;
                    ClobberVolatiles();
                    _regs["r0"] = new NativeExpr("is_assignable_from", ValueKind.I4);
                    return;
                }

                case Arm32HelperKind.IndexOutOfRange:
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = new NewObjExpr(_module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "IndexOutOfRangeException").ToTypeSignature(false), null, new RegisterTracker(_body, _f));
                    return;

                case Arm32HelperKind.RaiseException:
                {
                    var ex = ReadReg("r0");
                    Elided++;
                    if (ex.Kind == ValueKind.Ref && ex.Type is not null && !ex.IsMarker)
                        ex.Emit(ctx);
                    else
                        ctx.IL.Add(CilOpCodes.Ldnull);
                    ClobberVolatiles();
                    ctx.IL.Add(CilOpCodes.Throw);
                    return;
                }

                case Arm32HelperKind.VirtInvoke:
                {
                    if (ReadReg("r0") is ConstExpr { Value: >= 0 and var slotLong })
                    {
                        var slot = (int)slotLong;
                        var obj = ReadReg("r1");
                        var td = _mem.TypeDefOf(obj.Type);
                        if (td >= 0 && VTableResolver.Resolve(_sym.Metadata, td, slot, _sym.Registration, _sym.Names) is { } vt)
                        {
                            if (EmitManagedCall(ctx, vt.MethodIndex, vt.SpecIndex, argOffset: 1))
                                return;
                        }
                    }
                    else if (ReadReg("r1") is ConstExpr { Value: >= 0 and var sretSlot })
                    {
                        var slot = (int)sretSlot;
                        var obj = ReadReg("r2");
                        var td = _mem.TypeDefOf(obj.Type);
                        if (td >= 0 && VTableResolver.Resolve(_sym.Metadata, td, slot, _sym.Registration, _sym.Names) is { } vt)
                        {
                            if (EmitManagedCall(ctx, vt.MethodIndex, vt.SpecIndex, argOffset: 2, sretWordOverride: 0))
                                return;
                        }
                    }
                    break;
                }

                case Arm32HelperKind.IfaceInvoke:
                {
                    if (ReadReg("r0") is ConstExpr { Value: >= 0 and var slotLong }
                        && ReadReg("r1") is MarkerExpr { Marker: MarkerKind.TypeInfo } ifaceM
                        && VTableResolver.Resolve(_sym.Metadata, ifaceM.Index, (int)slotLong, _sym.Registration, _sym.Names) is { } invT)
                    {
                        if (EmitManagedCall(ctx, invT.MethodIndex, invT.SpecIndex, argOffset: 2))
                            return;
                    }
                    break;
                }

                case Arm32HelperKind.Memset:
                {
                    var dst = ReadReg("r0");
                    var fill = ReadReg("r1");
                    if (fill is ConstExpr { Value: 0 } && dst is StackAddrPlaceholder sp && _promotedLocals.TryGetValue(sp.Key, out var loc))
                    {
                        EmitDefaultValueForType(ctx, loc.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, loc);
                        Elided++;
                    }
                    else
                    {
                        // The memory write is not modeled; keep it visible residue instead of
                        // eliding a side effect.
                        Unresolved++;
                        ctx.IL.Add(CilOpCodes.Ldstr, $"memset({dst.Describe()}, {fill.Describe()}, {ReadReg("r2").Describe()})");
                        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                    }
                    ClobberVolatiles();
                    _regs["r0"] = dst;
                    return;
                }

                case Arm32HelperKind.Memcpy:
                {
                    var dst = ReadReg("r0");
                    Unresolved++;
                    ctx.IL.Add(CilOpCodes.Ldstr, $"memcpy({dst.Describe()}, {ReadReg("r1").Describe()}, {ReadReg("r2").Describe()})");
                    ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
                    ClobberVolatiles();
                    _regs["r0"] = dst;
                    return;
                }

                case Arm32HelperKind.DivI32 or Arm32HelperKind.ModI32 or Arm32HelperKind.DivU32 or Arm32HelperKind.ModU32:
                {
                    var a = ReadReg("r0");
                    var b = ReadReg("r1");
                    var op = helperKind switch
                    {
                        Arm32HelperKind.DivI32 => CilOpCodes.Div,
                        Arm32HelperKind.ModI32 => CilOpCodes.Rem,
                        Arm32HelperKind.DivU32 => CilOpCodes.Div_Un,
                        _ => CilOpCodes.Rem_Un,
                    };
                    var expr = new BinaryExpr(op, a, b, ValueKind.I4);
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = expr;
                    return;
                }

                case Arm32HelperKind.DivI64 or Arm32HelperKind.ModI64 or Arm32HelperKind.DivU64 or Arm32HelperKind.ModU64:
                {
                    var isSigned = helperKind is Arm32HelperKind.DivI64 or Arm32HelperKind.ModI64;
                    var a64 = Combine64Pair(ReadReg("r0"), ReadReg("r1"));
                    var b64 = Combine64Pair(ReadReg("r2"), ReadReg("r3"));
                    var isDivMod = helperKind is Arm32HelperKind.DivI64 or Arm32HelperKind.DivU64;
                    var t64 = isSigned ? _f.Int64 : _f.UInt64;
                    var qLoc = NewLocal(t64);
                    var rLoc = NewLocal(t64);
                    Expr.EmitAs(ctx, a64, t64);
                    Expr.EmitAs(ctx, b64, t64);
                    if (isDivMod)
                    {
                        ctx.IL.Add(isSigned ? CilOpCodes.Div : CilOpCodes.Div_Un);
                        ctx.IL.Add(CilOpCodes.Stloc, qLoc);
                        // Also compute remainder into (r2, r3) per AAPCS __aeabi_ldivmod spec
                        Expr.EmitAs(ctx, a64, t64);
                        Expr.EmitAs(ctx, b64, t64);
                        ctx.IL.Add(isSigned ? CilOpCodes.Rem : CilOpCodes.Rem_Un);
                        ctx.IL.Add(CilOpCodes.Stloc, rLoc);
                        Elided++;
                        ClobberVolatiles();
                        var qe = new LocalExpr(qLoc);
                        var re = new LocalExpr(rLoc);
                        _regs["r0"] = new Half64Expr(qe, false);
                        _regs["r1"] = new Half64Expr(qe, true);
                        _regs["r2"] = new Half64Expr(re, false);
                        _regs["r3"] = new Half64Expr(re, true);
                    }
                    else
                    {
                        ctx.IL.Add(isSigned ? CilOpCodes.Rem : CilOpCodes.Rem_Un);
                        ctx.IL.Add(CilOpCodes.Stloc, rLoc);
                        Elided++;
                        ClobberVolatiles();
                        var re = new LocalExpr(rLoc);
                        _regs["r0"] = new Half64Expr(re, false);
                        _regs["r1"] = new Half64Expr(re, true);
                    }
                    return;
                }

                case Arm32HelperKind.ConstFloat when _classifier.TryGetConstFloatBits(targetVa, out var fBits):
                {
                    var fe = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)fBits)), true);
                    Elided++;
                    ClobberVolatiles();
                    _regs["r0"] = fe;
                    _regs["s0"] = fe;
                    return;
                }

                case Arm32HelperKind.CrtMath when symName is not null:
                {
                    if (TryEmitCrtMathCall(ctx, symName))
                        return;
                    break;
                }
            }

            if (_helpers?.KindOf(targetVa) is Runtime.RuntimeHelperKind.MetadataInit or Runtime.RuntimeHelperKind.ClassInit or Runtime.RuntimeHelperKind.WriteBarrier)
            {
                Elided++;
                ClobberVolatiles();
                return;
            }
            Unresolved++;
            var name = symName ?? _helpers?.ExportNames.GetValueOrDefault(targetVa) ?? $"sub_{targetVa - _sym.Registration.Reader.ImageBase:X}";
            ctx.IL.Add(CilOpCodes.Ldstr, name);
            Emit4Args(ctx);
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
            _regs["r0"] = StoreI64ToI32(ctx);
            ClobberVolatiles();
        }

        private bool TryEmitCrtMathCall(EmitContext ctx, string symName)
        {
            var isFloat32 = symName.EndsWith('f') && symName is not "modf" and not "erf";
            var argCount = Runtime.CrtMath.ArgCount(symName);
            if (argCount == 0) return false;
            // Softfp calling convention: float args live in r0, r1 (doubles in r0:r1, r2:r3).
            // The shared CRT table gives the expression its C semantics (fmod is the
            // truncating remainder, round is ties away from zero).
            var args = new Expr[argCount];
            for (var i = 0; i < argCount; i++)
            {
                args[i] = isFloat32
                    ? new ConvExpr(AsSingleExpr(ReadReg(i == 0 ? "r0" : "r1")), _f.Double)
                    : CombineDoublePair(ReadReg(i == 0 ? "r0" : "r2"), ReadReg(i == 0 ? "r1" : "r3"));
            }
            if (Runtime.CrtMath.BuildFromDoubleArgs(symName, args, _f) is not { } call) return false;
            if (isFloat32)
            {
                Expr.EmitAs(ctx, new ConvExpr(call, _f.Single), _f.Single);
                var loc = NewLocal(_f.Single);
                ctx.IL.Add(CilOpCodes.Stloc, loc);
                Elided++;
                ClobberVolatiles();
                _regs["r0"] = new LocalExpr(loc);
                _regs["s0"] = _regs["r0"];
            }
            else
            {
                Expr.EmitAs(ctx, call, _f.Double);
                var loc = NewLocal(_f.Double);
                ctx.IL.Add(CilOpCodes.Stloc, loc);
                Elided++;
                ClobberVolatiles();
                var de = new LocalExpr(loc);
                _regs["r0"] = new DoubleToHalfExpr(de, false);
                _regs["r1"] = new DoubleToHalfExpr(de, true);
                _regs["d0"] = de;
            }
            return true;
        }

        private static Expr AsSingleExpr(Expr e)
        {
            if (e.Kind == ValueKind.R4) return e;
            if (e is ConstExpr c) return new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)c.Value)), true);
            return e;
        }

        private bool ResolveTypeSigFromArg(Expr arg, [System.Diagnostics.CodeAnalysis.NotNullWhen(true)] out TypeSignature? sig, out TypeDefinition? td)
        {
            sig = null;
            td = null;
            if (arg is MarkerExpr { Marker: MarkerKind.TypeInfo or MarkerKind.Klass or MarkerKind.Il2CppType } tm)
            {
                if (tm.Usage is { Kind: MetadataUsageKind.TypeInfo or MetadataUsageKind.Il2CppType } tu)
                    sig = _stubs.ToSig(_module, tu.Index);
                else if (tm.Index >= 0)
                    sig = _stubs.TypeRefFor(_module, tm.Index)?.ToTypeSignature(false);
                if (tm.Index >= 0)
                    td = _stubs.GetTypeDef(tm.Index);
                return sig is not null;
            }
            return false;
        }

        private static void EmitDefaultValueForType(EmitContext ctx, TypeSignature t)
        {
            switch (Expr.KindOf(t))
            {
                case ValueKind.Ref: ctx.IL.Add(CilOpCodes.Ldnull); break;
                case ValueKind.R4: ctx.IL.Add(CilOpCodes.Ldc_R4, 0f); break;
                case ValueKind.R8: ctx.IL.Add(CilOpCodes.Ldc_R8, 0d); break;
                case ValueKind.I8: ctx.IL.Add(CilOpCodes.Ldc_I8, 0L); break;
                default: ctx.IL.Add(CilOpCodes.Ldc_I4_0); break;
            }
        }

        private void ReplaceExprEverywhere(Expr oldExpr, Expr newExpr)
        {
            foreach (var k in _regs.Keys.ToList())
                if (ReferenceEquals(_regs[k], oldExpr))
                    _regs[k] = newExpr;
            foreach (var k in _slots.Keys.ToList())
                if (ReferenceEquals(_slots[k], oldExpr))
                    _slots[k] = newExpr;
            foreach (var k in _pendingNewObjAtSlot.Keys.ToList())
            {
                if (ReferenceEquals(_pendingNewObjAtSlot[k], oldExpr))
                    _pendingNewObjAtSlot.Remove(k);
            }
        }

        private IMethodDescriptor? DelegateCtorFor(NewObjExpr obj, IMethodDescriptor resolved)
        {
            if (resolved.Signature is not MethodSignature { ParameterTypes.Count: 2 } sig
                || sig.ParameterTypes[0].ElementType != ElementType.Object
                || sig.ParameterTypes[1].ElementType != ElementType.I) return null;
            if (resolved.DeclaringType is { } dt && dt.FullName == obj.Type.FullName) return null;
            return new MemberReference(obj.Type.ToTypeDefOrRef(), ".ctor", sig);
        }

        private IMethodDescriptor? FunctionPointer(MetadataUsage u) => u.Kind switch
        {
            MetadataUsageKind.MethodDef => _stubs.MethodRefFor(_module, u.Index),
            MetadataUsageKind.MethodRef when (uint)u.Index < (uint)_sym.Registration.MethodSpecs.Count =>
                _stubs.MethodRefFor(_module, _sym.Registration.MethodSpecs[u.Index].MethodDefinitionIndex, u.Index),
            _ => null,
        };

        private bool EmitManagedCall(EmitContext ctx, int methodIndex, int specIndex, int argOffset = 0, int? sretWordOverride = null)
        {
            if (methodIndex < 0 && specIndex >= 0 && specIndex < _sym.Registration.MethodSpecs.Count)
                methodIndex = _sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
            if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;

            Expr ReadArgWord(int pos, bool isFloatHint = false) =>
                pos < 4 ? ReadReg($"r{pos}") : (_slots.GetValueOrDefault(4L * (pos - 4) - _spDelta) ?? new ConstExpr(0, isFloatHint ? ValueKind.R4 : ValueKind.I4));

            var baseShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);
            var dummyThisWord = baseShape.IsStatic && _sym.Metadata.Version.StaticMethodsTakeDummyThis ? 1 : 0;
            var rPos = argOffset + (baseShape.HasReturnBuffer && sretWordOverride is null ? 1 : 0) + (baseShape.IsStatic ? dummyThisWord : 1);
            for (var p = 0; p < baseShape.Parameters.Count; p++)
            {
                var pt = baseShape.Parameters[p];
                var pk = Expr.KindOf(pt);
                if (pt is ByReferenceTypeSignature) rPos++;
                else if (pk is ValueKind.I8 or ValueKind.R8) { if ((rPos & 1) != 0) rPos++; rPos += 2; }
                else if (pk == ValueKind.Struct) rPos += Math.Max(1, (_mem.ValueSize(pt) + 3) / 4);
                else rPos++;
            }
            var miExpr = ReadArgWord(rPos);
            if (miExpr is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } mu }
                && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count && _sym.Registration.MethodSpecs[mu.Index].MethodDefinitionIndex == methodIndex)
                specIndex = mu.Index;

            var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
            if (target is null) return false;
            var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);

            var rIdx = argOffset;
            var retPtr = shape.HasReturnBuffer ? ReadArgWord(sretWordOverride ?? rIdx++) : null;
            var thisExpr = shape.IsStatic ? null : ReadArgWord(rIdx++);
            if (shape.IsStatic && _sym.Metadata.Version.StaticMethodsTakeDummyThis) rIdx++;
            CallEmitter.RebindReceiverGeneric(ref target, ref shape, thisExpr, _sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);

            // Collapse object_new + .ctor into `newobj T(...)`
            var isCtor = _sym.Metadata.GetString(_sym.Metadata.Methods[methodIndex].NameIndex) == ".ctor";
            if (thisExpr is NewObjExpr { IsMaterialized: false } inlined && isCtor
                && DelegateCtorFor(inlined, target) is null
                && inlined.Definition is not null && _stubs.GetMethodDef(methodIndex)?.DeclaringType != inlined.Definition)
            {
                // Derived constructor inlined: materialize the uninitialized allocation and let the
                // normal call path below run the base constructor with its real arguments.
                var mat = inlined.Materialize(ctx);
                ReplaceExprEverywhere(inlined, mat);
                thisExpr = mat;
            }
            var collapsingCtor = thisExpr is NewObjExpr { IsMaterialized: false } pendingNew && isCtor ? pendingNew : null;

            if (thisExpr is not null && collapsingCtor is null)
            {
                var baseTarget = target is MethodSpecification ms ? ms.Method : target;
                var declSig = baseTarget is MemberReference { Parent: TypeSpecification { Signature: { } ts } }
                    ? ts
                    : _stubs.TypeRefFor(_module, _sym.Metadata.Methods[methodIndex].DeclaringType)?.ToTypeSignature(shape.DeclaringIsValueType);
                if (shape.DeclaringIsValueType) new AddressExpr(thisExpr).Emit(ctx);
                else if (thisExpr is ConstExpr { Value: 0 }) ctx.IL.Add(CilOpCodes.Ldnull);
                else if (declSig is not null) Expr.EmitAs(ctx, thisExpr, declSig);
                else thisExpr.Emit(ctx);
            }

            for (var p = 0; p < shape.Parameters.Count; p++)
            {
                var pt = shape.Parameters[p];
                var pk = Expr.KindOf(pt);
                if (pt is ByReferenceTypeSignature br)
                {
                    var arg = ReadArgWord(rIdx++);
                    if (arg is StackAddrPlaceholder sp)
                    {
                        var refLoc = GetOrCreatePromotedLocal(sp.Key, br.BaseType, Expr.KindOf(br.BaseType));
                        arg = new AddressExpr(new LocalExpr(refLoc));
                    }
                    if (arg is AddressExpr { Target: not NativeExpr } || arg.Type is ByReferenceTypeSignature)
                        arg.Emit(ctx);
                    else
                        Expr.EmitAs(ctx, arg, pt);
                    continue;
                }
                if (pk is ValueKind.I8 or ValueKind.R8)
                {
                    if ((rIdx & 1) != 0) rIdx++;
                    var lo = ReadArgWord(rIdx++);
                    var hi = ReadArgWord(rIdx++);
                    var arg64 = pk == ValueKind.R8 ? CombineDoublePair(lo, hi) : Combine64Pair(lo, hi);
                    Expr.EmitAs(ctx, arg64, pt);
                    continue;
                }
                if (pk == ValueKind.Struct)
                {
                    var arg = ReadArgWord(rIdx);
                    var wordCount = Math.Max(1, (_mem.ValueSize(pt) + 3) / 4);
                    if (arg is FieldExpr { Instance: var srcStruct } && srcStruct.Type?.FullName == pt.FullName)
                    {
                        arg = srcStruct;
                    }
                    else if (pt.FullName is "UnityEngine.Vector2" or "UnityEngine.Vector3" or "UnityEngine.Vector4" or "UnityEngine.Quaternion" or "UnityEngine.Color"
                        && wordCount is 2 or 3 or 4)
                    {
                        var lanes = new List<Expr>(wordCount);
                        var allFloat = true;
                        for (var c = 0; c < wordCount; c++)
                        {
                            var raw = ReadArgWord(rIdx + c, isFloatHint: true);
                            var fl = PackedFloatHelpers.AsFloat32(raw);
                            if (fl is null) { allFloat = false; break; }
                            lanes.Add(fl);
                        }
                        if (allFloat && PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx, pt, lanes))
                        {
                            rIdx += wordCount;
                            continue;
                        }
                    }
                    rIdx += wordCount;
                    Expr.EmitAs(ctx, arg, pt);
                    continue;
                }

                var arg1 = ReadArgWord(rIdx++, pk == ValueKind.R4);
                // Delegate (object, IntPtr method): MethodInfo* becomes ldftn
                if (pk == ValueKind.Native && arg1 is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } fnUsage } && FunctionPointer(fnUsage) is { } fnPtr)
                {
                    ctx.IL.Add(CilOpCodes.Ldftn, fnPtr);
                    continue;
                }
                if (pt.FullName == "System.RuntimeTypeHandle" && arg1 is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu }
                    && _stubs.ToSig(_module, tu.Index) is { } typeSig)
                {
                    ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(typeSig));
                    continue;
                }
                if (pt.FullName == "System.RuntimeFieldHandle" && arg1 is MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { } fu })
                {
                    IFieldDescriptor? fRef = null;
                    if (fu.Index < 0)
                    {
                        var absIdx = fu.Index & int.MaxValue;
                        var td = _sym.Metadata.Fields.Length > 0 && (uint)absIdx < (uint)_sym.Metadata.Fields.Length
                            ? Enumerable.Range(0, _sym.Metadata.TypeDefinitions.Length).FirstOrDefault(ti =>
                            {
                                var def = _sym.Metadata.TypeDefinitions[ti];
                                return absIdx >= def.FieldStart && absIdx < def.FieldStart + def.FieldCount;
                            }, -1)
                            : -1;
                        if (td >= 0) fRef = _stubs.FieldRefFor(_module, absIdx, td);
                    }
                    else
                    {
                        fRef = _mem.ResolveFieldRefDescriptor(fu.Index);
                    }
                    if (fRef is not null)
                    {
                        ctx.IL.Add(CilOpCodes.Ldtoken, fRef);
                        continue;
                    }
                }
                if (pk == ValueKind.R4 && arg1 is ConstExpr cFloatBits && cFloatBits.Value != 0)
                    arg1 = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cFloatBits.Value)), true);
                Expr.EmitAs(ctx, arg1, pt);
            }

            if (collapsingCtor is not null)
            {
                var ctorTarget = DelegateCtorFor(collapsingCtor, target) ?? target;
                if (collapsingCtor.Type is GenericInstanceTypeSignature pgi
                    && (ctorTarget.DeclaringType is not TypeSpecification { Signature: var cts } || !SignatureComparer.Default.Equals(cts, pgi)))
                {
                    ctorTarget = new MemberReference(new TypeSpecification(pgi), ctorTarget.Name, ctorTarget.Signature as MethodSignature);
                }
                ctx.IL.Add(CilOpCodes.Newobj, ctorTarget);
                ClobberVolatiles();
                var obj = NewLocal(collapsingCtor.Type);
                ctx.IL.Add(CilOpCodes.Stloc, obj);
                var rep = new LocalExpr(obj);
                ReplaceExprEverywhere(collapsingCtor, rep);
                return true;
            }

            ctx.IL.Add(!shape.IsStatic && !shape.DeclaringIsValueType && target.Name != ".ctor" ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
            ClobberVolatiles();

            var rk = Expr.KindOf(shape.ReturnType);
            if (rk == ValueKind.Void) return true;
            if (shape.HasReturnBuffer && retPtr is AddressExpr { Target: LocalExpr sretLocal }
                && SignatureComparer.Default.Equals(sretLocal.Local.VariableType, shape.ReturnType))
            {
                ctx.IL.Add(CilOpCodes.Stloc, sretLocal.Local);
                _regs["r0"] = new AddressExpr(new LocalExpr(sretLocal.Local));
                return true;
            }
            if (shape.HasReturnBuffer && retPtr is StackAddrPlaceholder rsp)
            {
                var local = NewLocal(shape.ReturnType);
                ctx.IL.Add(CilOpCodes.Stloc, local);
                var td = _mem.TypeDefOf(shape.ReturnType);
                if (td >= 0)
                {
                    var le = new LocalExpr(local);
                    foreach (var fl in _mem.FieldsOf(td).Where(f => !f.IsStatic))
                        if (_mem.StructField(le, td, fl.Offset) is { } sf) _slots[rsp.Key + fl.Offset] = sf;
                }
                _regs["r0"] = new AddressExpr(new LocalExpr(local));
                return true;
            }
            var res = NewLocal(shape.ReturnType);
            ctx.IL.Add(CilOpCodes.Stloc, res);
            var resExpr = new LocalExpr(res);
            if (rk == ValueKind.I8)
            {
                _regs["r0"] = new Half64Expr(resExpr, false);
                _regs["r1"] = new Half64Expr(resExpr, true);
            }
            else if (rk == ValueKind.R8)
            {
                _regs["r0"] = new DoubleToHalfExpr(resExpr, false);
                _regs["r1"] = new DoubleToHalfExpr(resExpr, true);
                _regs["d0"] = resExpr;
            }
            else
            {
                _regs["r0"] = resExpr;
                if (rk == ValueKind.R4) _regs["s0"] = resExpr;
            }
            return true;
        }

        private Expr Combine64Pair(Expr lo, Expr hi)
        {
            if (lo is Half64Expr { Source: var s0, IsHigh: false } && hi is Half64Expr { Source: var s1, IsHigh: true } && ReferenceEquals(s0, s1))
                return s0;
            if (lo is ConstExpr lc && hi is ConstExpr hc)
                return new ConstExpr(unchecked((long)(((ulong)(uint)hc.Value << 32) | (uint)lc.Value)), ValueKind.I8);
            return new Pair64Expr(lo, hi);
        }

        private Expr CombineDoublePair(Expr lo, Expr hi)
        {
            if (lo is DoubleToHalfExpr { Source: var s0, IsHigh: false } && hi is DoubleToHalfExpr { Source: var s1, IsHigh: true } && ReferenceEquals(s0, s1))
                return s0;
            if (lo is ConstExpr lc && hi is ConstExpr hc)
            {
                var bits = unchecked((long)(((ulong)(uint)hc.Value << 32) | (uint)lc.Value));
                return new FloatExpr(BitConverter.Int64BitsToDouble(bits), false);
            }
            return new PairToDoubleExpr(lo, hi);
        }

        private void EmitReturn(EmitContext ctx)
        {
            var ret = _shape.ReturnType;
            var k = Expr.KindOf(ret);
            if (k == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
            if (_shape.HasReturnBuffer && _retBuf is not null) { ctx.IL.Add(CilOpCodes.Ldloc, _retBuf); ctx.IL.Add(CilOpCodes.Ret); return; }
            if (k == ValueKind.I8)
            {
                Expr.EmitAs(ctx, Combine64Pair(ReadReg("r0"), ReadReg("r1")), ret);
                ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            if (k == ValueKind.R8)
            {
                var dRet = _regs.TryGetValue("d0", out var d0) && d0.Kind == ValueKind.R8 ? d0 : CombineDoublePair(ReadReg("r0"), ReadReg("r1"));
                Expr.EmitAs(ctx, dRet, ret);
                ctx.IL.Add(CilOpCodes.Ret);
                return;
            }
            var retExpr = ReadReg(MethodShape.IsFloat(ret) && _regs.ContainsKey("s0") ? "s0" : "r0");
            if (k == ValueKind.R4 && retExpr is ConstExpr cr && cr.Value != 0)
                retExpr = new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)cr.Value)), true);
            Expr.EmitAs(ctx, retExpr, ret);
            ctx.IL.Add(CilOpCodes.Ret);
        }

        public void EmitDefaultReturn(EmitContext ctx)
        {
            var k = Expr.KindOf(_shape.ReturnType);
            if (k == ValueKind.I8) ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
            else if (k == ValueKind.R4) ctx.IL.Add(CilOpCodes.Ldc_R4, 0f);
            else if (k == ValueKind.R8) ctx.IL.Add(CilOpCodes.Ldc_R8, 0d);
            else if (k == ValueKind.Ref) ctx.IL.Add(CilOpCodes.Ldnull);
            else if (k != ValueKind.Void) ctx.IL.Add(CilOpCodes.Ldc_I4_0);
            ctx.IL.Add(CilOpCodes.Ret);
        }

    }
}
