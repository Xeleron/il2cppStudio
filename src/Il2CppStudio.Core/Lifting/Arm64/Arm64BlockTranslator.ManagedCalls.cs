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
    private bool EmitManagedCall(EmitContext ctx, int methodIndex, int specIndex, Expr? explicitThis,
        IReadOnlyList<TypeSignature>? classArgsOverride = null)
    {
        if (methodIndex < 0 && specIndex >= 0 && specIndex < _sym.Registration.MethodSpecs.Count)
            methodIndex = _sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
        if ((uint)methodIndex >= (uint)_sym.Metadata.Methods.Length) return false;

        var baseShape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex, forCallSite: true, classArgsOverride: classArgsOverride);
        // Exact instantiation proof: the hidden method-info argument, at
        // its AAPCS64 layout position (register or stack slot), carries
        // the MethodRef usage for this method definition.
        var baseLayout = Arm64NamedCall.Layout(!baseShape.IsStatic,
            baseShape.Parameters.Select(p => ArgShapeOf(p)).ToList());
        var miAlloc = baseLayout[^1];
        var miValue = miAlloc.Place switch
        {
            Arm64NamedCall.ArgPlace.XReg => GetRegRaw(miAlloc.Index),
            Arm64NamedCall.ArgPlace.Stack => LoadStackSlot(miAlloc.Index - _spDelta, 8, false),
            _ => null,
        };
        if (miValue is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef } mu }
            && (uint)mu.Index < (uint)_sym.Registration.MethodSpecs.Count && _sym.Registration.MethodSpecs[mu.Index].MethodDefinitionIndex == methodIndex)
            specIndex = mu.Index;

        var target = _stubs.MethodRefFor(_module, methodIndex, specIndex);
        if (target is null) return false;
        var shape = MethodShape.Create(_sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex, forCallSite: true, classArgsOverride: classArgsOverride);

        Expr? thisVal = null;
        if (!shape.IsStatic)
        {
            var regThis = GetRegRaw(0);
            thisVal = explicitThis ?? regThis;
            if (!shape.DeclaringIsValueType && explicitThis is null && !_shape.IsStatic && thisVal is not ConstExpr { Value: 0 })
            {
                var curDeclTd = _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType;
                var calleeDeclTd = _sym.Metadata.Methods[methodIndex].DeclaringType;
                if (calleeDeclTd == curDeclTd || _mem.IsStrictDerivedFrom(curDeclTd, calleeDeclTd))
                {
                    var incompatible = thisVal is NativeExpr || thisVal.Kind != ValueKind.Ref
                        || (thisVal.Type is not null && _mem.TypeDefOf(thisVal.Type) is >= 0 and var actTd
                            && actTd != calleeDeclTd && !_mem.IsStrictDerivedFrom(actTd, calleeDeclTd) && !_mem.IsStrictDerivedFrom(calleeDeclTd, actTd));
                    if (incompatible)
                        thisVal = new ArgExpr(_method.Parameters.ThisParameter!, _method.DeclaringType!.ToTypeSignature(false));
                }
            }
        }
        CallEmitter.RebindReceiverGeneric(ref target, ref shape, thisVal, _sym.Metadata, _sym.Registration, _stubs, _mem, _module, methodIndex, specIndex);
        if (thisVal is NewObjExpr { IsMaterialized: false } inlined && _sym.Metadata.GetString(_sym.Metadata.Methods[methodIndex].NameIndex) == ".ctor"
            && DelegateCtorFor(inlined, target) is null
            && inlined.Definition is not null && _stubs.GetMethodDef(methodIndex)?.DeclaringType != inlined.Definition)
        {
            // Derived constructor inlined: materialize the uninitialized allocation, then run the
            // base constructor with its real arguments instead of dropping the call.
            var inlinedLocal = inlined.Materialize(ctx);
            inlinedLocal.Emit(ctx);
            var inlinedLayout = Arm64NamedCall.Layout(!shape.IsStatic, shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            for (var i = 0; i < shape.Parameters.Count; i++) EmitCallParam(ctx, shape.Parameters[i], inlinedLayout[(shape.IsStatic ? 0 : 1) + i]);
            ctx.IL.Add(CilOpCodes.Call, target);
            ClobberVolatiles();
            foreach (var k in _regs.Where(e => ReferenceEquals(e.Value, inlined)).Select(e => e.Key).ToList()) _regs[k] = inlinedLocal;
            return true;
        }
        if (thisVal is NewObjExpr { IsMaterialized: false } pending && _sym.Metadata.GetString(_sym.Metadata.Methods[methodIndex].NameIndex) == ".ctor")
        {
            var pendingLayout = Arm64NamedCall.Layout(!shape.IsStatic, shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            for (var i = 0; i < shape.Parameters.Count; i++) EmitCallParam(ctx, shape.Parameters[i], pendingLayout[(shape.IsStatic ? 0 : 1) + i]);
            ctx.IL.Add(CilOpCodes.Newobj, DelegateCtorFor(pending, target) ?? target);
            ClobberVolatiles();
            var obj = NewLocal(pending.Type);
            ctx.IL.Add(CilOpCodes.Stloc, obj);
            var localExpr = new LocalExpr(obj);
            foreach (var k in _regs.Where(e => ReferenceEquals(e.Value, pending)).Select(e => e.Key).ToList()) _regs[k] = localExpr;
            return true;
        }

        if (thisVal is not null)
        {
            var baseTarget = target is MethodSpecification ms ? ms.Method : target;
            var declSig = baseTarget is MemberReference { Parent: TypeSpecification { Signature: { } ts } }
                ? ts
                : _stubs.TypeRefFor(_module, _sym.Metadata.Methods[methodIndex].DeclaringType)?.ToTypeSignature(shape.DeclaringIsValueType);
            if (shape.DeclaringIsValueType)
            {
                var rawTarget = thisVal is AddressExpr ae ? ae.Target : thisVal;
                var rawType = rawTarget.Type is ByReferenceTypeSignature br ? br.BaseType : rawTarget.Type;
                if (thisVal is StackAddrPlaceholder thisSp && declSig is not null)
                {
                    var spLoc = BindStackStruct(ctx, thisSp.Key, declSig);
                    ctx.IL.Add(CilOpCodes.Ldloca, spLoc);
                }
                else if (declSig is not null && rawType is not null && !SignatureComparer.Default.Equals(rawType, declSig))
                {
                    if (_mem.TypeDefOf(rawType) is >= 0 and var srcTd && _mem.StructField(rawTarget, srcTd, 0) is { } f0
                        && f0.Type is not null && SignatureComparer.Default.Equals(f0.Type, declSig))
                    {
                        new AddressExpr(f0).Emit(ctx);
                    }
                    else if (thisVal is not MarkerExpr)
                    {
                        Expr.EmitAs(ctx, rawTarget, declSig);
                        var tmp = NewLocal(declSig);
                        ctx.IL.Add(CilOpCodes.Stloc, tmp);
                        ctx.IL.Add(CilOpCodes.Ldloca, tmp);
                    }
                    else thisVal.Emit(ctx);
                }
                else if (thisVal is AddressExpr || thisVal.Type is ByReferenceTypeSignature) thisVal.Emit(ctx);
                else if (thisVal is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr) new AddressExpr(thisVal).Emit(ctx);
                else if (declSig is not null && thisVal is not MarkerExpr)
                {
                    Expr.EmitAs(ctx, thisVal, declSig);
                    var tmp = NewLocal(declSig);
                    ctx.IL.Add(CilOpCodes.Stloc, tmp);
                    ctx.IL.Add(CilOpCodes.Ldloca, tmp);
                }
                else new AddressExpr(thisVal).Emit(ctx);
            }
            else if (declSig is not null && declSig.FullName is "System.Enum" or "System.Object" or "System.ValueType"
                && thisVal is StackAddrPlaceholder boxSp
                && _slots.TryGetValue(boxSp.Key, out var kSlot)
                && kSlot is MarkerExpr { Marker: MarkerKind.Klass or MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } eu }
                && _slots.TryGetValue(boxSp.Key + 16, out var enumVal)
                && _stubs.ToSig(_module, eu.Index) is { IsValueType: true } enumSig)
            {
                Expr.EmitAs(ctx, enumVal, enumSig);
                ctx.IL.Add(CilOpCodes.Box, enumSig.ToTypeDefOrRef());
            }
            else if (thisVal is ConstExpr { Value: 0 }) ctx.IL.Add(CilOpCodes.Ldnull);
            else if (declSig is not null)
            {
                Expr.EmitAs(ctx, thisVal, declSig);
                if (thisVal.Kind == ValueKind.Ref && Expr.KindOf(declSig) == ValueKind.Ref && thisVal.Type is not null)
                {
                    var declTd = _mem.TypeDefOf(declSig);
                    var actualTd = _mem.TypeDefOf(thisVal.Type);
                    if (declTd >= 0 && actualTd >= 0 && declTd != actualTd && !_mem.IsStrictDerivedFrom(actualTd, declTd)
                        && (_mem.IsStrictDerivedFrom(declTd, actualTd)
                            || ((uint)declTd < (uint)_sym.Metadata.TypeDefinitions.Length && !_sym.Metadata.TypeDefinitions[declTd].IsInterface)))
                        ctx.IL.Add(CilOpCodes.Castclass, declSig.ToTypeDefOrRef());
                }
            }
            else thisVal.Emit(ctx);
        }
        var x8BeforeCall = _regs.GetValueOrDefault(8);
        var callLayout = Arm64NamedCall.Layout(!shape.IsStatic, shape.Parameters.Select(p => ArgShapeOf(p)).ToList());
            for (var i = 0; i < shape.Parameters.Count; i++) EmitCallParam(ctx, shape.Parameters[i], callLayout[(shape.IsStatic ? 0 : 1) + i]);

        var curTd = (uint)_shape.MethodIndex < (uint)_sym.Metadata.Methods.Length
            ? _sym.Metadata.Methods[_shape.MethodIndex].DeclaringType : -1;
        var declTdCall = _sym.Metadata.Methods[methodIndex].DeclaringType;
        var isBaseCall = explicitThis is null
            && thisVal is ArgExpr { Parameter.Index: -1 }
            && !shape.IsStatic && !shape.DeclaringIsValueType
            && curTd >= 0 && declTdCall != curTd
            && (_sym.Metadata.Methods[methodIndex].Flags & 0x0040) != 0
            && _mem.IsStrictDerivedFrom(curTd, declTdCall);
        ctx.IL.Add(!shape.IsStatic && !shape.DeclaringIsValueType && !isBaseCall ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
        ClobberVolatiles();

        var rk = Expr.KindOf(shape.ReturnType);
        if (rk == ValueKind.Void) return true;
        var res = NewLocal(shape.ReturnType);
        ctx.IL.Add(CilOpCodes.Stloc, res);
        var resExpr = new LocalExpr(res);
        if (IsHfa(shape.ReturnType, out var rCount, out _))
        {
            var td = _mem.TypeDefOf(shape.ReturnType);
            for (var c = 0; c < rCount; c++)
                _regs[32 + c] = (td >= 0 ? _mem.StructField(resExpr, td, c * 4) : null) ?? new StructChunkExpr(resExpr, c * 4, 4);
            return true;
        }
        if (rk == ValueKind.Struct && !IsHfa(shape.ReturnType, out _, out _))
        {
            var vsize = _mem.ValueSize(shape.ReturnType);
            if (shape.HasReturnBuffer || vsize > 16)
            {
                var trackedSize = Math.Max(vsize, 16);
                if (x8BeforeCall is StackAddrPlaceholder retSp)
                {
                    ClearSlotRange(retSp.Key, trackedSize);
                    _stackStructs[retSp.Key] = (res, shape.ReturnType, trackedSize);
                }
                _regs[0] = new AddressExpr(resExpr);
                return true;
            }
            if (vsize is > 8 and <= 16 && _mem.TypeDefOf(shape.ReturnType) is >= 0 and var sTd)
            {
                _regs[0] = _mem.StructField(resExpr, sTd, 0) ?? resExpr;
                if (_mem.StructField(resExpr, sTd, 8) is { } f8) _regs[1] = f8;
                return true;
            }
        }
        _regs[MethodShape.IsFloat(shape.ReturnType) ? 32 : 0] = resExpr;
        return true;
    }

    private void EmitCallParam(EmitContext ctx, TypeSignature pt, Arm64NamedCall.ArgAlloc alloc)
    {
        if (pt is ByReferenceTypeSignature br)
        {
            var e = alloc.Place == Arm64NamedCall.ArgPlace.XReg ? GetRegRaw(alloc.Index) : LoadStackSlot(alloc.Index - _spDelta, 8, false);
            if (e is StackAddrPlaceholder sp)
            {
                var loc = BindStackStruct(ctx, sp.Key, br.BaseType);
                ctx.IL.Add(CilOpCodes.Ldloca, loc);
                return;
            }
            if (e is AddressExpr || e.Type is ByReferenceTypeSignature)
            {
                e.Emit(ctx);
                return;
            }
            if (e is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
                new AddressExpr(e).Emit(ctx);
            else
                e.Emit(ctx);
            return;
        }
        if (IsHfa(pt, out var count, out var isD))
        {
            if (alloc.Place == Arm64NamedCall.ArgPlace.VReg)
            {
                var lanes = new Expr[count];
                for (var c = 0; c < count; c++) lanes[c] = GetRegRaw(32 + alloc.Index + c);
                EmitStructFromLanes(ctx, pt, lanes, isD ? 8 : 4);
                return;
            }
            Counter("arm64-call:param-stack-hfa");
            var loc = BindStackStruct(ctx, alloc.Index - _spDelta, pt);
            ctx.IL.Add(CilOpCodes.Ldloc, loc);
            return;
        }
        if (MethodShape.IsFloat(pt))
        {
            if (alloc.Place == Arm64NamedCall.ArgPlace.Stack) Counter("arm64-call:param-stack-v");
            var e = alloc.Place == Arm64NamedCall.ArgPlace.VReg
                ? GetRegRaw(32 + alloc.Index)
                : LoadStackSlot(alloc.Index - _spDelta, Expr.KindOf(pt) == ValueKind.R8 ? 8 : 4, true);
            Expr.EmitAs(ctx, e, pt);
            return;
        }
        if (alloc.Place == Arm64NamedCall.ArgPlace.Stack && Expr.KindOf(pt) == ValueKind.Struct)
        {
            Counter("arm64-call:param-stack-struct");
            var sloc = BindStackStruct(ctx, alloc.Index - _spDelta, pt);
            ctx.IL.Add(CilOpCodes.Ldloc, sloc);
            return;
        }
        if (alloc.Place == Arm64NamedCall.ArgPlace.Stack) Counter($"arm64-call:param-stack-x:kind{Expr.KindOf(pt)}");
        var x = alloc.Place == Arm64NamedCall.ArgPlace.XReg
            ? GetRegRaw(alloc.Index)
            : LoadStackSlot(alloc.Index - _spDelta, Expr.KindOf(pt) == ValueKind.I4 ? 4 : 8, false);
        if (Expr.KindOf(pt) == ValueKind.Native && x is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } u } && FunctionPointer(u) is { } fn)
        {
            ctx.IL.Add(CilOpCodes.Ldftn, fn);
            return;
        }
        if (pt.FullName == "System.RuntimeTypeHandle" && x is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu }
            && _stubs.ToSig(_module, tu.Index) is { } ts)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, ts.ToTypeDefOrRef());
            return;
        }
        if (pt.FullName == "System.RuntimeFieldHandle"
            && x is MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { Kind: MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva } fu }
            && _mem.ResolveFieldRefDescriptor(fu.Index) is { } frDesc)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, frDesc);
            return;
        }
        if (Expr.KindOf(pt) == ValueKind.Struct)
        {
            if (x is StackAddrPlaceholder valSp)
            {
                if (TryFindStackStruct(valSp.Key, out var ss, out var entry) && ss == valSp.Key && SignatureComparer.Default.Equals(entry.Type, pt))
                {
                    ctx.IL.Add(CilOpCodes.Ldloc, entry.Local);
                    return;
                }
                if (_slots.TryGetValue(valSp.Key, out var s0))
                {
                    if (s0 is StructChunkExpr { Offset: 0 } sc && sc.Source.Type is not null && SignatureComparer.Default.Equals(sc.Source.Type, pt))
                    {
                        sc.Source.Emit(ctx);
                        return;
                    }
                    if (s0.Type is not null && SignatureComparer.Default.Equals(s0.Type, pt))
                    {
                        s0.Emit(ctx);
                        return;
                    }
                }
                var tmpLoc = BindStackStruct(ctx, valSp.Key, pt);
                ctx.IL.Add(CilOpCodes.Ldloc, tmpLoc);
                return;
            }
            if (x is AddressExpr ae)
            {
                Expr.EmitAs(ctx, ae.Target, pt);
                return;
            }
            if (x.Kind is ValueKind.I4 or ValueKind.I8 && TryEmitUnpackedSmallStruct(ctx, pt, x))
                return;
        }
        Expr.EmitAs(ctx, x, pt);
        if (x.Kind == ValueKind.Ref && Expr.KindOf(pt) == ValueKind.Ref
            && x.Type is not null && _mem.IsStrictDerivedFrom(_mem.TypeDefOf(pt), _mem.TypeDefOf(x.Type)))
            ctx.IL.Add(CilOpCodes.Castclass, pt.ToTypeDefOrRef());
    }

    private void EmitStructFromLanes(EmitContext ctx, TypeSignature type, Expr[] lanes, int elemSize) =>
        PackedFloatHelpers.EmitStructFromFloatLanes(ctx, type, lanes, elemSize, _mem, NewLocal, SameValue);

    private void EmitReturn(EmitContext ctx)
    {
        var ret = _shape.ReturnType;
        if (ret is ByReferenceTypeSignature brRet)
        {
            var rv = GetRegRaw(0);
            if (rv is AddressExpr || rv.Type is ByReferenceTypeSignature) rv.Emit(ctx);
            else if (rv is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr) new AddressExpr(rv).Emit(ctx);
            else new AddressExpr(new LocalExpr(NewLocal(brRet.BaseType))).Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        var k = Expr.KindOf(ret);
        if (k == ValueKind.Void) { ctx.IL.Add(CilOpCodes.Ret); return; }
        if (IsHfa(ret, out var count, out var isD))
        {
            var lanes = Enumerable.Range(0, count).Select(i => GetRegRaw(32 + i)).ToArray();
            EmitStructFromLanes(ctx, ret, lanes, isD ? 8 : 4);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        if (_retBuf is not null && !IsHfa(ret, out _, out _) && _shape.HasReturnBuffer)
        {
            ctx.IL.Add(CilOpCodes.Ldloc, _retBuf);
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        var retVal = GetRegRaw(MethodShape.IsFloat(ret) ? 32 : 0);
        if (retVal is AddressExpr { Target: ThisStructExpr } && k is not ValueKind.Struct and not ValueKind.Native)
            retVal = new NativeExpr("this_addr", k);
        if (k == ValueKind.Struct && retVal.Kind is ValueKind.I4 or ValueKind.I8 && TryEmitUnpackedSmallStruct(ctx, ret, retVal))
        {
            ctx.IL.Add(CilOpCodes.Ret);
            return;
        }
        Expr.EmitAs(ctx, retVal, ret);
        ctx.IL.Add(CilOpCodes.Ret);
    }

    public void EmitDefaultReturn(EmitContext ctx)
    {
        var k = Expr.KindOf(_shape.ReturnType);
        switch (k)
        {
            case ValueKind.Void: break;
            case ValueKind.I4: ctx.IL.Add(CilOpCodes.Ldc_I4_0); break;
            case ValueKind.I8: ctx.IL.Add(CilOpCodes.Ldc_I8, 0L); break;
            case ValueKind.R4: ctx.IL.Add(CilOpCodes.Ldc_R4, 0f); break;
            case ValueKind.R8: ctx.IL.Add(CilOpCodes.Ldc_R8, 0d); break;
            case ValueKind.Ref: ctx.IL.Add(CilOpCodes.Ldnull); break;
            default: ctx.IL.Add(CilOpCodes.Ldloc, NewLocal(_shape.ReturnType)); break;
        }
        ctx.IL.Add(CilOpCodes.Ret);
    }

    private void EmitFourCallNativeArgs(EmitContext ctx)
    {
        for (var i = 0; i < 4; i++)
        {
            if (_regs.TryGetValue(i, out var e) && !e.IsMarker) Expr.EmitAs(ctx, e, _f.Int64);
            else ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
        }
    }

    private void ClobberVolatiles()
    {
        for (var r = 0; r <= 18; r++) _regs.Remove(r);
        for (var r = 32; r <= 39; r++) _regs.Remove(r);
        for (var r = 48; r <= 63; r++) _regs.Remove(r);
    }

    private bool IsExceptionType(TypeSignature? type)
    {
        if (type is null) return false;
        var current = _mem.TypeDefOf(type);
        var seen = new HashSet<int>();
        while ((uint)current < (uint)_sym.Metadata.TypeDefinitions.Length && seen.Add(current))
        {
            if (_stubs.GetTypeDef(current) is { FullName: "System.Exception" }) return true;
            var def = _sym.Metadata.TypeDefinitions[current];
            if (def.ParentIndex < 0 || !_sym.Registration.TryGetType(def.ParentIndex, out var parent)) break;
            current = _sym.Names.ResolveTypeDefIndex(parent);
        }
        return false;
    }

    private IMethodDescriptor? DelegateCtorFor(NewObjExpr obj, IMethodDescriptor resolved)
    {
        if (resolved.Signature is not MethodSignature { ParameterTypes.Count: 2 } sig
            || sig.ParameterTypes[0].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
            || sig.ParameterTypes[1].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I) return null;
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

    private bool IsHfa(TypeSignature type, out int count, out bool isDouble)
    {
        count = 0; isDouble = false;
        if (type is ByReferenceTypeSignature || Expr.KindOf(type) != ValueKind.Struct) return false;
        var td = _mem.TypeDefOf(type);
        if (td < 0) return false;
        var fields = _mem.FieldsOf(td).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count is 0 or > 4) return false;
        var firstKind = Expr.KindOf(_stubs.ToSig(_module, fields[0].TypeIndex));
        if (firstKind is not (ValueKind.R4 or ValueKind.R8)) return false;
        foreach (var f in fields)
            if (Expr.KindOf(_stubs.ToSig(_module, f.TypeIndex)) != firstKind) return false;
        count = fields.Count;
        isDouble = firstKind == ValueKind.R8;
        return true;
    }

}
