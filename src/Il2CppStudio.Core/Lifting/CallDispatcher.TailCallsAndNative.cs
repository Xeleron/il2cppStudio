using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class CallDispatcher
{
    private bool TryEmitInterfaceTailCall(EmitContext ctx, int arity)
    {
        if (!TryConstSlot(ArgumentLocations.ReadHelperArg(regs, 0), out var slot)
            || ArgumentLocations.ReadHelperArg(regs, 1) is not MarkerExpr { Marker: MarkerKind.TypeInfo } iface
            || (uint)iface.Index >= (uint)sym.Metadata.TypeDefinitions.Length
            || (sym.Metadata.TypeDefinitions[iface.Index].Flags & (uint)System.Reflection.TypeAttributes.Interface) == 0)
            return false;

        var receiver = ArgumentLocations.ReadHelperArg(regs, 2);
        if (receiver.Kind != ValueKind.Ref || receiver is NativeExpr
            || VTableResolver.Resolve(sym.Metadata, iface.Index, (int)slot, sym.Registration, sym.Names) is not
                { MethodIndex: >= 0 and var methodIndex, SpecIndex: < 0 })
            return false;
        var method = sym.Metadata.Methods[methodIndex];
        if (method.DeclaringType != iface.Index || method.GenericContainerIndex >= 0 || method.ParameterCount != arity)
            return false;
        var interfaceType = iface.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } usage
            ? emitter.Stubs.ToSig(emitter.Module, usage.Index) as GenericInstanceTypeSignature
            : null;
        if (sym.Metadata.TypeDefinitions[iface.Index].GenericContainerIndex >= 0
            && (interfaceType is null || emitter.Mem.TypeDefOf(interfaceType) != iface.Index
                || interfaceType.TypeArguments.Any(t => t is GenericParameterSignature)))
            return false;

        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1, classArgsOverride: interfaceType?.TypeArguments.ToArray());
        if (shape.IsStatic || shape.HasReturnBuffer || shape.ReturnType is ByReferenceTypeSignature or GenericParameterSignature)
            return false;
        if (arity == 0) return emitter.Emit(ctx, methodIndex, -1, receiver, interfaceType, null);

        if (arity == 2)
        {
            if (shape.ReturnType.ElementType != ElementType.Void
                || shape.Parameters[1].ElementType != ElementType.Boolean
                || shape.Parameters[0] is ByReferenceTypeSignature || ContainsGenericParameter(shape.Parameters[0])
                || Expr.KindOf(shape.Parameters[0]) is not (ValueKind.Ref or ValueKind.I4 or ValueKind.I8)
                || !ArgumentLocations.TryReadHelperArg(regs, 3, out var first)
                // An argument that arrives typed System.Object (its refinement was lost at a
                // join) still binds: the emitter's conversion to the parameter type restores
                // the cast the source access had, and a well-typed original call guarantees
                // the value satisfies it on every path reaching the call.
                || !(SignatureComparer.Default.Equals(first.Type, shape.Parameters[0])
                    || (first.Type?.ElementType == ElementType.Object && Expr.KindOf(shape.Parameters[0]) == ValueKind.Ref)))
                return false;

            var second = regs.GetSlot(regs.SlotKey(4 * sizeof(long)));
            if (second is not ConstExpr { Value: 0 or 1, FromFloatBits: false }
                && second?.Type?.ElementType != ElementType.Boolean)
                return false;
            // Iterator bodies lift without home-slot carry-over, so only a constant second
            // argument (whose proof does not depend on slot state at a join) is trusted there.
            if (IsIteratorMoveNext && (second is not ConstExpr { Value: 0 or 1, FromFloatBits: false }
                || first is MarkerExpr or NativeExpr || receiver is MarkerExpr))
                return false;

            var dispatchType = (TypeSignature?)interfaceType ?? emitter.Stubs.TypeRefFor(emitter.Module, iface.Index)?.ToTypeSignature(false);
            if (dispatchType is null || receiver.Type is not { } receiverType) return false;
            if (!SignatureComparer.Default.Equals(receiverType, dispatchType))
            {
                if (!InterfaceInvokePair.HasRegisteredSlot(sym, emitter, receiverType, dispatchType, (int)slot)) return false;
                receiver = new InterfaceCastExpr(receiver, dispatchType);
            }
            return emitter.Emit(ctx, methodIndex, -1, receiver, interfaceType, [first, second!]);
        }

        if (shape.ReturnType.ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Void
            || shape.Parameters[0] is ByReferenceTypeSignature or GenericParameterSignature
            || !ArgumentLocations.TryReadHelperArg(regs, 3, out var value) || value is MarkerExpr or NativeExpr)
            return false;
        var kind = Expr.KindOf(shape.Parameters[0]);
        var matchesArgument = kind switch
        {
            ValueKind.Ref => value.Kind == ValueKind.Ref || value is ConstExpr { Value: 0 },
            ValueKind.I4 or ValueKind.I8 => value.Kind is ValueKind.I4 or ValueKind.I8,
            _ => false,
        };
        return matchesArgument && emitter.Emit(ctx, methodIndex, -1, receiver, interfaceType, [value]);
    }

    internal static bool TryReadCachedInternalCallMarker(Expr? target, ReadOnlySpan<Il2CppMethodDefinition> methods,
        int currentMethodIndex, out int methodIndex)
    {
        methodIndex = -1;
        if (target is not MarkerExpr
            {
                Marker: MarkerKind.MethodPointer,
                Base: null,
                Usage: { Kind: Registration.MetadataUsageKind.MethodDef, Index: var index }
            })
            return false;
        if ((uint)index >= (uint)methods.Length || index == currentMethodIndex
            || !InternalCallSignatures.IsInternalCall(methods[index]) || methods[index].GenericContainerIndex >= 0)
            return false;
        methodIndex = index;
        return true;
    }

    private bool TryEmitCachedInternalCall(EmitContext ctx, Expr target)
    {
        if (!TryReadCachedInternalCallMarker(target, sym.Metadata.Methods, CurrentMethodIndex, out var methodIndex))
            return false;
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1);
        if (ContainsGenericParameter(shape.ReturnType) || shape.Parameters.Any(ContainsGenericParameter))
            return false;
        if (!emitter.Emit(ctx, methodIndex, -1, null)) return false;
        Elided++;
        return true;
    }

    internal bool TryEmitInternalCallTail(EmitContext ctx, in Instruction ins, TypeSignature returnType)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || ins.Op0Kind != OpKind.Register) return false;
        if (!TryReadCachedInternalCallMarker(regs.Get(ins.Op0Register), sym.Metadata.Methods, CurrentMethodIndex, out var methodIndex))
            return false;
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1);
        if (ContainsGenericParameter(shape.ReturnType) || shape.Parameters.Any(ContainsGenericParameter)
            || !SignatureComparer.Default.Equals(shape.ReturnType, returnType))
            return false;
        if (!emitter.Emit(ctx, methodIndex, -1, null)) return false;
        Elided++;
        return true;
    }

    /// <summary>An inlined P/Invoke stub whose native call is a tail jump (<c>jmp rax</c> /
    /// <c>jmp qword [rip+CELL]</c> in the epilogue) instead of a call: the recovered declaration at this
    /// address is the call the source had, provided the wrapper returns what the declaration returns.</summary>
    internal bool TryEmitInlinedPInvokeTail(EmitContext ctx, in Instruction ins, TypeSignature returnType)
    {
        if (InlinedImport?.Invoke(ins.IP) is not (>= 0 and var importMethod)) return false;
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            importMethod, -1);
        if (!CanForwardPInvokeResult(shape.ReturnType, returnType)) return false;
        if (!emitter.Emit(ctx, importMethod, -1, null)) return false;
        Elided++;
        return true;
    }

    internal static bool CanForwardPInvokeResult(TypeSignature importType, TypeSignature wrapperType) =>
        SignatureComparer.Default.Equals(importType, wrapperType)
        || IsSameWidthIntegral(importType, wrapperType)
        || HasCompatibleEnumBackingType(wrapperType, importType);

    private static bool IsSameWidthIntegral(TypeSignature left, TypeSignature right) =>
        left is CorLibTypeSignature a && right is CorLibTypeSignature b
        && a.ElementType switch
        {
            ElementType.I4 or ElementType.U4 => b.ElementType is ElementType.I4 or ElementType.U4,
            ElementType.I8 or ElementType.U8 => b.ElementType is ElementType.I8 or ElementType.U8,
            _ => false,
        };

    private static bool HasExactEnumBackingType(TypeSignature enumType, TypeSignature primitive) =>
        primitive is CorLibTypeSignature { ElementType: ElementType.I4 or ElementType.U4 or ElementType.I8 or ElementType.U8 }
        && enumType is TypeDefOrRefSignature { Type: TypeDefinition { IsEnum: true } definition }
        && definition.Fields.FirstOrDefault(field => !field.IsStatic && field.Name == "value__")?.Signature?.FieldType is { } backing
        && SignatureComparer.Default.Equals(primitive, backing);

    private static bool HasCompatibleEnumBackingType(TypeSignature enumType, TypeSignature primitive) =>
        primitive is CorLibTypeSignature
        && enumType is TypeDefOrRefSignature { Type: TypeDefinition { IsEnum: true } definition }
        && definition.Fields.FirstOrDefault(field => !field.IsStatic && field.Name == "value__")?.Signature?.FieldType is { } backing
        && IsSameWidthIntegral(primitive, backing);

    /// <summary>Records the unresolved call and preserves its observed return class.</summary>
    private void EmitNative(EmitContext ctx, string name, ValueKind? tailFloatKind, ulong? internalCallNameAddress = null,
        AsmResolver.DotNet.Signatures.TypeSignature? typedResult = null)
    {
        ctx.IL.Add(CilOpCodes.Ldstr, name);
        for (var i = 0; i < 4; i++)
        {
            if (internalCallNameAddress is { } address)
            {
                ctx.IL.Add(CilOpCodes.Ldc_I8, i == 0 ? unchecked((long)address) : 0L);
                continue;
            }
            if (!ArgumentLocations.TryReadHelperArg(regs, i, out var e))
            {
                ctx.IL.Add(CilOpCodes.Ldc_I8, 0L);
                continue;
            }
            // A marker is a runtime metadata token (TypeInfo / MethodInfo / vtable entry …), not a value: pass its name
            // through Asm so the token stays visible instead of collapsing into a `0L` that reads like a real zero.
            if (e is MarkerExpr marker)
            {
                ctx.IL.Add(CilOpCodes.Ldstr, marker.Describe());
                ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Asm);
                continue;
            }
            // A ref-like or by-ref struct argument reaches the register as its address (Win64 hidden
            // pointer); it can never be boxed into the object parameter of Reinterpret<long>.
            // Register values may arrive wrapped (conversions, addresses): peel to the lvalue.
            var nativeArg = e;
            while (nativeArg is ConvExpr conv) nativeArg = conv.Operand;
            // A by-ref parameter or local of a struct type already holds the native
            // address in the register (ldarg/ldloc of the managed reference): emit it
            // directly as the i8 slot. It can never be boxed for Reinterpret<long>.
            // A by-ref native-integer (IntPtr&) is NOT covered: boxing it is legal C#,
            // and the plain ldarg+conv.i8 form loses the conversion in the decompiler.
            if (e is ArgExpr or LocalExpr && e.Type is ByReferenceTypeSignature byRefArg
                && (byRefArg.BaseType is TypeSignature bt && Expr.KindOf(bt) == ValueKind.Struct))
            {
                e.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Conv_I8);
                continue;
            }
            // A by-ref parameter or local of a native-integer type (IntPtr&) reaches the
            // register as its value bits: box + reinterpret is legal C# and keeps the
            // conversion visible. The plain ldarg+conv.i8 form is folded away downstream.
            if (e is ArgExpr or LocalExpr && e.Type is ByReferenceTypeSignature byRefNative
                && byRefNative.BaseType is TypeSignature nativeBase
                && Expr.KindOf(nativeBase) == ValueKind.Native)
            {
                e.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Box, nativeBase.ToTypeDefOrRef());
                var f2 = ctx.Module.CorLibTypeFactory;
                ctx.IL.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret,
                    new GenericInstanceMethodSignature([f2.Int64])));
                continue;
            }
            if (nativeArg is AddressExpr { Target: { Kind: ValueKind.Struct } addrTarget }
                && (addrTarget.Type is ByReferenceTypeSignature || emitter.Mem.IsByRefLikeType(addrTarget.Type)))
            {
                nativeArg.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Conv_I8);
                continue;
            }
            if (nativeArg.Kind == ValueKind.Struct && nativeArg is not AddressExpr
                && (nativeArg.Type is ByReferenceTypeSignature || emitter.Mem.IsByRefLikeType(nativeArg.Type)))
            {
                new AddressExpr(nativeArg).Emit(ctx);
                ctx.IL.Add(CilOpCodes.Conv_I8);
                continue;
            }
            Expr.EmitAs(ctx, e, ctx.Module.CorLibTypeFactory.Int64);
        }
        ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.CallNative);
        regs.ClobberVolatiles(CallEmitter.Volatile);
        var f = ctx.Module.CorLibTypeFactory;
        AsmResolver.DotNet.Signatures.TypeSignature resultType = tailFloatKind switch { ValueKind.R4 => f.Single, ValueKind.R8 => f.Double, _ => f.Int64 };
        if (tailFloatKind is not null)
        {
            ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(f.Int64));
            ctx.IL.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret, new GenericInstanceMethodSignature([resultType])));
        }
        if (typedResult is not null && tailFloatKind is null)
        {
            // Role identity proves the result type even though the call stays visible residue:
            // reinterpret the native result into a typed local so downstream access resolves.
            ctx.IL.Add(CilOpCodes.Box, Expr.TypeToken(f.Int64));
            ctx.IL.Add(CilOpCodes.Call, new MethodSpecification(ctx.Intrinsics.Reinterpret,
                new GenericInstanceMethodSignature([typedResult])));
            resultType = typedResult;
        }
        var result = regs.NewLocal(resultType);
        ctx.IL.Add(CilOpCodes.Stloc, result);
        var resultRegister = tailFloatKind is null ? Register.RAX : ArgumentLocations.Abi == NativeAbi.Win32 ? Register.ST0 : Register.XMM0;
        regs.Set(resultRegister, new LocalExpr(result));
    }

    private void Report(string code, string message, ulong ip,
        string? reasonCode = null, string? missingProof = null, ulong targetVa = 0)
    {
        Unresolved++;
        UnresolvedSites.Add(new UnresolvedSite(ip, code, message, reasonCode, missingProof, targetVa));
        sink.Report(DiagnosticSeverity.Debug, DiagnosticCategory.Lifting, code, message, loc(ip));
    }

}
