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
    internal int TryEmitInterfaceInvokePair(EmitContext ctx, BlockGraph graph, NativeBlock block, int index)
    {
        var call = graph.Instructions[index];
        if (IsIteratorMoveNext || ArgumentLocations.Abi != NativeAbi.Win64
            || call is not { FlowControl: FlowControl.Call, Op0Kind: OpKind.NearBranch64 }
            || helperMap?.IsInterfaceInvokeDataLookup(call.NearBranchTarget) != true)
            return -1;

        var receiver = regs.Get(Register.RCX);
        if (receiver is not (ArgExpr or LocalExpr) || receiver is not { Kind: ValueKind.Ref, Type: { } receiverType }
            || regs.Get(Register.RDX) is not MarkerExpr { Marker: MarkerKind.TypeInfo, Index: var iface } marker
            || regs.Get(Register.R8) is not ConstExpr { Value: >= 0 and <= ushort.MaxValue and var slot }
            || (uint)iface >= (uint)sym.Metadata.TypeDefinitions.Length)
            return -1;

        var definition = sym.Metadata.TypeDefinitions[iface];
        if ((definition.Flags & (uint)System.Reflection.TypeAttributes.Interface) == 0
            || VTableResolver.Resolve(sym.Metadata, iface, (int)slot, sym.Registration, sym.Names) is not
                { MethodIndex: >= 0 and var methodIndex, SpecIndex: < 0 })
            return -1;

        var method = sym.Metadata.Methods[methodIndex];
        if (method.DeclaringType != iface || method.GenericContainerIndex >= 0
            || IsIteratorMoveNext && method.ParameterCount > 2
            || emitter.Stubs.GetMethodDef(methodIndex) is not { IsPublic: true, IsVirtual: true, IsStatic: false })
            return -1;

        var interfaceType = marker.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } usage
            ? emitter.Stubs.ToSig(emitter.Module, usage.Index) as GenericInstanceTypeSignature
            : null;
        var comparer = SignatureComparer.Default;
        if (definition.GenericContainerIndex >= 0
            && (interfaceType is null || ContainsGenericParameter(interfaceType) || emitter.Mem.TypeDefOf(interfaceType) != iface))
            return -1;
        var dispatchType = (TypeSignature?)interfaceType ?? emitter.Stubs.TypeRefFor(emitter.Module, iface)?.ToTypeSignature(false);
        if (dispatchType is null) return -1;
        var castReceiver = !comparer.Equals(receiverType, dispatchType);
        if (castReceiver && !InterfaceInvokePair.HasRegisteredSlot(sym, emitter, receiverType, dispatchType, (int)slot))
            return -1;

        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1, classArgsOverride: interfaceType?.TypeArguments.ToArray());
        if (shape.ReturnType is ByReferenceTypeSignature || ContainsGenericParameter(shape.ReturnType)
            || !shape.HasReturnBuffer && Expr.KindOf(shape.ReturnType) is not (ValueKind.Void or ValueKind.Ref or ValueKind.I4 or ValueKind.I8))
            return -1;

        Span<InterfaceInvokePair.ArgumentSource> sources = stackalloc InterfaceInvokePair.ArgumentSource[method.ParameterCount + 1];
        var parameterIsFloat = shape.Parameters
            .Select(parameter => parameter is not ByReferenceTypeSignature && MethodShape.IsFloat(parameter)).ToArray();
        var indirect = InterfaceInvokePair.FindCall(graph.Instructions, graph.Elided, index + 1, block.End,
            method.ParameterCount, shape.HasReturnBuffer, parameterIsFloat, sources, out var bufferAddress);
        if (indirect < 0 || !RegisterTracker.AreStructurallyEqual(receiver, regs.Get(sources[0].SavedRegister)))
            return -1;

        var returnBuffer = ResolveInterfaceReturnBuffer(bufferAddress, shape.ReturnType);
        if (shape.HasReturnBuffer && returnBuffer is null) return -1;

        var args = new Expr[shape.Parameters.Count];
        for (var pos = 0; pos < args.Length; pos++)
        {
            var parameter = shape.Parameters[pos];
            if (parameter is ByReferenceTypeSignature || ContainsGenericParameter(parameter)
                || Expr.KindOf(parameter) is not (ValueKind.Ref or ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8))
                return -1;
            var source = sources[pos + 1];
            var value = source.SavedRegister != Register.None ? regs.Get(source.SavedRegister) : null;
            var isFloatParam = Expr.KindOf(parameter) is ValueKind.R4 or ValueKind.R8;
            if (isFloatParam)
            {
                if (value is not (ArgExpr or LocalExpr or FloatExpr) || value is not FloatExpr
                    && !comparer.Equals(value?.Type, parameter))
                    value = InterfaceLiteralArgument(source, parameter);
            }
            else if (value is not (ArgExpr or LocalExpr) || !comparer.Equals(value?.Type, parameter))
                value = InterfaceLiteralArgument(source, parameter);
            if (value is null) return -1;
            args[pos] = value;
        }

        var dispatchReceiver = castReceiver ? new InterfaceCastExpr(receiver, dispatchType) : receiver;
        if (!emitter.Emit(ctx, methodIndex, -1, dispatchReceiver, interfaceType, args, returnBuffer))
            return -1;
        Elided++;
        return indirect;
    }

    private static ConstExpr? InterfaceLiteralArgument(InterfaceInvokePair.ArgumentSource source, TypeSignature parameter)
    {
        if (source.KnownBytes > 0 && parameter.ElementType == ElementType.Boolean && source.Bits <= 1
            || source.KnownBytes == 4 && parameter.ElementType is (ElementType.I4 or ElementType.U4))
            return new ConstExpr(unchecked((int)source.Bits), ValueKind.I4);
        return null;
    }

    private StackAddrPlaceholder? ResolveInterfaceReturnBuffer(InterfaceInvokePair.StackAddress? address, TypeSignature type)
    {
        if (address is not { } native || type is not TypeDefOrRefSignature { IsValueType: true } valueType) return null;
        var typeDef = emitter.Mem.TypeDefOf(type);
        if (typeDef < 0 || !SignatureComparer.Default.Equals(emitter.Stubs.TypeRefFor(emitter.Module, typeDef), valueType.Type))
            return null;

        var size = sym.Registration.GetValueTypeSize(typeDef);
        if (size <= 0) return null;
        long? key = native.Base == Register.RSP ? regs.SlotKey(native.Displacement)
            : regs.Get(native.Base) is StackAddrPlaceholder frame ? frame.Key + native.Displacement
            : null;
        if (key is not { } offset || offset < regs.SlotKey(4 * sizeof(long)) || offset > -size
            || emitter.Slots.Overlaps(offset, size))
            return null;
        return new StackAddrPlaceholder(offset);
    }

    internal int TryEmitDelegateAllocation(EmitContext ctx, BlockGraph graph, NativeBlock block, int index)
    {
        var call = graph.Instructions[index];
        if (IsIteratorMoveNext || ArgumentLocations.Abi != NativeAbi.Win64
            || call is not { FlowControl: FlowControl.Call, Op0Kind: OpKind.NearBranch64 }
            || helperMap?.IsProvenObjectAllocator(call.NearBranchTarget) != true
            || regs.Get(Register.RCX) is not NativeExpr
            || DelegateAllocationPair.Match(graph.Instructions, graph.Elided, block.Start, block.End, index,
                va => graph.BlockAt(va) is { IsTrap: true }) is not { } pair
            || !sym.TryGetUsage(pair.MethodInfo, out var usage) || usage.Kind != Registration.MetadataUsageKind.MethodDef)
            return -1;

        var constructor = ResolveThunkChain(graph.Instructions[pair.Constructor].NearBranchTarget);
        var candidates = sym.Map.CandidatesAt(constructor);
        if (candidates.Count == 0 || !candidates.All(c => CallEmitter.IsDelegateConstructor(emitter.Stubs.GetMethodDef(c.MethodIndex))))
            return -1;

        var receiver = regs.Get(pair.TargetReceiver);
        if (receiver is not (ArgExpr or LocalExpr) || receiver.Kind != ValueKind.Ref
            || emitter.Stubs.GetMethodDef(usage.Index) is not { IsStatic: false, GenericParameters.Count: 0 }
            || !ReceiverMatches(receiver, sym.Metadata.Methods[usage.Index].DeclaringType)
            || emitter.Stubs.MethodRefFor(emitter.Module, usage.Index) is not { } method)
            return -1;

        var consumerReceiver = regs.Get(pair.ConsumerReceiver);
        if (consumerReceiver.Kind != ValueKind.Ref) return -1;
        var consumers = sym.Map.CandidatesAt(ResolveThunkChain(pair.Consumer))
            .Where(c => c.MethodSpecIndex < 0
                && sym.Metadata.Methods[c.MethodIndex].ParameterCount == 1
                && ReceiverMatches(consumerReceiver, sym.Metadata.Methods[c.MethodIndex].DeclaringType))
            .DistinctBy(c => c.MethodIndex).Take(2).ToList();
        if (consumers.Count != 1) return -1;
        var consume = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            consumers[0].MethodIndex, -1);
        if (consume.IsStatic || consume.HasReturnBuffer || consume.Parameters is not [var delegateType]
            || delegateType is not (TypeDefOrRefSignature or GenericInstanceTypeSignature)
            || ContainsGenericParameter(delegateType))
            return -1;

        var invokeMethod = DelegateInvokeMethod(delegateType);
        if (invokeMethod < 0 || emitter.Stubs.GetMethodDef(candidates[0].MethodIndex)?.Signature is not { } ctorSignature)
            return -1;

        var invoke = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            invokeMethod, -1, classArgsOverride: (delegateType as GenericInstanceTypeSignature)?.TypeArguments.ToArray());
        var target = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module, usage.Index, -1);
        var comparer = SignatureComparer.Default;
        if (!comparer.Equals(invoke.ReturnType, target.ReturnType) || !invoke.Parameters.SequenceEqual(target.Parameters, comparer)
            || ContainsGenericParameter(target.ReturnType) || target.Parameters.Any(ContainsGenericParameter))
            return -1;

        receiver.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Ldftn, method);
        ctx.IL.Add(CilOpCodes.Newobj, new MemberReference(delegateType.ToTypeDefOrRef(), ".ctor", ctorSignature));
        var local = regs.NewLocal(delegateType);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        regs.ClobberVolatiles(CallEmitter.Volatile);
        regs.Set(pair.SavedDelegate, new LocalExpr(local));
        Elided++;
        return pair.Constructor;

        bool ReceiverMatches(Expr value, int declaringType)
        {
            var actual = emitter.Mem.TypeDefOf(value.Type);
            return actual == declaringType || emitter.Mem.IsStrictDerivedFrom(actual, declaringType);
        }
    }

    private int DelegateInvokeMethod(TypeSignature type)
    {
        var typeIndex = emitter.Mem.TypeDefOf(type);
        if ((uint)typeIndex >= (uint)sym.Metadata.TypeDefinitions.Length) return -1;

        var definition = sym.Metadata.TypeDefinitions[typeIndex];
        var invoke = -1;
        for (var index = definition.MethodStart; index < definition.MethodStart + definition.MethodCount; index++)
        {
            var method = sym.Metadata.Methods[index];
            if (sym.Metadata.GetString(method.NameIndex) != "Invoke"
                || emitter.Stubs.GetMethodDef(index) is not
                    { IsStatic: false, DeclaringType.BaseType.FullName: "System.MulticastDelegate" })
                continue;
            if (invoke >= 0) return -1;
            invoke = index;
        }
        return invoke;
    }

    internal bool TryEmitDelegateInvocation(EmitContext ctx, in Instruction ins, Func<Register, long, Expr?> memoryBase,
        bool resultUsed = false, TypeSignature? tailReturnType = null)
    {
        if (IsIteratorMoveNext || ArgumentLocations.Abi != NativeAbi.Win64) return false;
        bool Decline(string stage)
        {
            Diagnostics.ShapeCounters.Hit($"delegate-decline:{stage}");
            return false;
        }
        bool SameDelegateReceiver(Expr a, Expr b)
        {
            if (RegisterTracker.AreStructurallyEqual(a, b)) return true;
            if (a is LocalExpr la && regs.GetSpillOrigin(la.Local) is { } oa && RegisterTracker.AreStructurallyEqual(oa, b)) return true;
            if (b is LocalExpr lb && regs.GetSpillOrigin(lb.Local) is { } ob && RegisterTracker.AreStructurallyEqual(a, ob)) return true;
            return false;
        }
        Expr? UnwrapSpillOrigin(Expr? expr) => expr is LocalExpr le && regs.GetSpillOrigin(le.Local) is { } origin ? origin : expr;

        var target = ins.Op0Kind switch
        {
            OpKind.Register => regs.Get(ins.Op0Register),
            OpKind.Memory when !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None
                && memoryBase(ins.MemoryBase, (long)ins.MemoryDisplacement64) is { } instance =>
                emitter.Mem.Load(instance, null, 1, (long)ins.MemoryDisplacement64, sizeof(long)),
            _ => null,
        };
        // Receiver provenance: the invoke_impl field's instance is the delegate
        // receiver; RCX normally carries its method_code field. Either field of
        // the same receiver proves the pair, so a receiver arriving through a
        // field/static/array element, or RCX holding another field of the same
        // delegate, still proves dispatch. The method field check below is the
        // third leg; all three must name the same receiver.
        var invokePointer = UnwrapSpillOrigin(target) as FieldExpr;
        var methodCode = regs.Get(Register.RCX) as FieldExpr;
        Expr? receiver = null;
        if (invokePointer is not null && IsDelegateField(invokePointer, "invoke_impl"))
            receiver = invokePointer.Instance;
        else if (methodCode is not null && IsDelegateField(methodCode, "method_code"))
            receiver = methodCode.Instance;
        if (receiver is null)
        {
            if (invokePointer is not null && IsDelegateField(invokePointer, "invoke_impl")
                || methodCode is not null && IsDelegateField(methodCode, "method_code"))
                return Decline($"receiver-provenance:rcx={regs.Get(Register.RCX)?.GetType().Name ?? "null"}/{regs.Get(Register.RCX)?.Kind}:target={UnwrapSpillOrigin(target)?.GetType().Name ?? "null"}");
            return false;
        }
        if (invokePointer is null || !IsDelegateField(invokePointer, "invoke_impl")
            || !SameDelegateReceiver(invokePointer.Instance, receiver))
            return Decline($"invoke-impl:target={UnwrapSpillOrigin(target)?.GetType().Name ?? "null"}");
        if (methodCode is not null && !SameDelegateReceiver(methodCode.Instance, receiver))
            return Decline("receiver-mismatch");
        if (receiver.Kind != ValueKind.Ref || receiver.Type is not { } receiverType
            || receiver is MarkerExpr or NativeExpr or ConstExpr
            || !HasScopedDelegateArguments(receiverType))
            return Decline($"receiver-shape:instance={receiver.GetType().Name}/{receiver.Kind}"
                + $":scoped{(receiver.Type is { } scopedType && HasScopedDelegateArguments(scopedType) ? "yes" : "no")}"
                + $":generic{(receiver.Type is GenericInstanceTypeSignature ? "instance" : ContainsGenericParameter(receiver.Type) ? "open" : "closed")}");

        var methodIndex = DelegateInvokeMethod(receiverType);
        if (methodIndex < 0) return Decline("no-invoke-method");
        var generic = receiverType as GenericInstanceTypeSignature;
        var definition = sym.Metadata.Methods[methodIndex];
        var container = sym.Metadata.TypeDefinitions[definition.DeclaringType].GenericContainerIndex;
        // Positions: receiver 0, parameters 1..n, method field at n+1. Three
        // parameters put the method field in the first stack slot; four put the
        // last parameter there too. Stack slots are outgoing-call slots, so a
        // tail call (whose stack is the caller's incoming frame) declines.
        var stackArguments = definition.ParameterCount >= 3 && tailReturnType is null;
        if (definition.GenericContainerIndex >= 0 || definition.ParameterCount > 4
            || definition.ParameterCount >= 3 && !stackArguments
            || container >= 0 && (generic is null || (uint)container >= (uint)sym.Metadata.GenericContainers.Length
                || generic.TypeArguments.Count != sym.Metadata.GenericContainers[container].TypeArgc))
            return Decline($"arity:params{definition.ParameterCount}:generic{(definition.GenericContainerIndex >= 0 ? "method" : container >= 0 ? "container" : "none")}");
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1, classArgsOverride: generic?.TypeArguments.ToArray());
        var returnKind = Expr.KindOf(shape.ReturnType);
        var methodPosition = shape.FirstParameterPosition + shape.Parameters.Count;
        var methodValue = methodPosition >= 4
            ? ReadDelegateStackArgument(regs, methodPosition, sizeof(long))
            : ArgumentLocations.ReadHelperArg(regs, methodPosition);
        if ((shape.HasReturnBuffer
                && (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_DELEGATE_RETURN_BUFFER") == "1"
                    || shape.FirstParameterPosition != 2))
            || shape.ReturnType is ByReferenceTypeSignature
            || returnKind is not (ValueKind.Void or ValueKind.Ref or ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
                && !(shape.HasReturnBuffer && returnKind == ValueKind.Struct)
            || resultUsed && returnKind == ValueKind.Void
            || tailReturnType is not null && !SignatureComparer.Default.Equals(tailReturnType, shape.ReturnType)
            || shape.FirstParameterPosition != (shape.HasReturnBuffer ? 2 : 1)
            || UnwrapSpillOrigin(methodValue) is not FieldExpr methodInfo
            || !IsDelegateField(methodInfo, "method")
            || !SameDelegateReceiver(methodInfo.Instance, receiver))
        {
            var methodField = UnwrapSpillOrigin(methodValue) as FieldExpr;
            var sub = shape.HasReturnBuffer ? "return-buffer"
                : shape.ReturnType is ByReferenceTypeSignature ? "byref-return"
                : returnKind is not (ValueKind.Void or ValueKind.Ref or ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
                    && !(shape.HasReturnBuffer && returnKind == ValueKind.Struct) ? "return-kind"
                : resultUsed && returnKind == ValueKind.Void ? "void-result-used"
                : tailReturnType is not null && !SignatureComparer.Default.Equals(tailReturnType, shape.ReturnType) ? "tail-return-mismatch"
                : shape.FirstParameterPosition != (shape.HasReturnBuffer ? 2 : 1) ? $"first-pos{shape.FirstParameterPosition}"
                : methodField is null ? $"method-value-{methodValue?.GetType().Name ?? "null"}"
                : !IsDelegateField(methodField, "method") ? "method-field-name"
                : "receiver-mismatch";
            return Decline($"shape:{sub}:return={returnKind}:params{shape.Parameters.Count}");
        }

        var args = new Expr[shape.Parameters.Count];
        for (var i = 0; i < args.Length; i++)
        {
            var parameter = shape.Parameters[i];
            var paramKind = Expr.KindOf(parameter);
            if (parameter is ByReferenceTypeSignature
                || paramKind is not (ValueKind.Ref or ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8 or ValueKind.Struct))
                return Decline($"param-kind:{paramKind}:byref{(parameter is ByReferenceTypeSignature ? "yes" : "no")}");
            var position = shape.FirstParameterPosition + i;
            var value = position >= 4
                ? ReadDelegateStackArgument(regs, position, paramKind is ValueKind.I4 or ValueKind.R4 ? sizeof(int) : sizeof(long))
                : paramKind is ValueKind.R4 or ValueKind.R8
                    ? ArgumentLocations.Read(regs, position, isFloat: true)
                    : ArgumentLocations.ReadHelperArg(regs, position);
            if (value is PackedIntsExpr packed && paramKind == ValueKind.I4) value = packed.Lo;
            if (paramKind == ValueKind.Struct)
            {
                // Struct parameter: by-pointer shapes bind through the struct
                // binder at emission; packed/chunk/exact-type values forward as-is.
                // Anything else is unproven and declines.
                if (value is not (StackAddrPlaceholder or AddressExpr or StructChunkExpr
                        or PackedIntsExpr or PackedFloatsExpr)
                    && !(value?.Type is { } vt && SignatureComparer.Default.Equals(vt, parameter)))
                    return Decline($"arg-forward:value={value?.GetType().Name ?? "null"}/{value?.Kind}:param={paramKind}");
                args[i] = value!;
                continue;
            }
            if (value is null || !CanForwardDelegateArgument(value, parameter, emitter.Mem))
            {
                var paramClass = parameter is GenericParameterSignature ? "generic-param"
                    : parameter is GenericInstanceTypeSignature ? "generic-instance"
                    : parameter.ElementType == ElementType.Object ? "object"
                    : parameter.ElementType.ToString();
                var valueClass = value?.Type is null ? "untyped"
                    : value.Type is GenericParameterSignature ? "generic-param"
                    : value.Type is GenericInstanceTypeSignature ? "generic-instance"
                    : value.Type.ElementType.ToString();
                return Decline($"arg-forward:value={value?.GetType().Name ?? "null"}/{value?.Kind}/{valueClass}:param={paramKind}/{paramClass}");
            }
            args[i] = value;
        }

        return emitter.Emit(ctx, methodIndex, -1, receiver, generic, args);

        static bool IsDelegateField(FieldExpr field, string name) =>
            field.Field.Name == name && field.Field.DeclaringType?.FullName == "System.Delegate";
    }

    internal static Expr? ReadDelegateStackArgument(RegisterTracker regs, int position) =>
        ReadDelegateStackArgument(regs, position, position == 4 ? sizeof(int) : sizeof(long));

    internal static Expr? ReadDelegateStackArgument(RegisterTracker regs, int position, int width)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64 || position is not (4 or 5)) return null;
        var key = regs.SlotKey(8L * position);
        return regs.GetSlotWidth(key) == width ? regs.GetSlot(key) : null;
    }

    internal static bool CanForwardDelegateArgument(Expr value, TypeSignature parameter, MemoryResolver mem) =>
        CanForwardDelegateArgument(value, parameter)
        || value is ConstExpr { Value: 0 } && Expr.KindOf(parameter) == ValueKind.Ref
        || value.Kind == ValueKind.Ref && parameter.ElementType == ElementType.Object
        || value.Type is { } valueType && Expr.KindOf(parameter) == ValueKind.Ref
            && mem.TypeDefOf(valueType) is var valueDef and >= 0
            && mem.TypeDefOf(parameter) is var paramDef and >= 0
            && mem.IsDerivedFromOrImplements(valueDef, paramDef)
        // A scalar value whose recovered kind exactly matches a primitive
        // parameter kind forwards without a type identity: the parameter
        // declares the type, and the value's bits are already that kind
        // (string length, a conversion, a field read). Native/marker values
        // never forward this way.
        // An object-typed reference (array element, field) forwarding to a
        // class-typed delegate parameter emits a checked castclass: the
        // parameter type is the evidence for the expected runtime type.
        || Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_DELEGATE_CAST_FORWARD") != "1"
            && value.Kind == ValueKind.Ref
            && value.Type?.ElementType == ElementType.Object
            && Expr.KindOf(parameter) == ValueKind.Ref
            && parameter.ElementType == ElementType.Class
        || Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_DELEGATE_SCALAR_FORWARD") != "1"
            && value is not (NativeExpr or MarkerExpr or ConstExpr)
            && value.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
            && value.Kind == Expr.KindOf(parameter)
            && parameter.ElementType is ElementType.Boolean or ElementType.Char
                or ElementType.I1 or ElementType.U1 or ElementType.I2 or ElementType.U2
                or ElementType.I4 or ElementType.U4 or ElementType.I8 or ElementType.U8
                or ElementType.R4 or ElementType.R8;

    internal static bool CanForwardDelegateArgument(Expr value, TypeSignature parameter) =>
        SignatureComparer.Default.Equals(value.Type, parameter)
        || value.Type is { } enumType && HasExactEnumBackingType(enumType, parameter)
        || value is ConstExpr literal && (parameter.ElementType switch
        {
            ElementType.Boolean => literal.Value is 0 or 1,
            ElementType.I4 => literal.Kind == ValueKind.I4 || literal.Value is >= int.MinValue and <= int.MaxValue,
            _ => false,
        });

    private bool HasScopedDelegateArguments(TypeSignature type)
    {
        if (!ContainsGenericParameter(type)) return true;
        if (type is not GenericInstanceTypeSignature generic || emitter.Stubs.GetMethodDef(CurrentMethodIndex) is not { } caller)
            return false;
        foreach (var argument in generic.TypeArguments)
        {
            if (!ContainsGenericParameter(argument)) continue;
            if (argument is not GenericParameterSignature parameter) return false;
            var scope = parameter.ParameterType == GenericParameterType.Type ? caller.DeclaringType?.GenericParameters : caller.GenericParameters;
            if (scope is null || (uint)parameter.Index >= (uint)scope.Count
                || (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_DELEGATE_GENERIC_SCOPE") == "1"
                    && !scope[parameter.Index].HasReferenceTypeConstraint))
                return false;
        }
        return true;
    }

    internal bool TryEmitRgctxTailCall(EmitContext ctx, in Instruction ins, TypeSignature returnType)
    {
        if (IsIteratorMoveNext || ArgumentLocations.Abi != NativeAbi.Win64
            || regs.Get(ins.Op0Register) is not MarkerExpr { Marker: MarkerKind.MethodPointer,
                Base: MarkerExpr { Usage: { Kind: Registration.MetadataUsageKind.MethodRef, Index: var specIndex } } methodInfo }
            || !ReferenceEquals(regs.Get(Register.RDX), methodInfo)
            || (uint)specIndex >= (uint)sym.Registration.MethodSpecs.Count)
            return false;

        var methodIndex = sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
        if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length) return false;
        var method = sym.Metadata.Methods[methodIndex];
        var receiver = regs.Get(Register.RCX);
        if (method.ParameterCount != 0 || method.GenericContainerIndex >= 0
            || receiver is not ((ArgExpr or LocalExpr or FieldExpr) and { Type: GenericInstanceTypeSignature generic })
            || generic.IsValueType || emitter.Mem.TypeDefOf(generic) != method.DeclaringType)
            return false;

        // The target and hidden argument are the pointer and metadata from the same RGCTX entry.
        // The receiver supplies the class instantiation in the calling method's generic scope.
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, specIndex, classArgsOverride: generic.TypeArguments.ToArray());
        return !shape.IsStatic && !shape.HasReturnBuffer && SignatureComparer.Default.Equals(returnType, shape.ReturnType)
            && emitter.Emit(ctx, methodIndex, specIndex, receiver, generic, []);
    }

    /// <summary>Fuses a MethodInfo lookup consumed immediately by a delegate constructor in the same block.</summary>
    internal int TryEmitInterfaceDelegate(EmitContext ctx, BlockGraph graph, NativeBlock block, int index)
    {
        var call = graph.Instructions[index];
        if (helperMap is null || ArgumentLocations.Abi != NativeAbi.Win64
            || call.Op0Kind != OpKind.NearBranch64
            || helperMap.KindOf(call.NearBranchTarget) != Runtime.RuntimeHelperKind.InterfaceMethodInfo
            || index + 5 >= block.End)
            return -1;

        var ctorIndex = index + 5;
        var clearMethodInfo = graph.Instructions[index + 1];
        var method = graph.Instructions[index + 2];
        var target = graph.Instructions[index + 3];
        var allocation = graph.Instructions[index + 4];
        var ctorCall = graph.Instructions[ctorIndex];
        if (clearMethodInfo is not { Mnemonic: Mnemonic.Xor, Op0Kind: OpKind.Register, Op0Register: Register.R9D,
                Op1Kind: OpKind.Register, Op1Register: Register.R9D }
            || !MovesInto(method, Register.R8) || method.Op1Register != Register.RAX
            || !MovesInto(target, Register.RDX) || !IsNonvolatile(target.Op1Register)
            || !MovesInto(allocation, Register.RCX) || !IsNonvolatile(allocation.Op1Register)
            || ctorCall is not { FlowControl: FlowControl.Call, Op0Kind: OpKind.NearBranch64 }
            || Enumerable.Range(index + 1, 5).Any(graph.Elided.Contains))
            return -1;

        var receiver = regs.Get(Register.RCX);
        if (receiver is not (ArgExpr or LocalExpr) || receiver.Type is not { } receiverType
            || !RegisterTracker.AreStructurallyEqual(receiver, regs.Get(target.Op1Register))
            || regs.Get(allocation.Op1Register) is not NewObjExpr { IsMaterialized: false } pending
            || regs.Get(Register.RDX) is not ConstExpr { Value: >= 0 and <= ushort.MaxValue and var slot }
            || regs.Get(Register.R8) is not MarkerExpr { Marker: MarkerKind.TypeInfo, Index: var iface }
            || emitter.Mem.TypeDefOf(receiverType) != iface || (uint)iface >= (uint)sym.Metadata.TypeDefinitions.Length)
            return -1;

        var ifaceDef = sym.Metadata.TypeDefinitions[iface];
        if ((ifaceDef.Flags & (uint)System.Reflection.TypeAttributes.Interface) == 0
            || ifaceDef.GenericContainerIndex >= 0
            || VTableResolver.Resolve(sym.Metadata, iface, (int)slot, sym.Registration, sym.Names) is not
                { MethodIndex: var methodIndex and >= 0, SpecIndex: < 0 }
            || sym.Metadata.Methods[methodIndex].DeclaringType != iface)
            return -1;

        var constructors = sym.Map.CandidatesAt(ResolveThunkChain(ctorCall.NearBranchTarget));
        if (!constructors.Any(c => CallEmitter.IsDelegateConstructor(emitter.Stubs.GetMethodDef(c.MethodIndex)))
            || !emitter.EmitInterfaceDelegate(ctx, pending, receiver, methodIndex))
            return -1;
        Elided++;
        return ctorIndex;

        static bool MovesInto(in Instruction ins, Register destination) =>
            ins is { Mnemonic: Mnemonic.Mov, Op0Kind: OpKind.Register, Op1Kind: OpKind.Register }
            && ins.Op0Register == destination;

        static bool IsNonvolatile(Register register) =>
            register is Register.RBX or Register.RBP or Register.RSI or Register.RDI or >= Register.R12 and <= Register.R15;
    }

}
