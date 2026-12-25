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

/// <summary>
/// Classifies each native <c>call</c>: metadata method (direct or generic instance), runtime plumbing to elide
/// (class/metadata initialization helpers taking an Il2CppClass*/MethodInfo* marker), vtable dispatch, or an
/// unresolved native function (emitted as <c>NativeIntrinsics.CallNative</c> and reported with its RVA).
/// </summary>
public sealed class CallDispatcher(NativeSymbolizer sym, CallEmitter emitter, RegisterTracker regs, IDiagnosticSink sink, Func<ulong, DiagnosticLocation> loc,
    Runtime.RuntimeHelperEmitter? helpers = null, Runtime.RuntimeHelperMap? helperMap = null)
{
    public int Unresolved { get; private set; }
    public int Elided { get; private set; }

    /// <summary>One unresolved call site: where it is, its diagnostic code, and the traceable target identity.</summary>
    public sealed record UnresolvedSite(ulong Ip, string Code, string Message,
        string? ReasonCode = null, string? MissingProof = null, ulong TargetVa = 0);

    /// <summary>Every unresolved call site in emission order, for the provenance ledger's evidence packages.</summary>
    public List<UnresolvedSite> UnresolvedSites { get; } = [];

    /// <summary>
    /// Call sites deleted as runtime boilerplate (proven resolver/helper calls whose meaning the
    /// reconstructed code already implies), for the provenance ledger. Recovered managed calls
    /// that merely increment <see cref="Elided"/> are not listed: they are reconstruction.
    /// </summary>
    public List<ulong> BoilerplateCallSites { get; } = [];

    /// <summary>True while lifting an instance constructor (calls on `this` then prefer base constructors under ICF).</summary>
    public bool InConstructor { get; init; }

    internal bool IsIteratorMoveNext { get; init; }

    /// <summary>
    /// Maps the address of an indirect native call to the metadata method holding the <c>[DllImport]</c> declaration
    /// whose marshalling stub was inlined there, or -1.
    /// </summary>
    public Func<ulong, int>? InlinedImport { get; init; }

    /// <summary>
    /// True for a callee whose only product is a pointer the caller no longer reads: the marshalling resolver of a
    /// P/Invoke stub that was inlined into this body, whose native call is now the recovered declaration's call.
    /// </summary>
    public Func<ulong, ulong, bool>? ElidedCall { get; init; }

    /// <summary>Metadata index of the calling method currently being lifted, or -1.</summary>
    public int CurrentMethodIndex { get; init; } = -1;

    /// <summary>Signature resolver for il2cpp_resolve_icall strings, when the helper map is available.</summary>
    internal InternalCallSignatures? InternalCalls { get; init; }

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

    /// <summary>Emits the call. Returns true when the call never returns (throw), terminating the block.</summary>
    public bool Handle(EmitContext ctx, in Instruction ins, Func<Register, long, Expr?> memoryBase, bool resultNullTested = false,
        bool? returnValueUsed = null, ValueKind? expectedReturnKind = null, ValueKind? tailFloatKind = null,
        bool stelemProven = false)
    {
        if (ins.Op0Kind is OpKind.NearBranch64 or OpKind.NearBranch32 or OpKind.NearBranch16)
        {
            var target = ResolveThunkChain(ins.NearBranchTarget);
            if (ElidedCall?.Invoke(target, ins.IP) == true) { Elided++; BoilerplateCallSites.Add(ins.IP); return false; }
            if (sym.Map.SymbolAt(target) is { } primary)
            {
                var candidates = sym.Map.CandidatesAt(target);
                // Generic bodies can fold across declaring types. The address map retains only one display symbol
                // for those bodies, but the hidden MethodInfo argument identifies the exact managed instantiation.
                for (var pos = 0; pos <= 3; pos++)
                {
                    if (!ArgumentLocations.TryReadHelperArg(regs, pos, out var arg)
                        || arg is not MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: Registration.MetadataUsageKind.MethodRef } usage }
                        || (uint)usage.Index >= (uint)sym.Registration.MethodSpecs.Count)
                        continue;
                    var methodIndex = sym.Registration.MethodSpecs[usage.Index].MethodDefinitionIndex;
                    if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length)
                        continue;
                    var exactBody = sym.Map.GetMethodSpecVa(usage.Index) == target;
                    var existingCandidate = candidates.Count > 1 && candidates.Any(c => c.MethodIndex == methodIndex);
                    // A fingerprint-proven spec body is exact proof even when the address map's primary symbol
                    // at the target is a non-generic [inline copy] (MethodSpecIndex < 0): the hidden MethodInfo
                    // identifies the instantiation and the spec body is token-identical to the call target.
                    var genericBody = !exactBody && !existingCandidate
                        && MatchesGenericBody(methodIndex, usage.Index, target);
                    if (!exactBody && !existingCandidate && !genericBody) continue;
                    var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module, methodIndex, usage.Index);
                    if (pos == shape.FirstParameterPosition + shape.Parameters.Count
                        && (existingCandidate || HasCompatibleReceiver(shape)
                            || (exactBody || genericBody) && ArgumentLocations.ReadHelperArg(regs, shape.ThisPosition) is StackAddrPlaceholder)
                        && emitter.Emit(ctx, methodIndex, usage.Index, null)) return false;
                }
                var recv = ArgumentLocations.Abi == NativeAbi.Win32 ? emitter.Win32ThisCandidate() : regs.Get(ArgumentLocations.IntArg(0));
                var icfCtx = new IcfCallContext(
                    CallerTypeDef: emitter.CurrentTypeDef,
                    CallerMethodIndex: CurrentMethodIndex,
                    ReturnValueUsed: returnValueUsed,
                    ExpectedReturnKind: expectedReturnKind,
                    CrossCallerProfile: helperMap?.IcfProfile);
                var s = IcfResolver.Choose(candidates, emitter.ReceiverTypeDef(), sym.Metadata, sym.Registration, sym.Names, ctx.InfoLog,
                    receiverIsNewObject: recv is NewObjExpr { IsMaterialized: false }
                                         || InConstructor && recv is ArgExpr { Parameter.Index: -1 },
                    receiverType: emitter.ReceiverType(), stubs: emitter.Stubs, module: emitter.Module,
                    context: icfCtx);
                if (s is null)
                    return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind, ins.FlowControl == FlowControl.Call, stelemProven);
                if (ArgumentLocations.Abi == NativeAbi.Win64 && candidates.Count > 1
                    && regs.Get(Register.RCX) is StackAddrPlaceholder buffer && regs.Get(Register.RDX) is ConstExpr { Value: 0 }
                    && MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
                        s.MethodIndex, s.MethodSpecIndex) is { IsStatic: false, DeclaringIsValueType: false, HasReturnBuffer: true } folded)
                {
                    if (helperMap is not null && FoldedStructGetter.Resolve(sym, helperMap, emitter, target) is { Type: { } fieldType } field
                        && SignatureComparer.Default.Equals(fieldType, folded.ReturnType))
                    {
                        field.Emit(ctx);
                        regs.ClobberVolatiles(CallEmitter.Volatile);
                        emitter.StoreBufferedResult(ctx, fieldType, buffer);
                        return false;
                    }
                    // This address aliases several members and the proposed instance argument is zero.
                    // Keep the call opaque when the static field proof fails.
                    return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind, ins.FlowControl == FlowControl.Call, stelemProven);
                }
                if (emitter.Emit(ctx, s.MethodIndex, s.MethodSpecIndex, null)) return false;
            }
            return HandleUnknown(ctx, target, ins.IP, resultNullTested, tailFloatKind, ins.FlowControl == FlowControl.Call, stelemProven);
        }

        if (ins.FlowControl == FlowControl.IndirectCall
            && TryEmitDelegateInvocation(ctx, ins, memoryBase, resultUsed: returnValueUsed == true)) return false;

        if (ins.Op0Kind == OpKind.Register && TryEmitCachedInternalCall(ctx, regs.Get(ins.Op0Register)))
            return false;

        // The address may be the marshalling stub of a P/Invoke declaration that the compiler
        // inlined here. The reader proves the sequence (frame-built PInvokeArguments, the
        // resolver call, the cached store and the native call) and the recovered declaration
        // is then the call the source had. Checked before the unresolved reports below: a
        // recovered call is not residue and must not be counted or diagnosed as one.
        if (InlinedImport?.Invoke(ins.IP) is >= 0 and var importMethod && emitter.Emit(ctx, importMethod, -1, null))
            return false;

        if (ins.Op0Kind == OpKind.Memory && !ins.IsIPRelativeMemoryOperand && ins.MemoryIndex == Register.None)
        {
            var baseExpr = memoryBase(ins.MemoryBase, ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement64 > int.MaxValue
                ? unchecked((int)ins.MemoryDisplacement32)
                : (long)ins.MemoryDisplacement64);
            if (baseExpr is MarkerExpr { Marker: MarkerKind.Klass } klass && klass.Base is { } obj)
            {
                var disp = ArgumentLocations.PointerSize == 4 && ins.MemoryDisplacement64 > int.MaxValue
                    ? unchecked((int)ins.MemoryDisplacement32)
                    : (long)ins.MemoryDisplacement64;
                var vtOff = emitter.Mem.VTableOffset;
                var vtSize = emitter.Mem.VTableEntrySize;
                if (disp >= vtOff && (disp - vtOff) % vtSize == 0)
                {
                    var slot = (int)((disp - vtOff) / vtSize);
                    var td = klass.Index;
                    if (VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } t && emitter.Emit(ctx, t.MethodIndex, t.SpecIndex, obj)) return false;
                    Report(DiagnosticCodes.UnresolvedVTableCall, $"vtable slot {slot} of {sym.Names.TypeDefName(td, true)} could not be resolved.", ins.IP);
                }
            }
            else if (baseExpr is MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } ifaceObj, Usage: { Kind: Registration.MetadataUsageKind.MethodDef } u } ifaceEntry && (long)ins.MemoryDisplacement64 == 0)
            {
                var td = ifaceEntry.Index;
                var slot = u.Index;
                if (VTableResolver.Resolve(sym.Metadata, td, (int)slot, sym.Registration, sym.Names) is { } it
                    && emitter.Emit(ctx, it.MethodIndex, it.SpecIndex, ifaceObj)) return false;
            }
            else Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through [{ins.MemoryBase}+0x{ins.MemoryDisplacement64:X}] (interface/delegate dispatch).", ins.IP);
        }
        else if (ins.Op0Kind == OpKind.Register && regs.ProvenanceMarker(regs.Get(ins.Op0Register)) is MarkerExpr { Marker: MarkerKind.VTableEntry, Base: { } regObj } vt)
        {
            if (vt.Usage is { Kind: Registration.MetadataUsageKind.MethodDef } iu)
            {
                var td = vt.Index;
                var slot = iu.Index;
                if (VTableResolver.Resolve(sym.Metadata, td, (int)slot, sym.Registration, sym.Names) is { } rt
                    && emitter.Emit(ctx, rt.MethodIndex, rt.SpecIndex, regObj)) return false;
            }
            else
            {
                var td = vt.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } tu ? tu.Index : emitter.Mem.TypeDefOf(regObj.Type);
                if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, vt.Index, sym.Registration, sym.Names) is { } t && emitter.Emit(ctx, t.MethodIndex, t.SpecIndex, regObj))
                    return false;
                Report(DiagnosticCodes.UnresolvedVTableCall, $"vtable slot {vt.Index} of {(td >= 0 ? sym.Names.TypeDefName(td, true) : regObj.Type?.FullName ?? "?")} could not be resolved.", ins.IP);
            }
        }
        else if (ins.Op0Kind == OpKind.Memory && ins.IsIPRelativeMemoryOperand)
        {
            Report(DiagnosticCodes.UnresolvedCall, $"Call through import/function pointer at RVA 0x{ins.IPRelativeMemoryAddress - sym.Registration.Reader.ImageBase:X}.", ins.IP);
        }
        else
        {
            var targetExpr = regs.Get(ins.Op0Register);
            var prov = targetExpr is LocalExpr tl ? regs.GetLocalProvenance(tl.Local).Kind.ToString() : "-";
            var origin = targetExpr is LocalExpr lo ? regs.GetSpillOrigin(lo.Local)?.GetType().Name ?? "none" : "-";
            var fieldCategory = targetExpr is FieldExpr tf
                ? tf.Field.Name == "method_code" || tf.Field.Name == "invoke_impl" || tf.Field.Name == "method"
                    ? tf.Field.Name.ToString() : "other-field"
                : "none";
            var rcx = regs.Get(Register.RCX);
            var markerKind = targetExpr is MarkerExpr tm
                ? $"{tm.Marker}:base={tm.Base?.GetType().Name ?? "null"}/{tm.Base?.Kind}" : "-";
            Diagnostics.ShapeCounters.Hit($"dispatch-decline:register:expr={targetExpr.GetType().Name}/{targetExpr.Kind}:marker={markerKind}:field={fieldCategory}:rcx={rcx?.GetType().Name ?? "null"}/{rcx?.Kind}:provenance={prov}:origin={origin}");
            if (targetExpr is MarkerExpr { Marker: MarkerKind.Klass } klassTarget)
            {
                var td = klassTarget.Index;
                var typeKind = (uint)td < (uint)sym.Metadata.TypeDefinitions.Length
                    ? sym.Metadata.TypeDefinitions[td].IsValueType ? "struct"
                        : sym.Metadata.TypeDefinitions[td].IsInterface ? "interface" : "class"
                    : "unknown";
                var baseKind = klassTarget.Base?.Type is { } baseType
                    ? emitter.Mem.TypeDefOf(baseType) == td ? "exact" : "other" : "untyped";
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-decline-klass:type={typeKind}:base={baseKind}:rcx={rcx?.GetType().Name ?? "null"}");
                // Slot-proof ceiling: the call target is a klass marker, so the
                // vtable/interface slot displacement was lost before the call.
                // Record what receiver evidence survives (stack address =
                // constrained value-type receiver candidate) and whether the
                // klass base is the receiver itself.
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-slot-evidence:type={typeKind}:base={baseKind}"
                    + $":receiver={(rcx is StackAddrPlaceholder ? "stack-address" : rcx?.GetType().Name ?? "null")}"
                    + $":klass-base={(klassTarget.Base is null ? "none" : klassTarget.Base.GetType().Name)}"
                    + $":slot=missing");
                // What else survives in the argument registers: a marker or a
                // small constant there is the slot/interface evidence a proof
                // could consume; anything else means the displacement is gone.
                string ArgShape(Register r) => regs.Get(r) switch
                {
                    null => "null",
                    MarkerExpr m => $"marker:{m.Marker}",
                    ConstExpr c => c.Value is >= 0 and <= 64 ? $"const{c.Value}" : "const-large",
                    StackAddrPlaceholder => "stack-address",
                    var e => e.GetType().Name,
                };
                Diagnostics.ShapeCounters.Hit(
                    $"dispatch-slot-args:type={typeKind}:rcx={ArgShape(Register.RCX)}"
                    + $":rdx={ArgShape(Register.RDX)}:r8={ArgShape(Register.R8)}:r9={ArgShape(Register.R9)}");
            }
            Report(DiagnosticCodes.UnresolvedVTableCall, $"Indirect call through register {ins.Op0Register}.", ins.IP);
        }

        EmitNative(ctx, $"indirect@{ins.IP - sym.Registration.Reader.ImageBase:X}", tailFloatKind);
        return false;
    }

    private bool MatchesGenericBody(int methodIndex, int specIndex, ulong target)
    {
        var va = sym.Map.GetMethodSpecVa(specIndex);
        if (va != 0 && va == target) return true;
        // Some closed instantiations have no function-table entry of their own. Verify that the method's
        // registered shared body is at this address before treating the hidden argument as the call target.
        if (sym.Map.TryGetGenericDonor(methodIndex, out var sharedVa, out _) && sharedVa == target) return true;
        // An [inline copy] alias can sit at the call target while the spec's own body (and donor) live
        // elsewhere: all three are ICF copies of the same 4-byte struct ctor. The hidden MethodInfo is
        // exact proof of the managed target, so accept when the spec body is fingerprint-identical to
        // the call target (same exact-match standard as InlineCopyMatcher).
        return FingerprintMatchesSpecBody(specIndex, target);
    }

    private string? _fingerprintTarget;
    private string? _fingerprintTargetPrint;

    private string? FingerprintOf(ulong va)
    {
        if (va == 0) return null;
        var reader = sym.Registration.Reader;
        if (reader.PointerSize != 8) return null;
        var (start, end) = sym.Map.GetFunctionBounds(va, 0x2000);
        if (end <= start || end - start > 0x2000) return null;
        var mem = reader.SliceMemory(start, (int)(end - start));
        if (mem.IsEmpty) return null;
        var fn = X64Disassembler.DisassembleBytes(mem, start, reader.ImageBase, 64);
        if (fn.Truncated || fn.Instructions.Count < 1) return null;
        return Runtime.FunctionFingerprint.Compute(fn.Instructions, fn.StartVa, fn.EndVa);
    }

    private bool FingerprintMatchesSpecBody(int specIndex, ulong target)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64) return false;
        if (_fingerprintTargetPrint is null || _fingerprintTarget != target.ToString("X"))
        {
            _fingerprintTarget = target.ToString("X");
            _fingerprintTargetPrint = FingerprintOf(target);
        }
        if (_fingerprintTargetPrint is null) return false;
        var bodyVa = sym.Map.GetMethodSpecVa(specIndex);
        if (bodyVa == 0) return false;
        return string.Equals(FingerprintOf(bodyVa), _fingerprintTargetPrint, StringComparison.Ordinal);
    }

    private bool HasCompatibleReceiver(MethodShape shape)
    {
        if (shape.IsStatic) return true;
        var receiver = ArgumentLocations.ReadHelperArg(regs, shape.ThisPosition);
        var receiverType = receiver is AddressExpr addr ? addr.Target.Type : receiver.Type;
        var receiverDef = emitter.Mem.TypeDefOf(receiverType);
        var declaringDef = sym.Metadata.Methods[shape.MethodIndex].DeclaringType;
        if (receiverDef == declaringDef || emitter.Mem.IsStrictDerivedFrom(receiverDef, declaringDef)) return true;
        if (!shape.DeclaringIsValueType || receiver is null) return false;
        var fieldType = emitter.Mem.ResolveThisFieldType(receiver);
        if (fieldType is null) return false;
        var fieldDef = emitter.Mem.TypeDefOf(fieldType);
        return fieldDef == declaringDef || emitter.Mem.IsStrictDerivedFrom(fieldDef, declaringDef);
    }

    /// <summary>
    /// A <c>jmp</c>-only thunk (adjustor thunk, ICF stub, generic-share wrapper) hides the real callee: the call target
    /// itself has no metadata method, its implementation does. Resolve the chain before deciding the call is native.
    /// </summary>
    private ulong ResolveThunkChain(ulong target)
    {
        if (sym.Map.SymbolAt(target) is not null) return target;
        var impl = Runtime.RuntimeHelperAnchors.ResolveImplementation(sym.Registration.Reader, target);
        return impl != target && sym.Map.SymbolAt(impl) is not null ? impl : target;
    }

    /// <summary>
    /// Shape proof for fusing a delegate constructor call whose body is ICF-folded across
    /// many delegate types: the pending allocation supplies the exact delegate type, so
    /// candidate ambiguity at the address does not matter when every candidate is a
    /// delegate constructor. Obligations: unmaterialized delegate allocation in arg0,
    /// a proven reference receiver (or null for a static target method) in arg1, a
    /// MethodDef marker identifying the target method in arg2, and the zero fourth
    /// argument the generated delegate-ctor call always passes. Signature agreement
    /// between the delegate Invoke and the target method is checked by the caller.
    /// </summary>
    internal static bool DelegateCtorShapeProven(Expr? pending, Expr? receiver, Expr? method,
        Expr? fourth, bool candidatesAllDelegateCtors, bool methodIsStatic) =>
        candidatesAllDelegateCtors
        && pending is NewObjExpr { IsMaterialized: false, Definition.BaseType.FullName: "System.MulticastDelegate" }
        && method is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage.Kind: Registration.MetadataUsageKind.MethodDef }
        && fourth is ConstExpr { Value: 0 }
        && (methodIsStatic
            ? receiver is ConstExpr { Value: 0 }
            : receiver is (ArgExpr or LocalExpr or FieldExpr or StaticFieldExpr)
                && receiver.Kind == ValueKind.Ref);

    private bool TryEmitDelegateCtorFusion(EmitContext ctx, ulong target)
    {
        if (ArgumentLocations.Abi != NativeAbi.Win64) return false;
        var candidates = sym.Map.CandidatesAt(target);
        if (candidates.Count == 0
            || !candidates.All(c => CallEmitter.IsDelegateConstructor(emitter.Stubs.GetMethodDef(c.MethodIndex))))
            return false;
        var pending = ArgumentLocations.ReadHelperArg(regs, 0);
        var receiver = ArgumentLocations.ReadHelperArg(regs, 1);
        var methodArg = ArgumentLocations.ReadHelperArg(regs, 2);
        var fourth = ArgumentLocations.ReadHelperArg(regs, 3);
        if (methodArg is not MarkerExpr { Usage: { Kind: Registration.MetadataUsageKind.MethodDef } usage }
            || (uint)usage.Index >= (uint)sym.Metadata.Methods.Length)
            return false;
        var methodIndex = usage.Index;
        var methodDef = sym.Metadata.Methods[methodIndex];
        var isStatic = (methodDef.Flags & 0x10) != 0;
        if (!DelegateCtorShapeProven(pending, receiver, methodArg, fourth, true, isStatic)
            || pending is not NewObjExpr allocation
            || methodDef.GenericContainerIndex >= 0
            || emitter.Stubs.GetMethodDef(methodIndex) is not { GenericParameters.Count: 0 } targetDef
            || emitter.Stubs.MethodRefFor(emitter.Module, methodIndex) is not { } methodRef
            || allocation.Definition?.Methods.FirstOrDefault(CallEmitter.IsDelegateConstructor)
                is not { Signature: { } ctorSignature })
            return false;
        if (!isStatic)
        {
            var actual = emitter.Mem.TypeDefOf(receiver.Type);
            if (actual != methodDef.DeclaringType
                && !emitter.Mem.IsStrictDerivedFrom(actual, methodDef.DeclaringType))
                return false;
        }
        var invokeMethod = DelegateInvokeMethod(allocation.Type);
        if (invokeMethod < 0) return false;
        var invoke = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            invokeMethod, -1, classArgsOverride: (allocation.Type as GenericInstanceTypeSignature)?.TypeArguments.ToArray());
        var targetShape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, -1);
        var comparer = SignatureComparer.Default;
        if (!comparer.Equals(invoke.ReturnType, targetShape.ReturnType)
            || !invoke.Parameters.SequenceEqual(targetShape.Parameters, comparer)
            || ContainsGenericParameter(targetShape.ReturnType)
            || targetShape.Parameters.Any(ContainsGenericParameter))
            return false;

        if (isStatic)
        {
            ctx.IL.Add(CilOpCodes.Ldnull);
            ctx.IL.Add(CilOpCodes.Ldftn, methodRef);
        }
        else if (targetDef.IsVirtual)
        {
            receiver.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Dup);
            ctx.IL.Add(CilOpCodes.Ldvirtftn, methodRef);
        }
        else
        {
            receiver.Emit(ctx);
            ctx.IL.Add(CilOpCodes.Ldftn, methodRef);
        }
        ctx.IL.Add(CilOpCodes.Newobj, new MemberReference(allocation.Type.ToTypeDefOrRef(), ".ctor", ctorSignature));
        regs.ClobberVolatiles(CallEmitter.Volatile);
        var local = regs.NewLocal(allocation.Type);
        ctx.IL.Add(CilOpCodes.Stloc, local);
        regs.ReplaceAll(allocation, new LocalExpr(local));
        Elided++;
        return true;
    }

    private bool HandleUnknown(EmitContext ctx, ulong target, ulong ip, bool resultNullTested, ValueKind? tailFloatKind, bool isCall, bool stelemProven = false)
    {
        if (isCall && TryEmitDelegateCtorFusion(ctx, target)) return false;
        if (helperMap?.InterfaceTailArity(target) is >= 0 and var arity
            && (arity < 2 || isCall && (!IsIteratorMoveNext || arity == 2)) && TryEmitInterfaceTailCall(ctx, arity))
            return false;
        if (helperMap is not null
            && helperMap.KindOf(target) is Runtime.RuntimeHelperKind.IfaceSlotTailCall or Runtime.RuntimeHelperKind.VirtSlotCall
                or Runtime.RuntimeHelperKind.IfaceSlotCall or Runtime.RuntimeHelperKind.VirtSlotTailCall)
        {
            var hk = helperMap.KindOf(target);
            if (hk == Runtime.RuntimeHelperKind.IfaceSlotTailCall)
            {
                // The helper tail-jumps to the implementation, so the caller's registers still hold the member's own
                // arguments: only a 0-parameter member can be re-emitted without reading arguments that are not there.
                if (ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 and var tailSlotLong }
                    && ArgumentLocations.ReadHelperArg(regs, 1) is MarkerExpr { Marker: MarkerKind.TypeInfo } tailIface
                    && (uint)tailIface.Index < (uint)sym.Metadata.TypeDefinitions.Length)
                {
                    var tailDef = sym.Metadata.TypeDefinitions[tailIface.Index];
                    var tailSlot = (int)tailSlotLong;
                    // A literal receiver is a value the lifter lost (a null constant, typically): dispatching on it would
                    // print a call on `default(T)` instead of the honest native call.
                    var tailReceiver = ArgumentLocations.ReadHelperArg(regs, 2);
                    if ((uint)tailSlot < (uint)tailDef.MethodCount
                        && sym.Metadata.Methods[tailDef.MethodStart + tailSlot] is { ParameterCount: 0 }
                        && tailReceiver is not (ConstExpr or FloatExpr)
                        && emitter.Emit(ctx, tailDef.MethodStart + tailSlot, -1, tailReceiver)) return false;
                    // One-parameter member whose helper body did not prove its arity:
                    // the call site itself must prove the layout — slot, interface and
                    // receiver as above, the argument in the fourth register with the
                    // parameter's exact type, and a receiver proven to implement the
                    // interface. Anything weaker stays identity-only residue.
                    if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_IFACE_TAIL_PARAM1") != "1"
                        && helperMap.InterfaceTailArity(target) is -1 or 1
                        && (tailDef.Flags & (uint)System.Reflection.TypeAttributes.Interface) != 0
                        && (uint)tailSlot < (uint)tailDef.MethodCount
                        && sym.Metadata.Methods[tailDef.MethodStart + tailSlot] is { ParameterCount: 1, GenericContainerIndex: < 0 }
                        && tailReceiver is not (ConstExpr or FloatExpr or MarkerExpr or NativeExpr)
                        && tailReceiver.Kind == ValueKind.Ref
                        && ArgumentLocations.TryReadHelperArg(regs, 3, out var tailArg)
                        && tailArg is not (MarkerExpr or NativeExpr))
                    {
                        var tailMethod = tailDef.MethodStart + tailSlot;
                        var tailIfaceType = tailIface.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } tailUsage
                            ? emitter.Stubs.ToSig(emitter.Module, tailUsage.Index) as GenericInstanceTypeSignature
                            : null;
                        var tailShape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem,
                            emitter.Module, tailMethod, -1, classArgsOverride: tailIfaceType?.TypeArguments.ToArray());
                        var dispatchType = (TypeSignature?)tailIfaceType
                            ?? emitter.Stubs.TypeRefFor(emitter.Module, tailIface.Index)?.ToTypeSignature(false);
                        if (!tailShape.IsStatic && !tailShape.HasReturnBuffer
                            && tailShape.Parameters.Count == 1
                            && tailShape.Parameters[0] is not ByReferenceTypeSignature
                            && !ContainsGenericParameter(tailShape.Parameters[0])
                            && !ContainsGenericParameter(tailShape.ReturnType)
                            && SignatureComparer.Default.Equals(tailArg.Type, tailShape.Parameters[0])
                            && dispatchType is not null && tailReceiver.Type is { } tailReceiverType
                            && (SignatureComparer.Default.Equals(tailReceiverType, dispatchType)
                                || InterfaceInvokePair.HasRegisteredSlot(sym, emitter, tailReceiverType, dispatchType, tailSlot)))
                        {
                            var emitReceiver = SignatureComparer.Default.Equals(tailReceiverType, dispatchType)
                                ? tailReceiver
                                : new InterfaceCastExpr(tailReceiver, dispatchType);
                            if (emitter.Emit(ctx, tailMethod, -1, emitReceiver, tailIfaceType, [tailArg]))
                            {
                                Diagnostics.ShapeCounters.Hit("iface-tail-param1:emitted");
                                return false;
                            }
                        }
                    }
                    Diagnostics.ShapeCounters.Hit(
                        $"iface-tail-decline:slot{((uint)tailSlot < (uint)tailDef.MethodCount ? "in" : "out")}" +
                        $":params{((uint)tailSlot < (uint)tailDef.MethodCount ? sym.Metadata.Methods[tailDef.MethodStart + tailSlot].ParameterCount : -1)}" +
                        $":receiver={tailReceiver?.GetType().Name ?? "null"}/{tailReceiver?.Kind}:arity{helperMap?.InterfaceTailArity(target)}");
                }
            }
            if (hk == Runtime.RuntimeHelperKind.VirtSlotTailCall && ArgumentLocations.Abi is NativeAbi.Win64 or NativeAbi.SysV)
            {
                // Fixed-slot thunk (`mov rcx, rdx; ...; jmp rax`): receiver is in rdx (arg 1), rcx is clobbered.
                // Slot-arg thunk: (slot in rcx, receiver in rdx).
                if (TryResolveVirtSlotTailCallArgs(
                        helperMap.FixedVirtSlot(target),
                        ArgumentLocations.ReadHelperArg(regs, 0),
                        ArgumentLocations.ReadHelperArg(regs, 1),
                        out var slot,
                        out var receiverExpr))
                {
                    var td = emitter.Mem.TypeDefOf(receiverExpr.Type);
                    if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } vt)
                    {
                        if (emitter.Emit(ctx, vt.MethodIndex, vt.SpecIndex, receiverExpr)) return false;
                    }
                }
            }
            if (ArgumentLocations.Abi == NativeAbi.Win32
                && ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { Value: >= 0 and var slotLong })
            {
                var slot = (int)slotLong;
                if (hk == Runtime.RuntimeHelperKind.VirtSlotCall)
                {
                    var obj = ArgumentLocations.ReadHelperArg(regs, 1);
                    var td = emitter.Mem.TypeDefOf(obj.Type);
                    if (td >= 0 && VTableResolver.Resolve(sym.Metadata, td, slot, sym.Registration, sym.Names) is { } vt)
                    {
                        regs.RspDelta -= 4;
                        try { if (emitter.Emit(ctx, vt.MethodIndex, vt.SpecIndex, obj)) return false; }
                        finally { regs.RspDelta += 4; }
                    }
                }
                else
                {
                    var iface = ArgumentLocations.ReadHelperArg(regs, 1);
                    var obj = ArgumentLocations.ReadHelperArg(regs, 2);
                    if (iface is MarkerExpr { Marker: MarkerKind.TypeInfo } im
                        && VTableResolver.Resolve(sym.Metadata, im.Index, (int)slot, sym.Registration, sym.Names) is { } inv)
                    {
                        regs.RspDelta -= 8;
                        try { if (emitter.Emit(ctx, inv.MethodIndex, inv.SpecIndex, obj)) return false; }
                        finally { regs.RspDelta += 8; }
                    }
                }
            }
        }
        switch (helpers?.Emit(ctx, target, resultNullTested, stelemProven))
        {
            case Runtime.HelperOutcome.Handled: Elided++; BoilerplateCallSites.Add(ip); return false;
            case Runtime.HelperOutcome.Terminated: return true;
        }
        if (helperMap?.KindOf(target) == Runtime.RuntimeHelperKind.ResolveInternalCall)
        {
            const string resolver = "il2cpp_resolve_icall";
            if (ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { DataAddress: { } address }
                && sym.Registration.Reader.ReadCString(address) is { } signature
                && signature.Contains("::", StringComparison.Ordinal)
                && signature.All(c => c is >= ' ' and <= '~'))
            {
                if (InternalCalls?.Resolve(signature) is >= 0 and var resolved
                    && (uint)resolved < (uint)sym.Metadata.Methods.Length)
                {
                    // Keep the resolver call as a fallback when the following indirect/tail call
                    // cannot consume the marker (generic container, current method, shape mismatch).
                    EmitNative(ctx, $"{resolver}(\"{signature}\")", tailFloatKind, address);
                    regs.Set(Register.RAX, new MarkerExpr(MarkerKind.MethodPointer, resolved, $"icall_{resolved}",
                        usage: new Registration.MetadataUsage(0, Registration.MetadataUsageKind.MethodDef, resolved)));
                    return false;
                }
                EmitNative(ctx, $"{resolver}(\"{signature}\")", tailFloatKind, address);
            }
            else
                EmitNative(ctx, resolver, tailFloatKind);
            return false;
        }
        // Known CRT math imports/thunks must run before runtime-metadata marker heuristics: eliding an inline
        // class-init guard before a math call can leave TypeInfo in RCX when entering modf/floor/ceil.
        var name = helperMap?.ExportNames.GetValueOrDefault(target);
        if (name is not null)
        {
            if (Runtime.CrtMath.TryEmitModF(name, ctx, regs, emitter.Mem, emitter.Slots, ctx.Module.CorLibTypeFactory))
                return false;
            if (Runtime.CrtMath.TryEmitWin32Shift64(name, ctx, regs, ctx.Module.CorLibTypeFactory))
                return false;
            var win32Abi = helperMap?.Win32MathAbis.GetValueOrDefault(target, Runtime.Win32MathAbi.StackToSt0) ?? Runtime.Win32MathAbi.StackToSt0;
            if (Runtime.CrtMath.Build(name, regs, ctx.Module.CorLibTypeFactory, win32Abi) is { } math)
            {
                var resultType = math.Type ?? (math.Kind == ValueKind.R4 ? ctx.Module.CorLibTypeFactory.Single : ctx.Module.CorLibTypeFactory.Double);
                var result = regs.NewLocal(resultType);
                math.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, result);
                regs.ClobberVolatiles(CallEmitter.Volatile);
                var resExpr = new LocalExpr(result);
                if (name == "__dtol3")
                {
                    regs.Set(Register.RAX, resExpr);
                    regs.Set(Register.RDX, new ConvExpr(
                        new BinaryExpr(CilOpCodes.Shr, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                        ctx.Module.CorLibTypeFactory.Int32));
                }
                else if (name == "_ftol2")
                {
                    regs.Set(Register.RAX, resExpr);
                }
                else if (name == "_ftol2_64")
                {
                    regs.Set(Register.RAX, new ConvExpr(resExpr, ctx.Module.CorLibTypeFactory.Int32));
                    regs.Set(Register.RDX, new ConvExpr(
                        new BinaryExpr(CilOpCodes.Shr_Un, resExpr, new ConstExpr(32, ValueKind.I4), ValueKind.I8),
                        ctx.Module.CorLibTypeFactory.Int32));
                }
                else if (ArgumentLocations.Abi == NativeAbi.Win32 && win32Abi != Runtime.Win32MathAbi.XmmToXmm)
                {
                    regs.Clobber(Register.ST1);
                    regs.Set(Register.ST0, resExpr);
                }
                else
                {
                    regs.Set(Register.XMM0, resExpr);
                }
                return false;
            }
        }
        // An unknown call is never elided on argument shape alone. A TypeInfo marker in the first
        // argument is also the shape of an allocation call whose classification was missed; eliding
        // it would delete the allocation and flow the marker onward as the constructed object.
        // Classified helpers were handled above; anything else stays visible native residue below.
        if (TryEmitLabeledRgctxCall(ctx, target)) return false;
        var helperKind = helperMap?.KindOf(target) ?? Runtime.RuntimeHelperKind.Unknown;
        // String allocation from a proven constant buffer is a string literal in source form.
        if (helperKind == Runtime.RuntimeHelperKind.StringNew
            && ArgumentLocations.ReadHelperArg(regs, 0) is ConstExpr { DataAddress: { } buffer }
            && sym.Registration.Reader.ReadCString(buffer) is { } literal
            && literal.All(c => c is >= ' ' and <= '~'))
        {
            var stringLocal = regs.NewLocal(ctx.Module.CorLibTypeFactory.String);
            ctx.IL.Add(CilOpCodes.Ldstr, literal);
            ctx.IL.Add(CilOpCodes.Stloc, stringLocal);
            regs.ClobberVolatiles(CallEmitter.Volatile);
            regs.Set(Register.RAX, new LocalExpr(stringLocal));
            Elided++;
            BoilerplateCallSites.Add(ip);
            return false;
        }
        if (name is null && helperKind != Runtime.RuntimeHelperKind.Unknown)
        {
            // Identity proven, arguments not recovered at this site: residue shrinks to the
            // named role with a reason code, and the result carries the role's proven type.
            // Nothing is elided and no semantics are fabricated.
            var roleName = helperKind == Runtime.RuntimeHelperKind.MemZeroThunk ? "memzero" : helperKind.ToString();
            {
                var rcxArg = ArgumentLocations.ReadHelperArg(regs, 0);
                var rdxArg = ArgumentLocations.ReadHelperArg(regs, 1);
                string Shape(Expr? e) => e is MarkerExpr m ? $"Marker:{m.Marker}"
                    : e is BinaryExpr b ? $"Binary:{b.Op.Code}:{b.Left.GetType().Name}/{b.Left.Kind}+{b.Right.GetType().Name}/{b.Right.Kind}:off{(b.Right is ConstExpr bc ? bc.Value : -1)}:ltype{(b.Left.Type is null ? "null" : b.Left.Type.ElementType.ToString())}"
                    : $"{e?.GetType().Name ?? "null"}/{e?.Kind}";
                Diagnostics.ShapeCounters.Hit($"helper-identity-only:role={helperKind}:rcx={Shape(rcxArg)}:rdx={Shape(rdxArg)}");
            }
            var argumentMissing = helperKind is Runtime.RuntimeHelperKind.StringNew
                or Runtime.RuntimeHelperKind.StringNewLength or Runtime.RuntimeHelperKind.StringNewUtf16
                or Runtime.RuntimeHelperKind.StringIntern or Runtime.RuntimeHelperKind.TypeObject
                or Runtime.RuntimeHelperKind.ClassFromType;
            Report(DiagnosticCodes.UnresolvedCall,
                $"Call to {roleName} helper at sub_{target - sym.Registration.Reader.ImageBase:X} (role identified; arguments not recovered at this site).",
                ip,
                argumentMissing ? Provenance.LedgerReasonCodes.HelperRoleArgumentNotRecovered
                    : Provenance.LedgerReasonCodes.HelperRoleIdentityOnly,
                argumentMissing
                    ? $"helper role {helperKind} is proven but a required argument was not recovered at this site"
                    : $"helper role {helperKind} is proven but no honest C# form is proven for this site's arguments",
                target);
            EmitNative(ctx, roleName, tailFloatKind, typedResult: TypedHelperResult(ctx, helperKind));
            return false;
        }
        name ??= $"sub_{target - sym.Registration.Reader.ImageBase:X}";
        var discovery = helperMap?.DiscoveryOf(target);
        {
            var best = discovery is { Candidates.Count: > 0 } ? discovery.Candidates[0] : null;
            var rcxArg = ArgumentLocations.ReadHelperArg(regs, 0);
            var rdxArg = ArgumentLocations.ReadHelperArg(regs, 1);
            var r8Arg = ArgumentLocations.ReadHelperArg(regs, 2);
            string Shape(Expr? e) => e is MarkerExpr m ? $"Marker:{m.Marker}" : $"{e?.GetType().Name ?? "null"}/{e?.Kind}";
            Diagnostics.ShapeCounters.Hit(
                $"helper-decline:status={discovery?.Status.ToString() ?? "none"}:best={best?.Role.ToString() ?? "none"}" +
                $":score{(best is null ? "none" : best.Score >= 50 ? "50+" : best.Score >= 35 ? "35-49" : "<35")}" +
                $":sites{(discovery is null ? "none" : discovery.CallSites >= 10 ? "10+" : discovery.CallSites >= 2 ? "2-9" : "1")}" +
                $":rcx={Shape(rcxArg)}:rdx={Shape(rdxArg)}:r8={Shape(r8Arg)}");
        }
        Report(DiagnosticCodes.UnresolvedCall, $"Call to {name} (no metadata method; runtime helper or inlined-function thunk).", ip,
            discovery?.ReasonCode,
            discovery is null
                ? "call target identity was not proven to be a metadata method or known runtime helper"
                : $"helper role discovery declined: {discovery.Describe()}",
            target);
        EmitNative(ctx, name, tailFloatKind);
        return false;
    }

    /// <summary>Result type a proven helper role guarantees, for typed identity-only residue.</summary>
    private static AsmResolver.DotNet.Signatures.TypeSignature? TypedHelperResult(
        EmitContext ctx, Runtime.RuntimeHelperKind kind) => kind switch
    {
        Runtime.RuntimeHelperKind.StringNew or Runtime.RuntimeHelperKind.StringNewLength
            or Runtime.RuntimeHelperKind.StringNewUtf16 or Runtime.RuntimeHelperKind.StringIntern
            => ctx.Module.CorLibTypeFactory.String,
        Runtime.RuntimeHelperKind.TypeObject
            => ctx.Module.CorLibTypeFactory.CorLibScope.CreateTypeReference("System", "Type").ToTypeSignature(false),
        Runtime.RuntimeHelperKind.ClassFromType or Runtime.RuntimeHelperKind.ObjectNew
            or Runtime.RuntimeHelperKind.ArrayNew or Runtime.RuntimeHelperKind.Box
            => ctx.Module.CorLibTypeFactory.Object,
        _ => null,
    };

    // A slot index can be materialized directly as a constant, or as constant arithmetic on a
    // zeroed register (`lea ecx, [r12+5]` with r12 tracked as 0); both are the same proven constant.
    internal static bool TryResolveVirtSlotTailCallArgs(int fixedSlot, Expr? arg0, Expr? arg1, out int slot, out Expr receiver)
    {
        if (fixedSlot >= 0)
        {
            slot = fixedSlot;
            receiver = arg1!;
        }
        else if (arg0 is ConstExpr { Value: >= 0 and var sv })
        {
            slot = (int)sv;
            receiver = arg1!;
        }
        else
        {
            slot = -1;
            receiver = null!;
            return false;
        }
        if (receiver is null or ConstExpr or FloatExpr)
        {
            slot = -1;
            receiver = null!;
            return false;
        }
        return true;
    }

    internal static bool TryConstSlot(Expr expr, out long slot)
    {
        switch (expr)
        {
            case ConstExpr c when c.Value is >= 0 and <= ushort.MaxValue:
                slot = c.Value;
                return true;
            case BinaryExpr b when b.Op.Code == CilCode.Add
                && TryConstSlot(b.Left, out var left) && TryConstSlot(b.Right, out var right)
                && left + right is >= 0 and <= ushort.MaxValue:
                slot = left + right;
                return true;
            default:
                slot = 0;
                return false;
        }
    }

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

    /// <summary>
    /// Finds the structured MethodInfo marker that identifies a shared-generic target and the
    /// register layout it arrived in (the Win64 interface-dispatch helper puts the MethodInfo
    /// first, the interface TypeInfo second and the receiver third).
    /// </summary>
    internal static bool TryFindLabeledMarker(RegisterTracker regs, Runtime.RuntimeHelperMap? helperMap, ulong target,
        out Registration.MetadataUsage usage, out int markerPos, out MarkerExpr? interfaceMarker, out bool interfaceTailLayout) =>
        TryFindLabeledMarker(regs, helperMap?.KindOf(target) ?? Runtime.RuntimeHelperKind.Unknown,
            out usage, out markerPos, out interfaceMarker, out interfaceTailLayout);

    internal static bool TryFindLabeledMarker(RegisterTracker regs, Runtime.RuntimeHelperKind targetKind,
        out Registration.MetadataUsage usage, out int markerPos, out MarkerExpr? interfaceMarker, out bool interfaceTailLayout)
    {
        usage = default;
        markerPos = -1;
        interfaceMarker = null;
        interfaceTailLayout = false;
        if (ArgumentLocations.Abi != NativeAbi.Win64) return false;
        for (var i = 0; i < 4; i++)
        {
            if (ArgumentLocations.TryReadHelperArg(regs, i, out var arg)
                && arg is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } found }
                && found.Kind is Registration.MetadataUsageKind.MethodDef or Registration.MetadataUsageKind.MethodRef)
            {
                usage = found;
                markerPos = i;
                break;
            }
        }
        // Methods with enough parameters put the hidden MethodInfo in an outgoing
        // stack slot (position >= 4). Accept it only from a width-8 slot written
        // after the most recent call boundary: a stale slot could still hold a
        // previous call's marker for a different target. The shape check in the
        // caller still requires the position to match receiver+parameters exactly.
        if (markerPos < 0 && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_RGCTX_STACK_MARKER") != "1")
        {
            for (var i = 4; i < 8; i++)
            {
                var key = regs.SlotKey(8L * i);
                if (regs.GetSlotWidth(key) == sizeof(long) && regs.IsSlotFresh(key)
                    && regs.GetSlot(key) is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } stackFound }
                    && stackFound.Kind is Registration.MetadataUsageKind.MethodDef or Registration.MetadataUsageKind.MethodRef)
                {
                    usage = stackFound;
                    markerPos = i;
                    Diagnostics.ShapeCounters.Hit($"rgctx-stack-marker:pos{i}");
                    break;
                }
            }
        }
        if (markerPos < 0 && targetKind == Runtime.RuntimeHelperKind.IfaceSlotTailCall
            && ArgumentLocations.TryReadHelperArg(regs, 1, out var mappedArg)
            && mappedArg is MarkerExpr { Marker: MarkerKind.TypeInfo, Origin: MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } originUsage } }
            && originUsage.Kind is Registration.MetadataUsageKind.MethodDef or Registration.MetadataUsageKind.MethodRef)
        {
            usage = originUsage;
            markerPos = 0;
        }
        if (markerPos < 0) return false;
        if (ArgumentLocations.TryReadHelperArg(regs, 1, out var ifaceArg)
            && ifaceArg is MarkerExpr { Marker: MarkerKind.TypeInfo } ifaceMarker)
            interfaceMarker = ifaceMarker;
        interfaceTailLayout = markerPos == 0
            && targetKind == Runtime.RuntimeHelperKind.IfaceSlotTailCall
            && interfaceMarker is not null
            && ArgumentLocations.TryReadHelperArg(regs, 2, out var dispatchReceiver)
            && dispatchReceiver is not (ConstExpr or FloatExpr);
        return true;
    }

    /// <summary>
    /// Emits a metadata-labeled generic thunk call (the shared-generic dispatch helpers whose
    /// MethodInfo argument identifies the instantiation) as the real method call. The marker must sit
    /// exactly after receiver and parameters, so the remaining register arguments line up with the
    /// resolved shape; anything else keeps the opaque native call.
    /// </summary>
    internal bool TryEmitLabeledRgctxCall(EmitContext ctx, ulong target)
    {
        bool Decline(string stage)
        {
            Diagnostics.ShapeCounters.Hit($"rgctx-decline:{stage}");
            return false;
        }
        if (!TryFindLabeledMarker(regs, helperMap, target, out var usage, out var markerPos, out var interfaceMarker, out var interfaceTailLayout))
        {
            // Ceiling instrumentation for the no-marker pool: where did the
            // MethodInfo go, if anywhere provable?
            var sub = "none";
            for (var i = 4; i < 8 && sub == "none"; i++)
                if (regs.GetSlot(regs.SlotKey(8L * i)) is MarkerExpr { Marker: MarkerKind.MethodInfo })
                    sub = $"stack-stale:pos{i}";
            if (sub == "none" && regs.Registers.Any(kv => kv.Value is MarkerExpr { Marker: MarkerKind.MethodInfo }))
                sub = "other-register";
            if (sub == "none" && Enumerable.Range(0, 4).Any(i =>
                    ArgumentLocations.TryReadHelperArg(regs, i, out var a) && a is MarkerExpr { Origin: MarkerExpr { Marker: MarkerKind.MethodInfo } }))
                sub = "marker-origin";
            Diagnostics.ShapeCounters.Hit($"rgctx-no-marker:{sub}");
            // Ceiling detail for entry-marker provenance: is the caller's own
            // hidden MethodInfo (or a marker derived from it) still tracked
            // anywhere at the decline, and is the caller itself generic?
            if (Diagnostics.ShapeCounters.Enabled)
            {
                var entryInRegister = regs.Registers.Any(kv =>
                    kv.Value is MarkerExpr { IsEntryMethodInfo: true }
                    || kv.Value is MarkerExpr { Origin: { IsEntryMethodInfo: true } });
                var entryInSlot = Enumerable.Range(0, 16).Any(i =>
                    regs.GetSlot(regs.SlotKey(8L * i)) is MarkerExpr { IsEntryMethodInfo: true });
                var callerGeneric = (uint)CurrentMethodIndex < (uint)sym.Metadata.Methods.Length
                    && (sym.Metadata.Methods[CurrentMethodIndex].GenericContainerIndex >= 0
                        || sym.Metadata.TypeDefinitions[sym.Metadata.Methods[CurrentMethodIndex].DeclaringType].GenericContainerIndex >= 0);
                Diagnostics.ShapeCounters.Hit(
                    $"rgctx-no-marker-entry:register{(entryInRegister ? "yes" : "no")}:slot{(entryInSlot ? "yes" : "no")}"
                    + $":caller-generic{(callerGeneric ? "yes" : "no")}");
            }
            // Ceiling detail: what actually occupies each argument position, so the
            // next marker-location proof targets a measured shape, not a guess.
            if (Diagnostics.ShapeCounters.Enabled)
            {
                Diagnostics.ShapeCounters.Hit(
                    $"rgctx-no-marker-target:{helperMap?.KindOf(target) ?? Runtime.RuntimeHelperKind.Unknown}");
                for (var i = 0; i < 8; i++)
                {
                    Expr? arg = null;
                    if (i < 4) ArgumentLocations.TryReadHelperArg(regs, i, out arg);
                    else arg = regs.GetSlot(regs.SlotKey(8L * i));
                    var argShape = arg switch
                    {
                        null => "none",
                        MarkerExpr m => $"Marker:{m.Marker}",
                        _ => $"{arg.GetType().Name}/{arg.Kind}",
                    };
                    Diagnostics.ShapeCounters.Hit($"rgctx-no-marker-arg:pos{i}:{argShape}");
                }
            }
            return Decline("no-marker");
        }
        int methodIndex, specIndex;
        if (usage.Kind == Registration.MetadataUsageKind.MethodDef)
        {
            methodIndex = usage.Index;
            specIndex = -1;
        }
        else
        {
            specIndex = usage.Index;
            if ((uint)specIndex >= (uint)sym.Registration.MethodSpecs.Count) return false;
            methodIndex = sym.Registration.MethodSpecs[specIndex].MethodDefinitionIndex;
        }
        if ((uint)methodIndex >= (uint)sym.Metadata.Methods.Length) return Decline("bad-method");
        if (specIndex < 0 && sym.Metadata.Methods[methodIndex].GenericContainerIndex >= 0) return Decline("open-definition");
        var shape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
            methodIndex, specIndex);
        if (shape.HasReturnBuffer) return Decline("return-buffer");
        // An open instantiation (type argument is an enclosing generic parameter) cannot be bound
        // by inference at the emitted call site; keep the opaque native call there.
        if (ContainsGenericParameter(shape.ReturnType) || shape.Parameters.Any(ContainsGenericParameter)) return Decline("generic-parameter");
        // The generic interface-dispatch helper takes the MethodInfo marker first, the interface TypeInfo
        // second and the receiver third; the helper itself has no parameter registers to forward.
        var interfaceDispatchLayout = interfaceTailLayout && !shape.IsStatic && shape.Parameters.Count == 0;
        if (!interfaceDispatchLayout && markerPos != (shape.IsStatic ? 0 : 1) + shape.Parameters.Count) return Decline($"marker-position:pos{markerPos}:params{shape.Parameters.Count}:static{(shape.IsStatic ? 1 : 0)}");
        if (shape.Parameters.Any(p => Expr.KindOf(p) is ValueKind.R4 or ValueKind.R8)) return Decline("float-parameter");
        Expr? receiver = null;
        GenericInstanceTypeSignature? emitInterface = null;
        if (!shape.IsStatic)
        {
            var recvPos = interfaceDispatchLayout ? 2 : 0;
            if (!ArgumentLocations.TryReadHelperArg(regs, recvPos, out var recvArg)) return false;
            receiver = DeriveLabeledReceiver(recvArg, interfaceDispatchLayout);
            if (receiver is null) return false;
            var recvType = receiver is AddressExpr { Target: var recvTarget } ? recvTarget.Type : receiver.Type;
            if (recvType is ByReferenceTypeSignature recvByRef) recvType = recvByRef.BaseType;
            var recvDef = emitter.Mem.TypeDefOf(recvType);
            var declDef = sym.Metadata.Methods[methodIndex].DeclaringType;
            if (recvDef != declDef && !emitter.Mem.IsStrictDerivedFrom(recvDef, declDef))
            {
                // Shared generic code inlined the thunk's receiver already cast to the dispatched
                // interface; resolve slot 0 of that interface and emit its call on the interface receiver.
                if (!interfaceDispatchLayout || interfaceMarker is null || recvType is null) return false;
                var ifaceType = interfaceMarker.ResolvedType;
                if (ifaceType is null && interfaceMarker.Usage is { Kind: Registration.MetadataUsageKind.TypeInfo } iu)
                    ifaceType = emitter.Stubs.ToSig(emitter.Module, iu.Index);
                if (ifaceType is null) return false;
                var ifaceDef = emitter.Mem.TypeDefOf(ifaceType);
                if ((uint)ifaceDef >= (uint)sym.Metadata.TypeDefinitions.Length
                    || (sym.Metadata.TypeDefinitions[ifaceDef].Flags & (uint)System.Reflection.TypeAttributes.Interface) == 0)
                    return false;
                var ifaceDefRec = sym.Metadata.TypeDefinitions[ifaceDef];
                var slot = VTableResolver.Resolve(sym.Metadata, ifaceDef, 0, sym.Registration, sym.Names);
                var ifaceMethod = slot?.MethodIndex ?? (ifaceDefRec.MethodCount > 0 ? ifaceDefRec.MethodStart : -1);
                var ifaceSpec = slot?.SpecIndex ?? -1;
                if ((uint)ifaceMethod >= (uint)sym.Metadata.Methods.Length) return false;
                var ifaceArgs = (ifaceType as GenericInstanceTypeSignature)?.TypeArguments.ToArray();
                var ifaceShape = MethodShape.Create(sym.Metadata, sym.Registration, emitter.Stubs, emitter.Mem, emitter.Module,
                    ifaceMethod, ifaceSpec, classArgsOverride: ifaceArgs);
                var comparer = SignatureComparer.Default;
                if (ifaceShape.IsStatic || ifaceShape.HasReturnBuffer
                    || ifaceShape.Parameters.Count != shape.Parameters.Count
                    || !ifaceShape.Parameters.SequenceEqual(shape.Parameters, comparer)
                    || !comparer.Equals(ifaceShape.ReturnType, shape.ReturnType)
                    || ContainsGenericParameter(ifaceShape.ReturnType)
                    || ifaceShape.Parameters.Any(ContainsGenericParameter)
                    || !(comparer.Equals(recvType, ifaceType) || recvDef == ifaceDef
                        || emitter.Mem.IsStrictDerivedFrom(recvDef, ifaceDef)))
                    return false;
                if (!comparer.Equals(recvType, ifaceType)) receiver = new InterfaceCastExpr(receiver, ifaceType);
                methodIndex = ifaceMethod;
                specIndex = ifaceSpec;
                emitInterface = ifaceType as GenericInstanceTypeSignature;
            }
            else if (shape.DeclaringIsValueType
                && receiver is LocalExpr or ArgExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
                receiver = new AddressExpr(receiver);
        }
        if (!emitter.Emit(ctx, methodIndex, specIndex, receiver, emitInterface, null)) return false;
        Elided++;
        return true;
    }

    private static bool ContainsGenericParameter(TypeSignature? type) => type switch
    {
        GenericParameterSignature => true,
        GenericInstanceTypeSignature generic => generic.TypeArguments.Any(ContainsGenericParameter),
        SzArrayTypeSignature array => ContainsGenericParameter(array.BaseType),
        ByReferenceTypeSignature byRef => ContainsGenericParameter(byRef.BaseType),
        PointerTypeSignature pointer => ContainsGenericParameter(pointer.BaseType),
        _ => false,
    };

    internal static Expr DeriveLabeledFieldReceiver(FieldExpr field, bool interfaceDispatchLayout) =>
        interfaceDispatchLayout && field.Kind == ValueKind.Ref
            ? field
            : new AddressExpr(field);

    /// <summary>The managed receiver behind a thunk's first argument: the value itself, or the field at
    /// <c>base + offset</c> when the thunk received the field's address (<c>this + 8</c> for a builder field).</summary>
    private Expr? DeriveLabeledReceiver(Expr arg, bool interfaceDispatchLayout)
    {
        while (arg is ConvExpr conv) arg = conv.Operand;
        switch (arg)
        {
            case FieldExpr field:
                return field.Kind == ValueKind.Ref ? field : DeriveLabeledFieldReceiver(field, interfaceDispatchLayout);
            case AddressExpr { Target: FieldExpr }:
                return arg;
            case AddressExpr { Target: LocalExpr local }:
                return local;
            case AddressExpr { Target: ArgExpr thisArg }:
                return thisArg;
            case ArgExpr or LocalExpr:
                return arg;
            case BinaryExpr bin when bin.Op == CilOpCodes.Add:
            {
                Expr? baseExpr = null;
                long offset = 0;
                if (bin.Right is ConstExpr { Value: var rightConst } && bin.Left is not ConstExpr)
                {
                    baseExpr = bin.Left;
                    offset = rightConst;
                }
                else if (bin.Left is ConstExpr { Value: var leftConst } && bin.Right is not ConstExpr)
                {
                    baseExpr = bin.Right;
                    offset = leftConst;
                }
                if (baseExpr is null || offset < 0) return null;
                while (baseExpr is ConvExpr convBase) baseExpr = convBase.Operand;
                if (baseExpr is AddressExpr { Target: var addrTarget }) baseExpr = addrTarget;
                if (emitter.Mem.ResolveFieldAddress(baseExpr, offset) is AddressExpr fieldAddress)
                    return fieldAddress;
                if (baseExpr.Type is null) return null;
                var ownerType = baseExpr.Type is ByReferenceTypeSignature byRef ? byRef.BaseType : baseExpr.Type;
                var td = emitter.Mem.TypeDefOf(ownerType);
                if (td < 0) return null;
                foreach (var f in emitter.Mem.FieldsOf(td))
                {
                    if (f.IsStatic || f.Offset != offset) continue;
                    return emitter.Mem.FieldRef(f, ownerType) is { } fr
                        ? DeriveLabeledFieldReceiver(new FieldExpr(baseExpr, fr, emitter.Mem.FieldType(f, ownerType)), interfaceDispatchLayout)
                        : null;
                }
                return null;
            }
            default:
                return null;
        }
    }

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
