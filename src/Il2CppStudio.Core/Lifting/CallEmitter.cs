using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Emits CIL for calls whose target is a known metadata method (direct, generic instance or vtable slot).</summary>
public sealed class CallEmitter(
    GlobalMetadata md, Il2CppRegistration reg, StubAssemblyBuilder stubs, ModuleDefinition module,
    MemoryResolver mem, RegisterTracker regs, StructSlotTable slots, StructBinder binder)
{
    private static readonly Register[] Win64Volatile = [Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10, Register.R11,
        Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3, Register.XMM4, Register.XMM5];

    /// <summary>System V: RSI/RDI and every XMM register are caller-saved as well.</summary>
    private static readonly Register[] SysVVolatile = [Register.RAX, Register.RCX, Register.RDX, Register.RSI, Register.RDI, Register.R8, Register.R9,
        Register.R10, Register.R11, Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3, Register.XMM4, Register.XMM5, Register.XMM6,
        Register.XMM7, Register.XMM8, Register.XMM9, Register.XMM10, Register.XMM11, Register.XMM12, Register.XMM13, Register.XMM14, Register.XMM15];

    private static readonly Register[] Win32Volatile = [Register.RAX, Register.RCX, Register.RDX, Register.ST0, Register.ST1,
        Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3, Register.XMM4, Register.XMM5, Register.XMM6, Register.XMM7];

    /// <summary>Declaring typedef of the method currently being lifted (used to distinguish <c>base.M()</c> from <c>this.M()</c>).</summary>
    public int CurrentTypeDef { get; init; } = -1;

    internal MemoryResolver Mem => mem;
    internal StructSlotTable Slots => slots;

    /// <summary>Registers a call clobbers under the active calling convention.</summary>
    public static Register[] Volatile => ArgumentLocations.Abi switch
    {
        NativeAbi.SysV => SysVVolatile,
        NativeAbi.Win32 => Win32Volatile,
        _ => Win64Volatile,
    };

    /// <summary>Emits the call; returns false if the target cannot be referenced (caller falls back).</summary>
    public bool Emit(EmitContext ctx, int methodIndex, int specIndex, Expr? explicitThis) =>
        Emit(ctx, methodIndex, specIndex, explicitThis, null, null);

    internal bool Emit(EmitContext ctx, int methodIndex, int specIndex, Expr? explicitThis,
        GenericInstanceTypeSignature? interfaceType, IReadOnlyList<Expr>? forwardedArguments,
        StackAddrPlaceholder? explicitReturnBuffer = null)
    {
        if (methodIndex < 0 && specIndex >= 0 && specIndex < reg.MethodSpecs.Count) methodIndex = reg.MethodSpecs[specIndex].MethodDefinitionIndex;
        if ((uint)methodIndex >= (uint)md.Methods.Length) return false;
        specIndex = ExactInstantiation(methodIndex, specIndex, out var methodInfo);
        var target = stubs.MethodRefFor(module, methodIndex, specIndex);
        if (target is null) return false;
        var shape = MethodShape.Create(md, reg, stubs, mem, module, methodIndex, specIndex,
            classArgsOverride: interfaceType?.TypeArguments.ToArray());
        var exactRgctxSignature = false;
        // A closed instantiation argument equal to the declared constraint bound of the
        // parameter it fills is the canonical shared spec's placeholder, not a concrete
        // choice: it must not lock in via the exact path either, since receiver rebinding
        // (or the caller's own parameter) is the evidence that recovers the real argument.
        bool HasBoundErasure(int containerIndex, TypeSignature[] args) =>
            args.Select((arg, i) => mem.IsConstraintBoundErasure(arg, containerIndex, i)).Any(b => b);
        var declaringContainer = (uint)methodIndex < (uint)md.Methods.Length
            ? md.TypeDefinitions[md.Methods[methodIndex].DeclaringType].GenericContainerIndex : -1;
        var methodContainer = (uint)methodIndex < (uint)md.Methods.Length ? md.Methods[methodIndex].GenericContainerIndex : -1;
        if (interfaceType is null && ArgumentLocations.Abi == NativeAbi.Win64
            && mem.CloseRgctxCall(methodInfo, methodIndex, CurrentTypeDef) is { } closed
            // An erased argument in the closed instantiation (canonical object spec) must not
            // lock in via the exact path: receiver rebinding below can still recover it.
            && !closed.Class.Any(MemoryResolver.IsErasedArgumentAllowCallerParameters) && !closed.Method.Any(MemoryResolver.IsErasedArgumentAllowCallerParameters)
            && !HasBoundErasure(declaringContainer, closed.Class) && !HasBoundErasure(methodContainer, closed.Method)
            && (target is MethodSpecification inst ? inst.Method : target) is IMethodDefOrRef declaration)
        {
            var candidate = MethodShape.Create(md, reg, stubs, mem, module, methodIndex, specIndex,
                classArgsOverride: closed.Class, methodArgsOverride: closed.Method);
            var owner = closed.Class.Length > 0 ? stubs.TypeRefFor(module, md.Methods[methodIndex].DeclaringType) : null;
            var difference = Win64LayoutDifference(shape, candidate, mem);
            if (ShapeCounters.Enabled)
                ShapeCounters.Hit("generic-abi:context:" + (closed.Class.Length != 0 && owner is null ? "missing-owner" : difference ?? "same"));
            if ((closed.Class.Length == 0 || owner is not null) && difference is null)
            {
                var rebound = owner is null ? declaration
                    : new MemberReference(new TypeSpecification(new GenericInstanceTypeSignature(owner,
                        candidate.DeclaringIsValueType, closed.Class)), declaration.Name, declaration.Signature);
                target = closed.Method.Length == 0 ? rebound
                    : new MethodSpecification(rebound, new GenericInstanceMethodSignature(closed.Method));
                shape = candidate;
                exactRgctxSignature = true;
            }

        }
        if (interfaceType is not null)
            target = new MemberReference(new TypeSpecification(interfaceType), target.Name, target.Signature as MethodSignature);
        shape.EnsureAbiSupported(mem);
        ArgumentLocations.Layout(shape.FloatLayout(mem),
            ArgumentLocations.Abi == NativeAbi.SysV ? shape.SysVLayout(mem) : null,
            ArgumentLocations.Abi == NativeAbi.Win32 ? shape.Win32Layout(mem) : null);

        var retPtr = shape.HasReturnBuffer ? explicitReturnBuffer ?? ArgumentLocations.Read(regs, 0, false) : null;
        var thisValue = shape.IsStatic ? null : explicitThis ?? ArgumentLocations.Read(regs, shape.ThisPosition, false);

        thisValue = PointerReceiver(thisValue, shape, target) ?? thisValue;
        var stackOwner = thisValue is StackAddrPlaceholder stack
            && target.DeclaringType is TypeSpecification { Signature: GenericInstanceTypeSignature sharedOwner }
            ? binder.CopiedGenericOwner(stack.Key, sharedOwner) : null;
        if (interfaceType is null && !exactRgctxSignature && (RebindReceiverGeneric(ref target, ref shape, thisValue, md, reg, stubs, mem, module, methodIndex, specIndex, stackOwner)
            || RebindStaticOwner(ref target, ref shape, methodIndex, specIndex)))
        {
            shape.EnsureAbiSupported(mem);
            ArgumentLocations.Layout(shape.FloatLayout(mem),
                ArgumentLocations.Abi == NativeAbi.SysV ? shape.SysVLayout(mem) : null,
                ArgumentLocations.Abi == NativeAbi.Win32 ? shape.Win32Layout(mem) : null);
            retPtr = shape.HasReturnBuffer ? explicitReturnBuffer ?? ArgumentLocations.Read(regs, 0, false) : null;
            thisValue = shape.IsStatic ? null : explicitThis ?? ArgumentLocations.Read(regs, shape.ThisPosition, false);
            thisValue = PointerReceiver(thisValue, shape, target) ?? thisValue;
        }

        if (thisValue is StackAddrPlaceholder slot
            && target.DeclaringType is TypeSpecification { Signature: GenericInstanceTypeSignature nullable }
            && nullable.GenericType.FullName == "System.Nullable`1"
            && target.Name == ".ctor" && shape.Parameters.Count == 1)
        {
            EmitParameter(ctx, shape.Parameters[0], shape.FirstParameterPosition);
            ctx.IL.Add(CilOpCodes.Newobj, target);
            var size = mem.ValueSize(nullable);
            for (var k = slot.Key; k < slot.Key + size; k++) regs.ClearSlot(k, "nullable-ctor");
            var local = slots.GetOrCreate(slot.Key, nullable, size, isMutableLvalue: true);
            ctx.IL.Add(CilOpCodes.Stloc, local);
            regs.SetSlotLocal(slot.Key, local);
            regs.ClobberVolatiles(Volatile, clearOutBuffers: false);
            return true;
        }

        // object_new(klass) followed by klass::.ctor(obj, …) → newobj .ctor(…)
        if (thisValue is NewObjExpr { IsMaterialized: false } inlined && md.GetString(md.Methods[methodIndex].NameIndex) == ".ctor"
            && DelegateCtorFor(inlined, target) is null
            && inlined.Definition is not null && stubs.GetMethodDef(methodIndex)?.DeclaringType != inlined.Definition)
        {
            // Base .ctor on a fresh object: the derived constructor was inlined. Materialize the
            // uninitialized allocation, then run the base constructor with its real arguments.
            var inlinedLocal = inlined.Materialize(ctx);
            inlinedLocal.Emit(ctx);
            for (var i = 0; i < shape.Parameters.Count; i++) EmitParameter(ctx, shape.Parameters[i], shape.FirstParameterPosition + i);
            ctx.IL.Add(CilOpCodes.Call, target);
            regs.ClobberVolatiles(Volatile, clearOutBuffers: false);
            return true;
        }
        if (thisValue is NewObjExpr { IsMaterialized: false } pending2 && md.GetString(md.Methods[methodIndex].NameIndex) == ".ctor")
        {
            var pending = pending2;
            for (var i = 0; i < shape.Parameters.Count; i++) EmitParameter(ctx, shape.Parameters[i], shape.FirstParameterPosition + i);
            var ctorTarget = DelegateCtorFor(pending, target) ?? target;
            if (pending.Type is GenericInstanceTypeSignature pgi
                && (ctorTarget.DeclaringType is not TypeSpecification { Signature: var cts } || !SignatureComparer.Default.Equals(cts, pgi)))
            {
                ctorTarget = new MemberReference(new TypeSpecification(pgi), ctorTarget.Name, ctorTarget.Signature as MethodSignature);
            }
            ctx.IL.Add(CilOpCodes.Newobj, ctorTarget);
            StoreConstructedObject(ctx, pending);
            return true;
        }

        if (thisValue is not null) EmitThis(ctx, shape, target, thisValue);
        var argumentStart = ctx.IL.Count;
        for (var i = 0; i < shape.Parameters.Count; i++)
            EmitParameter(ctx, shape.Parameters[i], shape.FirstParameterPosition + i, forwardedArguments?[i], exactRgctxSignature);

        var isBaseCall = explicitThis is null
            && thisValue is ArgExpr { Parameter.Index: -1 }
            && !shape.IsStatic && !shape.DeclaringIsValueType
            && CurrentTypeDef >= 0
            && md.Methods[methodIndex].DeclaringType != CurrentTypeDef
            && ((md.Methods[methodIndex].Flags & 0x0040) != 0 || target.Name == ".ctor")
            && mem.IsStrictDerivedFrom(CurrentTypeDef, md.Methods[methodIndex].DeclaringType);
        var useCallvirt = !shape.IsStatic && !shape.DeclaringIsValueType && !isBaseCall;
        if (!shape.IsStatic || !RvaArrayInitializer.TryEmit(ctx, target, argumentStart))
            ctx.IL.Add(useCallvirt ? CilOpCodes.Callvirt : CilOpCodes.Call, target);
        regs.ClobberVolatiles(Volatile, clearOutBuffers: false);
        StoreResult(ctx, shape, retPtr);
        return true;
    }

    internal static string? Win64LayoutDifference(MethodShape original, MethodShape candidate, MemoryResolver memory)
    {
        if (original.HasReturnBuffer != candidate.HasReturnBuffer) return "return-buffer";
        if (!original.HasReturnBuffer && MethodShape.IsFloat(original.ReturnType) != MethodShape.IsFloat(candidate.ReturnType))
            return "return-class";
        if (!original.FloatLayout(memory).SequenceEqual(candidate.FloatLayout(memory))) return "argument-class";
        return original.Parameters.Zip(candidate.Parameters).Any(pair =>
            MethodShape.PassedByPointer(pair.First, memory) != MethodShape.PassedByPointer(pair.Second, memory))
            ? "indirect-argument" : null;
    }

    internal static bool IsDelegateConstructor(MethodDefinition? method) =>
        method is { IsConstructor: true, IsStatic: false,
            DeclaringType.BaseType.FullName: "System.MulticastDelegate",
            Signature.ParameterTypes: [var target, var pointer] }
        && target.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
        && pointer.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I;

    internal bool EmitInterfaceDelegate(EmitContext ctx, NewObjExpr pending, Expr receiver, int methodIndex)
    {
        var memberDef = stubs.GetMethodDef(methodIndex);
        if (memberDef is not { IsVirtual: true, IsStatic: false, IsPublic: true, GenericParameters.Count: 0 }
            || pending.Definition?.Methods.FirstOrDefault(IsDelegateConstructor) is not { Signature: { } ctorSignature }
            || stubs.MethodRefFor(module, methodIndex) is not { } member)
            return false;

        var delegateType = mem.TypeDefOf(pending.Type);
        if (delegateType < 0) return false;
        var def = md.TypeDefinitions[delegateType];
        var invokeIndex = -1;
        for (var i = def.MethodStart; i < def.MethodStart + def.MethodCount; i++)
            if (md.GetString(md.Methods[i].NameIndex) == "Invoke") { invokeIndex = i; break; }
        if (invokeIndex < 0) return false;

        var signature = MethodShape.Create(md, reg, stubs, mem, module, methodIndex, -1);
        var invoke = MethodShape.Create(md, reg, stubs, mem, module, invokeIndex, -1,
            classArgsOverride: (pending.Type as GenericInstanceTypeSignature)?.TypeArguments.ToArray());
        var comparer = SignatureComparer.Default;
        if (!comparer.Equals(signature.ReturnType, invoke.ReturnType)
            || !signature.Parameters.SequenceEqual(invoke.Parameters, comparer))
            return false;

        receiver.Emit(ctx);
        ctx.IL.Add(CilOpCodes.Dup);
        ctx.IL.Add(CilOpCodes.Ldvirtftn, member);
        ctx.IL.Add(CilOpCodes.Newobj, new MemberReference(pending.Type.ToTypeDefOrRef(), ".ctor", ctorSignature));
        StoreConstructedObject(ctx, pending);
        return true;
    }

    private void StoreConstructedObject(EmitContext ctx, NewObjExpr pending)
    {
        regs.ClobberVolatiles(Volatile, clearOutBuffers: false);
        var obj = regs.NewLocal(pending.Type);
        ctx.IL.Add(CilOpCodes.Stloc, obj);
        regs.ReplaceAll(pending, new LocalExpr(obj));
    }

    // A word loaded from a one-pointer struct is the pointer field when the callee
    // consumes it as the address of that exact value type. Its pointee also supplies
    // the class instantiation for shared generic methods.
    private Expr? PointerReceiver(Expr? receiver, MethodShape shape, IMethodDescriptor target)
    {
        if (!shape.DeclaringIsValueType || receiver is not (FieldExpr or LocalExpr or ArgExpr or StaticFieldExpr)
            || receiver.Type is not { IsValueType: true } carrier || receiver.Kind != ValueKind.Struct)
            return null;
        var owner = md.Methods[shape.MethodIndex].DeclaringType;
        var td = mem.TypeDefOf(carrier);
        if (td < 0 || td == owner || mem.ValueSize(carrier) != mem.PointerSize) return null;
        var fields = mem.FieldsOf(td, carrier).Where(f => !f.IsStatic).ToArray();
        if (fields is [var field] && mem.FieldType(field, carrier) is PointerTypeSignature ptr
            && mem.TypeDefOf(ptr.BaseType) == owner && mem.FieldRef(field, carrier) is { } member)
            return new FieldExpr(receiver, member, ptr);
        if (ArgumentLocations.Abi != NativeAbi.Win64 || !mem.RecoverStructMemory || receiver is not ArgExpr argument
            || target.DeclaringType is not ITypeDefOrRef declaringType) return null;
        var declaringSignature = declaringType is TypeSpecification specification
            ? specification.Signature : declaringType.ToTypeSignature(true);
        return declaringSignature is null ? null : mem.ProjectPointerCarrier(argument, declaringSignature);
    }

    private void EmitThis(EmitContext ctx, MethodShape shape, IMethodDescriptor target, Expr value)
    {
        var declTd = md.Methods[shape.MethodIndex].DeclaringType;
        var declRef = stubs.TypeRefFor(module, declTd);
        if (declRef is null) { value.Emit(ctx); return; }
        var targetDecl = target is MethodSpecification ms ? ms.Method?.DeclaringType : target.DeclaringType;
        var declSig = targetDecl is TypeSpecification { Signature: { } specSig }
            ? specSig
            : declRef.ToTypeSignature(shape.DeclaringIsValueType);
        if (!shape.DeclaringIsValueType && declSig.FullName == "System.Enum" && value is StackAddrPlaceholder sp
            && regs.GetSlot(sp.Key) is MarkerExpr { Marker: MarkerKind.TypeInfo, Usage: { Kind: MetadataUsageKind.TypeInfo } eu }
            && regs.GetSlot(sp.Key + mem.ObjectHeaderSize) is { } enumVal && stubs.ToSig(module, eu.Index) is { } enumSig)
        {
            Expr.EmitAs(ctx, enumVal, enumSig);
            ctx.IL.Add(CilOpCodes.Box, enumSig.ToTypeDefOrRef());
            return;
        }
        if (shape.DeclaringIsValueType)
        {
            if (mem.RecoverStructMemory && mem.ResolveThisFieldAddress(value, declSig) is { } fieldAddress)
                value = fieldAddress;
            // A by-ref carrier and its first field share an address. Preserve the field's type for the instance call.
            if (mem.RecoverStructMemory && value is (ArgExpr or LocalExpr)
                && value.Type is ByReferenceTypeSignature { BaseType: { IsValueType: true } carrier }
                && !SignatureComparer.Default.Equals(carrier, declSig)
                && mem.Load(value, null, 1, 0, mem.ValueSize(declSig)) is FieldExpr { Type: { } fieldType } field
                && SignatureComparer.Default.Equals(fieldType, declSig))
                value = new AddressExpr(field);
            // A native address at the start of a nullable may have bound to its flag. The method takes
            // the enclosing value as its receiver, which begins at that same address.
            if (declSig is GenericInstanceTypeSignature nullable && nullable.GenericType.FullName == "System.Nullable`1"
                && value is AddressExpr { Target: FieldExpr { Field.Name.Value: "hasValue" } flag }
                && flag.Instance.Type is { } storageType && SignatureComparer.Default.Equals(storageType, declSig)
                && mem.StructField(flag.Instance, declTd, 0, desiredSize: 1) is FieldExpr { Field.Name.Value: "hasValue" })
                value = new AddressExpr(flag.Instance);
            binder.BindAddress(ctx, value, declSig).Emit(ctx);
            return;
        }
        if (value is ConstExpr { Value: 0 }) { ctx.IL.Add(CilOpCodes.Ldnull); return; }
        value.Emit(ctx);
        if (value.Kind != ValueKind.Ref) Expr.Convert(ctx, value.Kind, ValueKind.Ref, declSig, value.Type);
    }

    private void EmitParameter(EmitContext ctx, TypeSignature type, int position, Expr? forwardedArgument = null, bool exactRgctxSignature = false)
    {
        if (type is ByReferenceTypeSignature byRef)
        {
            var ptr = ArgumentLocations.Read(regs, position, false);
            var bound = (mem.RecoverStructMemory || exactRgctxSignature) && mem.ResolveByRefFieldAddress(ptr, byRef.BaseType) is { } fieldAddress
                ? fieldAddress
                : Expr.KindOf(byRef.BaseType) == ValueKind.Struct || ptr is StackAddrPlaceholder
                ? binder.BindAddress(ctx, ptr, byRef.BaseType)
                : ptr;
            bound.Emit(ctx);
            return;
        }
        if (MethodShape.PassedByPointer(type, mem))
        {
            var value = binder.BindValue(ctx, ArgumentLocations.Read(regs, position, false), type);
            Expr.EmitAs(ctx, value, type);
            return;
        }
        if (ArgumentLocations.Abi == NativeAbi.SysV && type is not ByReferenceTypeSignature && Expr.KindOf(type) == ValueKind.Struct)
        {
            var spec = MethodShape.ClassifySysVEightbytes(type, mem);
            var argSlots = ArgumentLocations.LocateAll(position, spec);
            var chunks = argSlots.Select(s => ArgumentLocations.ReadSlot(regs, s, position)).ToList();
            if (chunks.Count == 1 && chunks[0] is StackAddrPlaceholder sp && spec.StackOnly)
                binder.BindValue(ctx, sp, type).Emit(ctx);
            else
                EmitStructFromChunks(ctx, type, chunks, mem, regs);
            return;
        }
        if (ArgumentLocations.Abi == NativeAbi.Win32 && type is not ByReferenceTypeSignature && Expr.KindOf(type) == ValueKind.Struct)
        {
            var argSlots = ArgumentLocations.LocateAll(position);
            var wordIdx = argSlots.Count > 0 ? argSlots[0].StackIndex : position;
            var rawSlot = regs.GetSlot(regs.SlotKey(4L * wordIdx));
            if (type.FullName == "System.RuntimeTypeHandle"
                && rawSlot is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu }
                && stubs.ToSig(module, tu.Index) is { } typeSig)
            {
                ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(typeSig));
                return;
            }
            if (type.FullName == "System.RuntimeFieldHandle"
                && rawSlot is MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { Kind: MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva } fu }
                && mem.ResolveFieldRefDescriptor(fu.Index) is { } fieldRef)
            {
                ctx.IL.Add(CilOpCodes.Ldtoken, fieldRef);
                return;
            }
            var bound = binder.BindValue(ctx, new StackAddrPlaceholder(regs.SlotKey(4L * wordIdx)), type);
            Expr.EmitAs(ctx, bound, type);
            return;
        }
        var v = forwardedArgument ?? ArgumentLocations.Read(regs, position, MethodShape.IsFloat(type));
        if (v is NativeExpr { Producer: "stack-arg" })
            ShapeCounters.Hit(
                $"stack-arg-consumer:pos{Math.Min(position, 12)}:typekind={Expr.KindOf(type)}"
                + $":typeform={(type is GenericInstanceTypeSignature ? "generic-instance" : type.IsValueType ? "struct" : type.ElementType.ToString())}"
                + $":typesize{Math.Min(mem.ValueSize(type), 64)}");
        if (v is StructChunkExpr { Offset: 0 } c && Expr.KindOf(type) == ValueKind.Struct) v = c.Source;
        // Type.GetTypeFromHandle(RuntimeTypeHandle): an Il2CppType* marker becomes ldtoken <Type>.
        if (type.FullName == "System.RuntimeTypeHandle" && v is MarkerExpr { Marker: MarkerKind.Il2CppType, Usage: { Kind: MetadataUsageKind.Il2CppType } tu2 }
            && stubs.ToSig(module, tu2.Index) is { } typeSig2)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, Expr.TypeToken(typeSig2));
            return;
        }
        // RuntimeHelpers.InitializeArray(..., RuntimeFieldHandle): FieldInfo/FieldRva marker becomes ldtoken <Field>.
        if (type.FullName == "System.RuntimeFieldHandle"
            && v is MarkerExpr { Marker: MarkerKind.FieldInfo, Usage: { Kind: MetadataUsageKind.FieldInfo or MetadataUsageKind.FieldRva } fu2 }
            && mem.ResolveFieldRefDescriptor(fu2.Index) is { } fieldRef2)
        {
            ctx.IL.Add(CilOpCodes.Ldtoken, fieldRef2);
            return;
        }
        // Windows x64 passes small structs (<= 8 bytes) in a GPR: Vector2 via unpcklps/movsd, InputBinding/SimulatedKeyState via packed ints or constants.
        if (Expr.KindOf(type) == ValueKind.Struct && !MethodShape.PassedByPointer(type, mem)
            && (v is PackedFloatsExpr or PackedIntsExpr or PackedBytesExpr
                || (v is ConstExpr && mem.ValueSize(type) <= 8)
                || (v.Kind is ValueKind.I4 or ValueKind.I8 && mem.ValueSize(type) <= 8 && (v.Type is null || !SignatureComparer.Default.Equals(v.Type, type)) && CanUnpackScalarStruct(type, mem))))
        {
            EmitStructFromChunks(ctx, type, [v], mem, regs);
            return;
        }
        // Delegate constructors take (object target, IntPtr method): a MethodInfo* marker becomes ldftn.
        if (Expr.KindOf(type) == ValueKind.Native && v is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { } u } && FunctionPointer(u) is { } fn)
        {
            ctx.IL.Add(CilOpCodes.Ldftn, fn);
            return;
        }
        if (Expr.KindOf(type) is ValueKind.I4 or ValueKind.R4 && v.Kind == ValueKind.Struct && v.Type is not null
            && mem.TypeDefOf(v.Type) is var argTd and >= 0
            && mem.ValueSize(type) is var targetSize
            && mem.StructField(v, argTd, 0, desiredSize: targetSize) is { Type: not null } argF0
            && mem.ValueSize(argF0.Type) == targetSize)
        {
            v = argF0;
        }
        Expr.EmitAs(ctx, v, type);
    }

    /// <summary>
    /// Shared generic code (e.g. GetComponent&lt;object&gt; used for every reference T) receives the exact
    /// instantiation as its hidden trailing <c>const MethodInfo*</c> argument. When that argument is a method-spec
    /// marker of the same method definition, it identifies the real type arguments (GetComponent&lt;NavMeshAgent&gt;).
    /// </summary>
    private int ExactInstantiation(int methodIndex, int specIndex, out MarkerExpr? methodInfo)
    {
        methodInfo = null;
        var baseShape = MethodShape.Create(md, reg, stubs, mem, module, methodIndex, specIndex);
        ArgumentLocations.Layout(baseShape.FloatLayout(mem),
            ArgumentLocations.Abi == NativeAbi.SysV ? baseShape.SysVLayout(mem) : null,
            ArgumentLocations.Abi == NativeAbi.Win32 ? baseShape.Win32Layout(mem) : null);
        var position = baseShape.FirstParameterPosition + baseShape.Parameters.Count;
        var trailing = ArgumentLocations.Read(regs, position, false);

        if (trailing is MarkerExpr { Marker: MarkerKind.MethodInfo, Usage: { Kind: Registration.MetadataUsageKind.MethodRef } u2 } marker
            && (uint)u2.Index < (uint)reg.MethodSpecs.Count)
        {
            var specDef = reg.MethodSpecs[u2.Index].MethodDefinitionIndex;
            if (specDef == methodIndex)
            {
                methodInfo = marker;
                return mem.IsOpenMethodSpec(u2.Index) ? specIndex : u2.Index;
            }
            // The marker may name a related definition's spec (duplicate copies, or
            // a forwarding wrapper sharing the body) — the instantiation arguments
            // are global, so the marker spec still identifies this call's exact
            // instantiation when name, arity and namespace match and the marker's
            // instantiation carries no unbound generic parameters from another
            // context. The trailing MethodInfo is the one this call loaded, so it
            // belongs to this call by construction.
            if ((uint)specDef < (uint)md.Methods.Length)
            {
                var nameEq = md.GetString(md.Methods[specDef].NameIndex) == md.GetString(md.Methods[methodIndex].NameIndex);
                var paramEq = md.Methods[specDef].ParameterCount == md.Methods[methodIndex].ParameterCount;
                var nsEq = md.GetString(md.TypeDefinitions[md.Methods[specDef].DeclaringType].NamespaceIndex)
                    == md.GetString(md.TypeDefinitions[md.Methods[methodIndex].DeclaringType].NamespaceIndex);
                var arityEq = GenericArityOf(md.Methods[specDef].DeclaringType) == GenericArityOf(md.Methods[methodIndex].DeclaringType);
                if (nameEq && paramEq && nsEq && arityEq && !mem.IsOpenMethodSpec(u2.Index))
                    return u2.Index;
            }
        }
        return specIndex;
    }

    private int GenericArityOf(int typeDefIndex)
    {
        if ((uint)typeDefIndex >= (uint)md.TypeDefinitions.Length) return 0;
        var container = md.TypeDefinitions[typeDefIndex].GenericContainerIndex;
        return (uint)container < (uint)md.GenericContainers.Length ? md.GenericContainers[container].TypeArgc : 0;
    }

    internal StubAssemblyBuilder Stubs => stubs;
    internal ModuleDefinition Module => module;

    /// <summary>Static type of the receiver of an instance call, or null.</summary>
    public TypeSignature? ReceiverType()
    {
        var expr = ArgumentLocations.Abi == NativeAbi.Win32 ? Win32ThisCandidate() : regs.Get(ArgumentLocations.FirstIntRegister);
        return expr switch
        {
            NewObjExpr n => n.Type,
            AddressExpr a => a.Target.Type,
            // An add-adjusted field address (`lea rcx, [this+offset]` before a
            // struct field method call) is the field's type, proven by the
            // field layout, not the containing object's type.
            BinaryExpr { Op.Code: CilCode.Add, Left: var inner, Right: ConstExpr c }
                when mem.ResolveFieldAddress(inner is ConvExpr conv ? conv.Operand : inner, c.Value)
                    is AddressExpr { Target.Type: { } fieldType } => fieldType,
            BinaryExpr { Op.Code: CilCode.Sub, Left: var inner, Right: ConstExpr c }
                when mem.ResolveFieldAddress(inner is ConvExpr conv ? conv.Operand : inner, -c.Value)
                    is AddressExpr { Target.Type: { } fieldType } => fieldType,
            StackAddrPlaceholder sp when slots.TryFind(sp.Key, out var slotLocal, out var fieldOff) && fieldOff == 0 => slotLocal.VariableType,
            StackAddrPlaceholder sp when regs.GetSlot(sp.Key) is { Type: { } slotType } => slotType,
            StackAddrPlaceholder sp when regs.GetSlot(sp.Key) is StructChunkExpr { Offset: 0, Source.Type: { } chunkType } => chunkType,
            var e => e.Type,
        };
    }

    // A static method has no receiver to bind an open declaring type. A closed
    // argument of the exact parameter definition supplies every class argument
    // when the formal type uses them once each, in declaration order.
    private bool RebindStaticOwner(ref IMethodDescriptor target, ref MethodShape shape, int methodIndex, int specIndex)
    {
        if (!shape.IsStatic || target is MethodSpecification || target.Signature is not MethodSignature signature) return false;
        var declaring = target.DeclaringType switch
        {
            TypeSpecification { Signature: GenericInstanceTypeSignature gi } => gi.GenericType,
            ITypeDefOrRef declType and not TypeSpecification => declType,
            _ => null,
        };
        if (declaring is null) return false;
        var declTd = md.Methods[methodIndex].DeclaringType;
        var container = md.TypeDefinitions[declTd].GenericContainerIndex;
        if ((uint)container >= (uint)md.GenericContainers.Length) return false;
        var arity = md.GenericContainers[container].TypeArgc;
        if (arity == 0) return false;
        var def = md.Methods[methodIndex];
        for (var p = 0; p < def.ParameterCount; p++)
        {
            var formal = stubs.ToSig(module, md.Parameters[def.ParameterStart + p].TypeIndex);
            if (formal is not GenericInstanceTypeSignature formalGi || formalGi.TypeArguments.Count != arity) continue;
            var usesClassParams = true;
            for (var i = 0; i < arity; i++)
                if (formalGi.TypeArguments[i] is not GenericParameterSignature { ParameterType: GenericParameterType.Type } gp || gp.Index != i)
                { usesClassParams = false; break; }
            if (!usesClassParams) continue;
            var value = ArgumentLocations.Read(regs, shape.FirstParameterPosition + p, false);
            if (value.Type is not GenericInstanceTypeSignature actual
                || !SignatureComparer.Default.Equals(formalGi.GenericType, actual.GenericType)
                || HasOpenGenericParam(actual) || actual.TypeArguments.Count != arity) continue;
            var owner = new GenericInstanceTypeSignature(declaring, shape.DeclaringIsValueType, actual.TypeArguments);
            target = new MemberReference(new TypeSpecification(owner), target.Name, signature);
            shape = MethodShape.Create(md, reg, stubs, mem, module, methodIndex, specIndex, classArgsOverride: [.. actual.TypeArguments]);
            return true;
        }
        return false;
    }

    internal static bool RebindReceiverGeneric(
        ref IMethodDescriptor target, ref MethodShape shape, Expr? thisValue,
        GlobalMetadata md, Il2CppRegistration reg, StubAssemblyBuilder stubs, MemoryResolver mem,
        ModuleDefinition module, int methodIndex, int specIndex, TypeSignature? stackOwner = null)
    {
        if (shape.IsStatic) return false;
        var declTd = md.Methods[methodIndex].DeclaringType;
        var container = md.TypeDefinitions[declTd].GenericContainerIndex;
        bool Decline(string reason)
        {
            if (container >= 0 && ShapeCounters.Enabled) ShapeCounters.Hit("generic-receiver:declined:" + reason);
            return false;
        }

        if (thisValue is null) return Decline("missing");
        var baseMethod = target is MethodSpecification methodSpec ? methodSpec.Method : target;
        if (baseMethod?.Signature is not MethodSignature signature) return Decline("signature");
        var targetGen = baseMethod.DeclaringType is TypeSpecification { Signature: GenericInstanceTypeSignature instantiation }
            ? instantiation
            : null;
        var recvType = stackOwner ?? thisValue switch
        {
            NewObjExpr n => n.Type,
            AddressExpr a => a.Target.Type,
            _ => thisValue.Type,
        };
        if (recvType is PointerTypeSignature pointer && shape.DeclaringIsValueType) recvType = pointer.BaseType;
        if (recvType is null) return Decline("untyped");
        if (mem.InstantiateAgainstBase(recvType, declTd) is not { } matchingRecvGen) return Decline("owner");
        if (targetGen is null)
        {
            if ((uint)container >= (uint)md.GenericContainers.Length) return Decline("container");
            if (matchingRecvGen.TypeArguments.Count != md.GenericContainers[container].TypeArgc) return Decline("arity");
            if (HasOpenGenericParam(matchingRecvGen)) return Decline("open-owner");
        }
        else
        {
            if (HasOpenGenericParam(matchingRecvGen) && thisValue is not (ArgExpr { Parameter.Index: -1 } or NewObjExpr))
                return Decline("open-receiver");
            if (matchingRecvGen.TypeArguments.Count != targetGen.TypeArguments.Count) return Decline("arity");
            if (SignatureComparer.Default.Equals(targetGen, matchingRecvGen))
            {
                ShapeCounters.Hit("generic-receiver:unchanged");
                return false;
            }
        }

        var rebound = new MemberReference(new TypeSpecification(matchingRecvGen), baseMethod.Name, signature);
        target = target is MethodSpecification ms
            ? new MethodSpecification(rebound, ms.Signature)
            : rebound;
        var reboundShape = MethodShape.Create(md, reg, stubs, mem, module, methodIndex, specIndex, classArgsOverride: [.. matchingRecvGen.TypeArguments]);
        // Observe existing receiver rebinding decisions without treating a
        // matching register layout as evidence of method identity.
        if (ShapeCounters.Enabled)
        {
            ShapeCounters.Hit("generic-receiver:rebound:" + (stackOwner is not null ? "stack" : targetGen is null ? "open" : "shared"));
            if (ArgumentLocations.Abi == NativeAbi.Win64)
                ShapeCounters.Hit("generic-abi:receiver:" + (Win64LayoutDifference(shape, reboundShape, mem) ?? "same"));
        }
        shape = reboundShape;
        return true;
    }

    internal static bool HasOpenGenericParam(TypeSignature sig) => sig switch
    {
        GenericParameterSignature => true,
        GenericInstanceTypeSignature gi => gi.TypeArguments.Any(HasOpenGenericParam),
        TypeSpecificationSignature ts => HasOpenGenericParam(ts.BaseType),
        _ => false,
    };

    /// <summary>Static type of the receiver of an instance call, as a typedef index, or -1.</summary>
    public int ReceiverTypeDef()
    {
        var expr = ArgumentLocations.Abi == NativeAbi.Win32 ? Win32ThisCandidate() : regs.Get(ArgumentLocations.FirstIntRegister);
        return expr switch
        {
            NewObjExpr n => mem.TypeDefOf(n.Type),
            AddressExpr a => mem.TypeDefOf(a.Target.Type),
            StackAddrPlaceholder sp when slots.TryFind(sp.Key, out var slotLocal, out var fieldOff) && fieldOff == 0 => mem.TypeDefOf(slotLocal.VariableType),
            StackAddrPlaceholder sp when regs.GetSlot(sp.Key) is { Type: { } slotType } => mem.TypeDefOf(slotType),
            StackAddrPlaceholder sp when regs.GetSlot(sp.Key) is StructChunkExpr { Offset: 0, Source.Type: { } chunkType } => mem.TypeDefOf(chunkType),
            _ => mem.TypeDefOf(ReceiverType()),
        };
    }

    internal Expr Win32ThisCandidate()
    {
        var s0 = regs.GetSlot(regs.SlotKey(0));
        var s1 = regs.GetSlot(regs.SlotKey(4));
        var s1IsRealArg = s1 is not null
            && s1 is not ConstExpr { Value: 0 }
            && s1 is not MarkerExpr { Marker: MarkerKind.MethodInfo };
        // Only skip s0 as an sret buffer when s1 is a real receiver/arg (not trailing MethodInfo* = 0).
        if (s1IsRealArg && (s0 is null
            || (s0 is StackAddrPlaceholder sp && !slots.TryFind(sp.Key, out _, out _))
            || (s0 is StackAddrPlaceholder or AddressExpr
                && (s1 is StackAddrPlaceholder or AddressExpr || s1!.Kind == ValueKind.Ref))))
            return s1!;
        return s0 ?? new NativeExpr("win32_this") { Producer = "win32-this" };
    }

    /// <summary>
    /// MSVC folds every delegate constructor (all are <c>(object target, IntPtr method)</c>) into one function, so the
    /// call can resolve to e.g. <c>AsyncCallback..ctor</c> while the object being built is a <c>UnityAction&lt;string&gt;</c>.
    /// For delegate objects the constructor of the allocated type itself is used (same signature by definition).
    /// </summary>
    private IMethodDescriptor? DelegateCtorFor(NewObjExpr obj, IMethodDescriptor resolved)
    {
        // (object, native int) is the delegate constructor shape; no other constructor IL2CPP emits has it.
        if (resolved.Signature is not MethodSignature { ParameterTypes.Count: 2 } sig
            || sig.ParameterTypes[0].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
            || sig.ParameterTypes[1].ElementType != AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I) return null;
        if (resolved.DeclaringType is { } dt && dt.FullName == obj.Type.FullName) return null;
        return new AsmResolver.DotNet.MemberReference(obj.Type.ToTypeDefOrRef(), ".ctor", sig);
    }

    private IMethodDescriptor? FunctionPointer(Registration.MetadataUsage u) => u.Kind switch
    {
        Registration.MetadataUsageKind.MethodDef => stubs.MethodRefFor(module, u.Index),
        Registration.MetadataUsageKind.MethodRef when (uint)u.Index < (uint)reg.MethodSpecs.Count =>
            stubs.MethodRefFor(module, reg.MethodSpecs[u.Index].MethodDefinitionIndex, u.Index),
        _ => null,
    };

    private void StoreResult(EmitContext ctx, MethodShape shape, Expr? retPtr)
    {
        var ret = shape.ReturnType;
        if (Expr.KindOf(ret) == ValueKind.Void) return;
        if (shape.HasReturnBuffer)
        {
            StoreBufferedResult(ctx, ret, retPtr);
            return;
        }
        var result = regs.NewLocal(ret);
        ctx.IL.Add(CilOpCodes.Stloc, result);
        if (ArgumentLocations.Abi == NativeAbi.SysV && Expr.KindOf(ret) == ValueKind.Struct)
        {
            var retRegs = MethodShape.SysVReturnRegs(ret, mem);
            var classes = MethodShape.ClassifySysVEightbytes(ret, mem).Classes;
            var localExpr = new LocalExpr(result);
            for (var c = 0; c < retRegs.Length; c++)
                regs.Set(retRegs[c], MethodShape.SysVChunkExpr(localExpr, ret, c, classes[c], mem, module.CorLibTypeFactory));
            return;
        }
        var winRet = new LocalExpr(result);
        if (ArgumentLocations.Abi == NativeAbi.Win32 && Expr.KindOf(ret) == ValueKind.Struct && mem.ValueSize(ret) == 8)
        {
            if (mem.TryLoadFloatPair(new AddressExpr(winRet), 0) is PackedFloatsExpr rp)
            {
                regs.Set(Register.RAX, rp.Lane0);
                regs.Set(Register.RDX, rp.Lane1);
                return;
            }
            if (mem.TryLoadIntPair(new AddressExpr(winRet), 0) is PackedIntsExpr ip)
            {
                regs.Set(Register.RAX, ip.Lo);
                regs.Set(Register.RDX, ip.Hi);
                return;
            }
        }
        if (ArgumentLocations.Abi != NativeAbi.SysV && Expr.KindOf(ret) == ValueKind.Struct && mem.ValueSize(ret) == 8)
        {
            if (mem.TryLoadFloatPair(new AddressExpr(winRet), 0) is PackedFloatsExpr retPair)
            {
                regs.Set(Register.RAX, new PackedFloatsExpr(retPair.Lane0, retPair.Lane1, module.CorLibTypeFactory.Single, winRet));
                return;
            }
            if (mem.TryLoadIntPair(new AddressExpr(winRet), 0) is PackedIntsExpr intPair)
            {
                regs.Set(Register.RAX, new PackedIntsExpr(intPair.Lo, intPair.Hi, winRet));
                return;
            }
        }
        var retReg = MethodShape.IsFloat(ret)
            ? (ArgumentLocations.Abi == NativeAbi.Win32 ? Register.ST0 : Register.XMM0)
            : Register.RAX;
        regs.Set(retReg, winRet);
    }

    internal void StoreBufferedResult(EmitContext ctx, TypeSignature type, Expr? buffer)
    {
        CilLocalVariable local;
        switch (buffer)
        {
            case StackAddrPlaceholder p:
                var size = mem.ValueSize(type);
                for (var k = p.Key; k < p.Key + size; k++) regs.ClearSlot(k, "return-buffer");
                local = slots.GetOrCreate(p.Key, type, size);
                break;
            case AddressExpr { Target: LocalExpr result }:
                local = result.Local;
                break;
            default:
                local = regs.NewLocal(type);
                break;
        }
        ctx.IL.Add(CilOpCodes.Stloc, local);
        regs.Set(Register.RAX, buffer is AddressExpr { Target: LocalExpr }
            ? buffer : new AddressExpr(new LocalExpr(local)));
    }

    internal static void EmitStructFromChunks(EmitContext ctx, TypeSignature type, IReadOnlyList<Expr> chunks, MemoryResolver mem, RegisterTracker regs)
    {
        if (chunks.Count > 0 && chunks[0] is StructChunkExpr { Offset: 0 } c0
            && c0.Source.Type is { } st && SignatureComparer.Default.Equals(st, type))
        {
            c0.Source.Emit(ctx);
            return;
        }
        if (chunks.Count > 0 && chunks[0] is PackedFloatsExpr { WholeSource: { } ws }
            && ws.Type is { } wt && SignatureComparer.Default.Equals(wt, type))
        {
            ws.Emit(ctx);
            return;
        }
        if (chunks.Count > 0 && chunks[0] is PackedIntsExpr { WholeSource: { } iws }
            && iws.Type is { } iwt && SignatureComparer.Default.Equals(iwt, type))
        {
            iws.Emit(ctx);
            return;
        }
        if (chunks.Count == 1 && chunks[0] is PackedFloatsExpr p0 && type.FullName == "UnityEngine.Vector2"
            && PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx, type, [p0.Lane0, p0.Lane1]))
        {
            return;
        }
        if (type.FullName is "UnityEngine.Vector2" or "UnityEngine.Vector3" or "UnityEngine.Vector4" or "UnityEngine.Quaternion" or "UnityEngine.Color"
            && chunks.All(c => c is PackedFloatsExpr or PackedFloat4Expr or VectorConstExpr || c.Kind == ValueKind.R4)
            && PackedFloatHelpers.TryEmitPackedFloatStructCtor(ctx, type, PackedFloatHelpers.ExpandPackedToFloatLanes(chunks)))
        {
            return;
        }
        if (chunks.Count == 1 && chunks[0].Type is { } ct && SignatureComparer.Default.Equals(ct, type))
        {
            chunks[0].Emit(ctx);
            return;
        }
        var size = mem.ValueSize(type);
        var local = regs.NewLocal(type);
        var addr = new AddressExpr(new LocalExpr(local));
        for (var i = 0; i < chunks.Count; i++)
        {
            var off = i * 8;
            if (off >= size) break;
            var cSize = Math.Min(8, size - off);
            var ch = chunks[i];
            if (PackedFloatHelpers.StorePackedExprToStructAddr(ctx, addr, off, size, ch, mem))
                continue;
            if (!mem.Store(ctx, addr, null, 0, off, cSize, ch) && ch is ConstExpr ce && cSize >= 8 && off + 4 < size)
            {
                mem.Store(ctx, addr, null, 0, off, 4, new ConstExpr(unchecked((int)ce.Value), ValueKind.I4));
                mem.Store(ctx, addr, null, 0, off + 4, 4, new ConstExpr(unchecked((int)(ce.Value >> 32)), ValueKind.I4));
            }
        }
        ctx.IL.Add(CilOpCodes.Ldloc, local);
    }

    internal static bool CanUnpackScalarStruct(TypeSignature type, MemoryResolver mem)
    {
        var td = mem.TypeDefOf(type);
        if (td < 0) return false;
        var fields = mem.FieldsOf(td, type).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0 || fields.Count > 4) return false;
        foreach (var f in fields)
        {
            var ft = mem.FieldType(f, type);
            if (Expr.KindOf(ft) is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8))
                return false;
        }
        return true;
    }
}
