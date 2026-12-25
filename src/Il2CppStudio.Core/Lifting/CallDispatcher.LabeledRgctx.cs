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

}
