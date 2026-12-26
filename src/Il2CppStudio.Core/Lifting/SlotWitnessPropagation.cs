using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Slot-witness propagation over a completed body. A reinterpretation
/// intrinsic whose producer is already proven — a reference-typed
/// field/parameter/local/call result, a string literal, a proven-zero
/// spill local, or the null constant — and whose target slot type is
/// known carries no missing identity: the value flows into a slot of
/// exactly that type, so the faithful managed expression is a
/// <c>castclass</c> (reference target) or <c>ldnull</c> (proven
/// zero), never a bit
/// reinterpretation. The same witness retypes an integer spill local
/// when every store writes a proven reference (or zero) and every
/// load is consumed by a reinterpretation into one agreed reference
/// type: the local was a reference that lost its identity in a
/// register spill, and retyping it (with a cast at each store whose
/// proven type differs) restores exactly that.
///
/// Declines keep the visible residue: any unclassified producer or
/// store (unresolved-call and asm results included), a jump into the
/// middle of a rewritten sequence, an address-taken local, mixed
/// target types across a local's loads, a load consumed by anything
/// but the witnessed slot, generic-parameter producers, and
/// by-reference targets. Nothing here guesses an identity the body
/// does not already prove.
/// </summary>
public static class SlotWitnessPropagation
{
    /// <summary>
    /// Applies the propagation to <paramref name="body"/> in place.
    /// <paramref name="parameters"/> are the metadata parameter types
    /// (excluding <c>this</c>); <paramref name="isStatic"/> selects the
    /// argument indexing. Returns the number of intrinsics removed.
    /// </summary>
    public static int Apply(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoSlotWitness))
            return 0;
        var total = 0;
        // Retyping one spill local can prove the producer of the next
        // (forwarding stores), so iterate to a bounded fixpoint.
        for (var round = 0; round < 4; round++)
        {
            var jumpTargets = JumpTargets(body);
            var provenZero = ProvenZeroLocals(body, jumpTargets);
            var rewritten = RetypeSpillLocals(body, intrinsics, module, parameters, isStatic, jumpTargets, provenZero)
                + RewriteDirectProducers(body, intrinsics, module, parameters, isStatic, jumpTargets, provenZero)
                + RewriteProvenZeroConsumptions(body, jumpTargets, provenZero);
            total += rewritten;
            if (rewritten == 0) break;
        }
        return total;
    }

    // ---- direct producer -> reinterpretation ----------------------------

    private static int RewriteDirectProducers(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, HashSet<CilLocalVariable> provenZero)
    {
        var instructions = body.Instructions;
        var rewritten = 0;
        for (var i = 0; i < instructions.Count; i++)
        {
            if (!TryMatchReinterpret(body, intrinsics, i, out var box, out var call, out var target)
                || target is null || target is ByReferenceTypeSignature)
                continue;
            if ((box is not null && jumpTargets.Contains(box)) || jumpTargets.Contains(call))
                continue;
            var producer = instructions[i];
            if (producer.OpCode.Code == CilCode.Box)
            {
                // A box whose operand type is proven flows exactly
                // into an object/ValueType slot: the box itself is
                // the witnessed conversion, no reinterpretation.
                if (box is null
                    && (target.ElementType == ElementType.Object
                        || target.ElementType == ElementType.ValueType)
                    && TypeOperandSignature(producer.Operand) is { IsValueType: true }
                    && !jumpTargets.Contains(call))
                {
                    Nop(call);
                    rewritten++;
                    ShapeCounters.Hit($"slot-witness-box:target={target.ElementType}");
                }
                continue;
            }
            var kind = ProducerKind(body, producer, module, parameters, isStatic, provenZero, out var source);
            if (kind == Producer.Reference && target.IsValueType
                && target.ElementType is ElementType.I8 or ElementType.U8
                    or ElementType.I or ElementType.U or ElementType.I4 or ElementType.U4
                && TryCompareWitness(body, i + (box is null ? 1 : 2), jumpTargets))
            {
                Nop(box);
                Nop(call);
                rewritten++;
                ShapeCounters.Hit($"slot-witness-compare:target={target.ElementType}");
                continue;
            }
            if (kind == Producer.None)
            {
                if (ShapeCounters.Enabled)
                    ShapeCounters.Hit($"slot-witness-decline:producer={ProducerForm(body, producer)}"
                        + $":target={(target.IsValueType ? "value" : "ref")}:{target.ElementType}"
                        + $":box={(box is null ? "no" : "yes")}");
                continue;
            }

            if (!target.IsValueType)
            {
                if (kind == Producer.Zero)
                {
                    producer.OpCode = CilOpCodes.Ldnull;
                    producer.Operand = null;
                    Nop(box);
                    Nop(call);
                    rewritten++;
                    ShapeCounters.Hit($"slot-witness-null:target={target.ElementType}");
                }
                else if (kind == Producer.Reference && source is not null)
                {
                    if (SignatureComparer.Default.Equals(source, target))
                    {
                        Nop(box);
                        Nop(call);
                    }
                    else if (target is GenericParameterSignature)
                    {
                        // castclass to a generic parameter is not valid
                        // CIL; unbox.any is the witnessed conversion.
                        ReplaceWith(box ?? call, CilOpCodes.Unbox_Any, Expr.TypeToken(target));
                        if (box is not null) Nop(call);
                    }
                    else
                    {
                        ReplaceWith(box ?? call, CilOpCodes.Castclass, Expr.TypeToken(target));
                        if (box is not null) Nop(call);
                    }
                    rewritten++;
                    ShapeCounters.Hit($"slot-witness-castclass:target={target.ElementType}");
                }
            }
            // A reference producer into a value slot is pointer-bit
            // extraction (masking, native-call arguments), not
            // unboxing: without proof the slot holds a boxed value
            // it declines and keeps the visible residue.
        }
        return rewritten;
    }

    // ---- integer spill local retyping -----------------------------------

    private static int RetypeSpillLocals(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, HashSet<CilLocalVariable> provenZero)
    {
        if (!body.InitializeLocals) return 0;
        var rewritten = 0;
        foreach (var local in body.LocalVariables.ToList())
        {
            if (!IsIntegerLocal(local)) continue;
            if (TryRetypeLocal(body, intrinsics, module, parameters, isStatic, jumpTargets, provenZero, local,
                    out var decline))
                rewritten++;
            else if (decline is not null && ShapeCounters.Enabled)
                ShapeCounters.Hit($"slot-witness-retype-decline:{decline}");
        }
        return rewritten;
    }

    private static bool TryRetypeLocal(CilMethodBody body, NativeIntrinsics intrinsics,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, HashSet<CilLocalVariable> provenZero,
        CilLocalVariable local, out string? decline)
    {
        decline = null;
        var instructions = body.Instructions;
        TypeSignature? target = null;
        var loads = new List<(CilInstruction? Box, CilInstruction Call)>();
        var stores = new List<(int ProducerIndex, int StoreIndex, Producer Kind, TypeSignature? Source)>();
        var forwardingLoads = 0;

        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (IsAddressOf(ins, body, local)) { decline = "address-taken"; return false; }
            if (IsLoadOf(ins, body, local))
            {
                if (TryMatchReinterpret(body, intrinsics, i, out var box, out var call, out var loadTarget)
                    && loadTarget is not null && !loadTarget.IsValueType
                    && loadTarget is not ByReferenceTypeSignature
                    && (box is null || !jumpTargets.Contains(box)) && !jumpTargets.Contains(call))
                {
                    if (target is null) target = loadTarget;
                    else if (!SignatureComparer.Default.Equals(target, loadTarget)) { decline = "mixed-targets"; return false; }
                    loads.Add((box, call));
                }
                else if (i + 1 < instructions.Count
                    && StoreLocalOf(body, instructions[i + 1]) is { } forwarded
                    && IsIntegerLocal(forwarded) && !jumpTargets.Contains(instructions[i + 1]))
                {
                    // Forwarding into another spill local: the value
                    // keeps flowing toward its witnessed slot there.
                    forwardingLoads++;
                }
                else { decline = "load-use-" + (i + 1 < instructions.Count
                    ? instructions[i + 1].OpCode.Code.ToString().ToLowerInvariant() : "end"); return false; }
            }
            if (IsStoreTo(ins, body, local))
            {
                if (!TryStoreProducer(body, i, module, parameters, isStatic, jumpTargets, provenZero,
                        out var producerIndex, out var kind, out var source))
                {
                    decline = "store-" + (i > 0 ? ProducerForm(body, instructions[i - 1]) : "none");
                    return false;
                }
                stores.Add((producerIndex, i, kind, source));
            }
        }

        // The witness is the agreed slot type across real loads; a
        // local that only forwards has no witness of its own yet.
        if (target is null || loads.Count == 0) { decline = loads.Count == 0 && forwardingLoads == 0 ? null : "forward-only"; return false; }
        // A cast inserted before a store must not be skippable by a
        // jump straight to that store.
        foreach (var store in stores)
        {
            if (store.Kind == Producer.Reference && store.Source is not null
                && !SignatureComparer.Default.Equals(store.Source, target)
                && jumpTargets.Contains(instructions[store.StoreIndex]))
            { decline = "store-jump-target"; return false; }
        }

        // Apply store rewrites back-to-front so insertions do not
        // shift the indices of stores not yet processed.
        foreach (var store in stores.OrderByDescending(s => s.StoreIndex))
        {
            if (store.Kind == Producer.Zero)
            {
                var producer = instructions[store.ProducerIndex];
                producer.OpCode = CilOpCodes.Ldnull;
                producer.Operand = null;
                for (var j = store.ProducerIndex + 1; j < store.StoreIndex; j++)
                    Nop(instructions[j]);
            }
            else if (store.Kind == Producer.Reference && store.Source is not null
                && !SignatureComparer.Default.Equals(store.Source, target))
            {
                instructions.Insert(store.StoreIndex,
                    new CilInstruction(CilOpCodes.Castclass, Expr.TypeToken(target)));
            }
        }
        foreach (var (box, call) in loads)
        {
            Nop(box);
            Nop(call);
        }
        local.VariableType = target;
        ShapeCounters.Hit(
            $"slot-witness-retype:target={target.ElementType}:loads{Math.Min(loads.Count, 8)}"
            + $":stores{Math.Min(stores.Count, 8)}:forward{Math.Min(forwardingLoads, 8)}");
        return true;
    }

    private static bool TryStoreProducer(CilMethodBody body, int storeIndex,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilInstruction> jumpTargets, HashSet<CilLocalVariable> provenZero,
        out int producerIndex, out Producer kind, out TypeSignature? source)
    {
        producerIndex = -1;
        kind = Producer.None;
        source = null;
        if (jumpTargets.Contains(body.Instructions[storeIndex])) return false;
        var i = storeIndex - 1;
        while (i >= 0 && IsNumericConversion(body.Instructions[i].OpCode.Code))
        {
            if (jumpTargets.Contains(body.Instructions[i])) return false;
            i--;
        }
        if (i < 0) return false;
        producerIndex = i;
        kind = ProducerKind(body, body.Instructions[i], module, parameters, isStatic, provenZero, out source);
        // A numeric conversion between a reference producer and the
        // store is a lifter artifact over the same bits; it is only
        // removable when the producer itself is proven.
        return kind != Producer.None;
    }

    // ---- producer classification ----------------------------------------

    private enum Producer { None, Zero, Reference }

    private static Producer ProducerKind(CilMethodBody body, CilInstruction ins,
        ModuleDefinition module, IReadOnlyList<TypeSignature> parameters, bool isStatic,
        HashSet<CilLocalVariable> provenZero, out TypeSignature? source)
    {
        source = null;
        if (IsZeroConstant(ins)) return Producer.Zero;
        switch (ins.OpCode.Code)
        {
            case CilCode.Ldstr:
                source = module.CorLibTypeFactory.String;
                return Producer.Reference;
            case CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1
                or CilCode.Ldloc_2 or CilCode.Ldloc_3:
            {
                var local = LoadLocalOf(body, ins);
                if (local is null) return Producer.None;
                // A reference-typed local is a reference producer
                // even when never stored (its value is then null);
                // proven-zero is the integer-spill case.
                if (ReferenceSource(local.VariableType, out source) == Producer.Reference)
                    return Producer.Reference;
                return provenZero.Contains(local) ? Producer.Zero : Producer.None;
            }
            case CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarg_0 or CilCode.Ldarg_1
                or CilCode.Ldarg_2 or CilCode.Ldarg_3:
            {
                if (ins.Operand is AsmResolver.DotNet.Collections.Parameter parameter)
                    return ReferenceSource(parameter.ParameterType, out source);
                var index = ArgumentIndex(ins);
                var parameterIndex = isStatic ? index : index - 1;
                if (parameterIndex < 0 || parameterIndex >= parameters.Count) return Producer.None;
                return ReferenceSource(parameters[parameterIndex], out source);
            }
            case CilCode.Ldfld or CilCode.Ldsfld:
                return ins.Operand is IFieldDescriptor field
                    ? ReferenceSource(field.Signature?.FieldType, out source)
                    : Producer.None;
            case CilCode.Call or CilCode.Callvirt:
                return ins.Operand is IMethodDescriptor method
                    && method.DeclaringType?.FullName != Accuracy.CilFeatures.IntrinsicTypeFullName
                    ? ReferenceSource(method.Signature?.ReturnType, out source)
                    : Producer.None;
            case CilCode.Newobj:
                // A value-type constructor produces a value, not a
                // reference; only a proven reference declaring type
                // counts, anything unresolved declines.
                return ins.Operand is IMethodDescriptor ctor
                    && ctor.DeclaringType is TypeDefinition { IsValueType: false } declaring
                    ? ReferenceSource(declaring.ToTypeSignature(false), out source)
                    : Producer.None;
            case CilCode.Castclass or CilCode.Isinst:
                return ReferenceSource(TypeOperandSignature(ins.Operand), out source);
            case CilCode.Ldelem_Ref:
                source = null;
                return Producer.None;
            case CilCode.Ldelem:
                return ReferenceSource(TypeOperandSignature(ins.Operand), out source);
            default:
                return Producer.None;
        }
    }

    private static TypeSignature? TypeOperandSignature(object? operand) => operand switch
    {
        TypeSpecification spec => spec.Signature,
        TypeDefinition def => def.ToTypeSignature(def.IsValueType),
        TypeReference reference => reference.ToTypeSignature(false),
        _ => null,
    };

    private static Producer ReferenceSource(TypeSignature? type, out TypeSignature? source)
    {
        source = null;
        if (type is null || type.IsValueType
            || type is ByReferenceTypeSignature or GenericParameterSignature
            || type.ElementType is ElementType.Ptr or ElementType.FnPtr)
            return Producer.None;
        source = type;
        return Producer.Reference;
    }

    // ---- proven-zero locals (transitive) --------------------------------

    private static HashSet<CilLocalVariable> ProvenZeroLocals(CilMethodBody body,
        HashSet<CilInstruction> jumpTargets)
    {
        var proven = new HashSet<CilLocalVariable>();
        if (!body.InitializeLocals) return proven;
        var instructions = body.Instructions;
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var local in body.LocalVariables)
            {
                if (proven.Contains(local)) continue;
                var ok = true;
                for (var i = 0; i < instructions.Count && ok; i++)
                {
                    if (IsAddressOf(instructions[i], body, local)) { ok = false; break; }
                    if (!IsStoreTo(instructions[i], body, local)) continue;
                    if (jumpTargets.Contains(instructions[i])) { ok = false; break; }
                    var j = i - 1;
                    while (j >= 0 && IsNumericConversion(instructions[j].OpCode.Code))
                    {
                        if (jumpTargets.Contains(instructions[j])) { ok = false; break; }
                        j--;
                    }
                    if (!ok || j < 0) { ok = false; break; }
                    var producer = instructions[j];
                    if (IsZeroConstant(producer)) continue;
                    var source = LoadLocalOf(body, producer);
                    if (source is null || !proven.Contains(source)) ok = false;
                }
                if (ok) { proven.Add(local); changed = true; }
            }
        }
        return proven;
    }

    // A reference whose bits are only tested against zero (branch
    // truthiness, equality, unsigned order) is exactly a null test:
    // the reinterpretation to an integer kind carries no identity
    // the comparison uses. Signed order tests the sign bit and
    // declines, as does any arithmetic consumer.
    private static bool TryCompareWitness(CilMethodBody body, int callIndex,
        HashSet<CilInstruction> jumpTargets)
    {
        var instructions = body.Instructions;
        var next = callIndex + 1;
        if (next >= instructions.Count) return false;
        var consumer = instructions[next];
        if (consumer.OpCode.Code is CilCode.Brtrue or CilCode.Brtrue_S
            or CilCode.Brfalse or CilCode.Brfalse_S)
            return true;
        if (consumer.OpCode.Code is CilCode.Conv_I4 or CilCode.Conv_I8
            or CilCode.Conv_I or CilCode.Conv_U4 or CilCode.Conv_U8 or CilCode.Conv_U
            && !jumpTargets.Contains(consumer)
            && next + 1 < instructions.Count
            && instructions[next + 1].OpCode.Code is CilCode.Brtrue or CilCode.Brtrue_S
                or CilCode.Brfalse or CilCode.Brfalse_S)
        {
            Nop(consumer);
            return true;
        }
        if (IsZeroConstant(consumer) && consumer.OpCode.Code != CilCode.Ldnull
            && !jumpTargets.Contains(consumer)
            && next + 1 < instructions.Count
            && instructions[next + 1].OpCode.Code is CilCode.Ceq or CilCode.Clt_Un or CilCode.Cgt_Un
            && !jumpTargets.Contains(instructions[next + 1]))
        {
            consumer.OpCode = CilOpCodes.Ldnull;
            consumer.Operand = null;
            return true;
        }
        return false;
    }

    // Proven-zero loads consumed directly by a reference slot other
    // than a reinterpretation: castclass/isinst of null is null, and
    // storing/throwing the proven zero is storing/throwing null.
    private static int RewriteProvenZeroConsumptions(CilMethodBody body,
        HashSet<CilInstruction> jumpTargets, HashSet<CilLocalVariable> provenZero)
    {
        var instructions = body.Instructions;
        var rewritten = 0;
        for (var i = 0; i + 1 < instructions.Count; i++)
        {
            var load = instructions[i];
            var local = LoadLocalOf(body, load);
            if (local is null || !provenZero.Contains(local)) continue;
            var consumer = instructions[i + 1];
            if (jumpTargets.Contains(consumer)) continue;
            var witnessed = consumer.OpCode.Code switch
            {
                CilCode.Castclass or CilCode.Isinst or CilCode.Throw => true,
                CilCode.Stfld or CilCode.Stsfld => consumer.Operand is IFieldDescriptor field
                    && field.Signature?.FieldType is { IsValueType: false } fieldType
                    && fieldType is not ByReferenceTypeSignature,
                CilCode.Stloc or CilCode.Stloc_S or CilCode.Stloc_0 or CilCode.Stloc_1
                    or CilCode.Stloc_2 or CilCode.Stloc_3 =>
                    StoreLocalOf(body, consumer)?.VariableType is { IsValueType: false } localType
                    && localType is not ByReferenceTypeSignature,
                _ => false,
            };
            if (!witnessed) continue;
            load.OpCode = CilOpCodes.Ldnull;
            load.Operand = null;
            if (consumer.OpCode.Code is CilCode.Castclass or CilCode.Isinst)
                Nop(consumer);
            rewritten++;
            ShapeCounters.Hit($"slot-witness-null-consumer:{consumer.OpCode.Code.ToString().ToLowerInvariant()}");
        }
        return rewritten;
    }

    // ---- pattern helpers --------------------------------------------------

    private static bool TryMatchReinterpret(CilMethodBody body, NativeIntrinsics intrinsics,
        int producerIndex, out CilInstruction? box, out CilInstruction call, out TypeSignature? target)
    {
        box = null;
        call = null!;
        target = null;
        var instructions = body.Instructions;
        var next = producerIndex + 1;
        if (next < instructions.Count && instructions[next].OpCode.Code == CilCode.Box)
        {
            box = instructions[next];
            next++;
        }
        if (next >= instructions.Count) return false;
        var candidate = instructions[next];
        if (candidate.OpCode.Code != CilCode.Call
            || candidate.Operand is not MethodSpecification spec
            || !ReferenceEquals(spec.Method, intrinsics.Reinterpret)
            || spec.Signature is not GenericInstanceMethodSignature generic
            || generic.TypeArguments.Count != 1)
            return false;
        call = candidate;
        target = generic.TypeArguments[0];
        return true;
    }

    private static string ProducerForm(CilMethodBody body, CilInstruction ins)
    {
        var local = LoadLocalOf(body, ins);
        if (local is not null)
            return $"ldloc-{local.VariableType.ElementType}";
        return ins.OpCode.Code switch
        {
            CilCode.Call or CilCode.Callvirt => ins.Operand is IMethodDescriptor m
                ? m.DeclaringType?.FullName == Accuracy.CilFeatures.IntrinsicTypeFullName
                    ? $"intrinsic-{m.Name}"
                    : $"call-{m.Signature?.ReturnType?.ElementType}"
                : "call-unknown",
            CilCode.Ldfld or CilCode.Ldsfld => ins.Operand is IFieldDescriptor f
                ? $"field-{f.Signature?.FieldType?.ElementType}" : "field-unknown",
            var code => code.ToString().ToLowerInvariant(),
        };
    }

    private static bool IsIntegerLocal(CilLocalVariable local) =>
        local.VariableType.ElementType is ElementType.I8 or ElementType.U8
            or ElementType.I or ElementType.U;

    private static CilLocalVariable? LocalAt(CilMethodBody body, int index) =>
        index >= 0 && index < body.LocalVariables.Count ? body.LocalVariables[index] : null;

    private static CilLocalVariable? LoadLocalOf(CilMethodBody body, CilInstruction ins) =>
        ins.OpCode.Code switch
        {
            CilCode.Ldloc or CilCode.Ldloc_S => ins.Operand as CilLocalVariable,
            CilCode.Ldloc_0 => LocalAt(body, 0),
            CilCode.Ldloc_1 => LocalAt(body, 1),
            CilCode.Ldloc_2 => LocalAt(body, 2),
            CilCode.Ldloc_3 => LocalAt(body, 3),
            _ => null,
        };

    private static CilLocalVariable? StoreLocalOf(CilMethodBody body, CilInstruction ins) =>
        ins.OpCode.Code switch
        {
            CilCode.Stloc or CilCode.Stloc_S => ins.Operand as CilLocalVariable,
            CilCode.Stloc_0 => LocalAt(body, 0),
            CilCode.Stloc_1 => LocalAt(body, 1),
            CilCode.Stloc_2 => LocalAt(body, 2),
            CilCode.Stloc_3 => LocalAt(body, 3),
            _ => null,
        };

    private static bool IsLoadOf(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ReferenceEquals(LoadLocalOf(body, ins), local);

    private static bool IsStoreTo(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ReferenceEquals(StoreLocalOf(body, ins), local);

    private static bool IsAddressOf(CilInstruction ins, CilMethodBody body, CilLocalVariable local) =>
        ins.OpCode.Code is CilCode.Ldloca or CilCode.Ldloca_S
        && ReferenceEquals(ins.Operand as CilLocalVariable, local);

    private static int ArgumentIndex(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldarg_0 => 0,
        CilCode.Ldarg_1 => 1,
        CilCode.Ldarg_2 => 2,
        CilCode.Ldarg_3 => 3,
        _ => ins.Operand is int index ? index : -1,
    };

    private static HashSet<CilInstruction> JumpTargets(CilMethodBody body)
    {
        var targets = new HashSet<CilInstruction>();
        void Add(ICilLabel? label)
        {
            if (label is CilInstructionLabel { Instruction: { } instruction }) targets.Add(instruction);
        }
        foreach (var ins in body.Instructions)
        {
            if (ins.Operand is CilInstructionLabel label) Add(label);
            else if (ins.Operand is CilInstructionLabel[] labels)
                foreach (var entry in labels) Add(entry);
        }
        foreach (var handler in body.ExceptionHandlers)
        {
            Add(handler.TryStart);
            Add(handler.TryEnd);
            Add(handler.HandlerStart);
            Add(handler.HandlerEnd);
            Add(handler.FilterStart);
        }
        return targets;
    }

    private static bool IsNumericConversion(CilCode code) => code is
        CilCode.Conv_I or CilCode.Conv_U or CilCode.Conv_I1 or CilCode.Conv_U1
        or CilCode.Conv_I2 or CilCode.Conv_U2 or CilCode.Conv_I4 or CilCode.Conv_U4
        or CilCode.Conv_I8 or CilCode.Conv_U8 or CilCode.Conv_R4 or CilCode.Conv_R8
        or CilCode.Conv_R_Un;

    private static bool IsZeroConstant(CilInstruction ins) => ins.OpCode.Code switch
    {
        CilCode.Ldnull or CilCode.Ldc_I4_0 => true,
        CilCode.Ldc_I4 => ins.Operand is int i32 && i32 == 0,
        CilCode.Ldc_I4_S => ins.Operand is sbyte sb && sb == 0,
        CilCode.Ldc_I8 => ins.Operand is long i64 && i64 == 0,
        CilCode.Ldc_R4 => ins.Operand is float f && BitConverter.SingleToInt32Bits(f) == 0,
        CilCode.Ldc_R8 => ins.Operand is double d && BitConverter.DoubleToInt64Bits(d) == 0,
        _ => false,
    };

    private static void Nop(CilInstruction? ins)
    {
        if (ins is null) return;
        ins.OpCode = CilOpCodes.Nop;
        ins.Operand = null;
    }

    private static void ReplaceWith(CilInstruction ins, CilOpCode opCode, object operand)
    {
        ins.OpCode = opCode;
        ins.Operand = operand;
    }
}
