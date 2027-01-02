using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class StubAssemblyBuilder
{
    private sealed record InterfaceSlot(ITypeDefOrRef Interface, string Qualifier, int Declaration, string Name,
        MethodSignature Signature, string? Property, bool Getter, int OtherAccessor);

    // Interface slot numbers start at zero independently for each contract.
    // The offset selects the dispatch table for this particular instantiation.
    private void RestoreInterfaceOverrides(ModuleDefinition module, int owner, TypeDefinition td)
    {
        var def = _md.TypeDefinitions[owner];
        if (def.IsInterface || def.MethodCount == 0) return;
        if (def.InterfaceOffsetsCount == 0)
        {
            if (_reg is null) RestoreMetadataOnlyOverrides(module, def, td);
            return;
        }
        if (def.InterfaceOffsetsStart < 0 || def.InterfaceOffsetsStart > _md.InterfaceOffsets.Length - def.InterfaceOffsetsCount
            || def.VtableStart < 0 || def.VtableStart > _md.VTableMethods.Length - def.VtableCount)
        {
            ShapeCounters.Hit("stub:interface:declined:table");
            return;
        }

        var bindings = new Dictionary<MethodDefinition, InterfaceSlot?>();
        var implicitBodies = new HashSet<MethodDefinition>();
        for (var i = 0; i < def.InterfaceOffsetsCount; i++)
        {
            var (typeIndex, offset) = _md.InterfaceOffsets[def.InterfaceOffsetsStart + i];
            var ii = TypeDefOfTypeIndex(typeIndex);
            if ((uint)ii >= (uint)_md.TypeDefinitions.Length || !_md.TypeDefinitions[ii].IsInterface
                || offset < 0 || offset >= def.VtableCount)
            {
                ShapeCounters.Hit("stub:interface:declined:offset");
                continue;
            }
            var contract = _md.TypeDefinitions[ii];
            var iface = _reg is null ? TypeRefFor(module, ii) : ToTypeDefOrRef(module, typeIndex);
            var inst = (iface as TypeSpecification)?.Signature as GenericInstanceTypeSignature;
            if (iface is null || contract.MethodStart < 0 || contract.MethodStart > _md.Methods.Length - contract.MethodCount
                || (contract.GenericContainerIndex >= 0
                && ((uint)contract.GenericContainerIndex >= (uint)_md.GenericContainers.Length
                    || inst?.TypeArguments.Count != _md.GenericContainers[contract.GenericContainerIndex].TypeArgc)))
            {
                ShapeCounters.Hit("stub:interface:declined:open");
                continue;
            }

            for (var k = contract.MethodStart; k < contract.MethodStart + contract.MethodCount; k++)
            {
                var declaration = _md.Methods[k];
                if (((MethodAttributes)declaration.Flags & (MethodAttributes.Virtual | MethodAttributes.Static))
                    != MethodAttributes.Virtual) continue;
                if (declaration.Slot == ushort.MaxValue)
                {
                    ShapeCounters.Hit("stub:interface:declined:no-slot");
                    continue;
                }
                if (declaration.Slot >= def.VtableCount - offset
                    || VTableResolver.Resolve(_md, owner, offset + declaration.Slot) is not { } slot)
                {
                    ShapeCounters.Hit("stub:interface:declined:slot");
                    continue;
                }
                var mi = slot.MethodIndex;
                if (slot.SpecIndex >= 0 && _reg is not null && slot.SpecIndex < _reg.MethodSpecs.Count)
                    mi = _reg.MethodSpecs[slot.SpecIndex].MethodDefinitionIndex;
                if ((uint)mi >= (uint)_md.Methods.Length)
                {
                    ShapeCounters.Hit("stub:interface:declined:target");
                    continue;
                }
                // Inherited implementations belong to the declaring class.
                if (_md.Methods[mi].DeclaringType != owner) continue;
                var body = _methodDefs[mi];
                var name = _md.GetString(declaration.NameIndex);
                if (body is null || body.IsStatic || !body.IsVirtual || body.Signature is null
                    || declaration.DeclaringType != ii || name.Length == 0 || name.Contains('.'))
                {
                    ShapeCounters.Hit("stub:interface:declined:method");
                    continue;
                }
                // Reserve the concrete name even if one contract is incomplete.
                // A second slot must not rename the same public body out from under callers.
                var publicMatch = body.IsPublic && body.Name == name;
                if (publicMatch) implicitBodies.Add(body);
                if (!HasSlotTypes(declaration) || !HasSlotTypes(_md.Methods[mi])
                    || inst is not null && !KnownSlotType(typeIndex))
                {
                    ShapeCounters.Hit("stub:interface:declined:unresolved-type");
                    continue;
                }
                // A MemberRef on I<T> must keep the open signature (!0).
                // Substitute only for checking the implementation's identity.
                var signature = RebuildSignature(module, k);
                if (!MatchesInterfaceSlot(signature, inst, body.Signature))
                {
                    ShapeCounters.Hit("stub:interface:declined:signature");
                    continue;
                }
                var (property, getter, otherAccessor) = InterfaceProperty(contract, k);
                if (publicMatch)
                {
                    ShapeCounters.Hit("stub:interface:kept-implicit");
                    // Even an exactly named public method needs a Property
                    // association. Keep its slot as evidence for its partner.
                    if (property is null) continue;
                }
                var qualifier = _reg is not null && _reg.TryGetType(typeIndex, out var record)
                    ? _names.QualifiedCSharpName(record) : _names.TypeDefName(ii, true);
                var binding = new InterfaceSlot(iface, qualifier, k, name, signature, property, getter, otherAccessor);
                if (bindings.TryGetValue(body, out var prior))
                {
                    if (prior?.Declaration != k || !SignatureComparer.Default.Equals(prior.Interface, iface))
                        bindings[body] = null;
                    continue;
                }
                bindings.Add(body, binding);
            }
        }
        foreach (var (body, slot) in bindings)
        {
            if (slot is null || implicitBodies.Contains(body) && body.Name != slot.Name)
            {
                ShapeCounters.Hit("stub:interface:declined:ambiguous");
                continue;
            }
            ApplyInterfaceSlot(td, body, slot, bindings);
        }
    }

    // ToSig deliberately falls back to object on an unknown type. Two such
    // fallbacks cannot witness equal parameters or equal return types.
    private bool HasSlotTypes(Il2CppMethodDefinition method)
    {
        if (!KnownSlotType(method.ReturnType)) return false;
        for (var i = 0; i < method.ParameterCount; i++)
            if (!KnownSlotType(_md.Parameters[method.ParameterStart + i].TypeIndex)) return false;
        return true;
    }

    private bool KnownSlotType(int index)
    {
        if (_reg is null) return TypeDefOfTypeIndex(index) is >= 0 and var td
            && _md.TypeDefinitions[td].GenericContainerIndex < 0;
        return _reg.TryGetType(index, out var record) && KnownRecord(record, 0);

        bool KnownRecord(Il2CppTypeRecord record, int depth)
        {
            if (depth > 24) return false;
            switch (record.Type)
            {
                case Il2CppTypeEnum.Class or Il2CppTypeEnum.ValueType:
                    return (uint)_reg.TypeDefIndexOf(record) < (uint)_md.TypeDefinitions.Length;
                case Il2CppTypeEnum.Var or Il2CppTypeEnum.MVar:
                    return (uint)_reg.GenericParameterIndexOf(record) < (uint)_md.GenericParameters.Length;
                case Il2CppTypeEnum.GenericInst:
                    var generic = _reg.ReadGenericClass(record.Data);
                    var args = _reg.ReadGenericInst(generic.ClassInstVa).TypeArgVas;
                    return args.Count > 0 && KnownRecord(_reg.GetTypeAt(generic.TypeVa), depth + 1)
                        && args.All(va => KnownRecord(_reg.GetTypeAt(va), depth + 1));
                case Il2CppTypeEnum.Array:
                    return KnownRecord(_reg.GetTypeAt(_reg.ReadArrayType(record.Data).ElementTypeVa), depth + 1);
                case Il2CppTypeEnum.SzArray or Il2CppTypeEnum.Ptr:
                    return KnownRecord(_reg.GetTypeAt(record.Data), depth + 1);
                default:
                    return record.Type is >= Il2CppTypeEnum.Void and <= Il2CppTypeEnum.String
                        or Il2CppTypeEnum.Object or Il2CppTypeEnum.I or Il2CppTypeEnum.U or Il2CppTypeEnum.TypedByRef;
            }
        }
    }

    private static bool MatchesInterfaceSlot(MethodSignature declaration, GenericInstanceTypeSignature? inst,
        MethodSignature body)
    {
        var signature = inst is null ? declaration : declaration.InstantiateGenericTypes(GenericContext.FromType(inst));
        return signature.HasThis && body.HasThis && SignatureComparer.Default.Equals(signature, body);
    }

    private (string? Name, bool Getter, int OtherAccessor) InterfaceProperty(Il2CppTypeDefinition contract, int method)
    {
        var relative = method - contract.MethodStart;
        for (var i = 0; i < contract.PropertyCount; i++)
        {
            var property = _md.Properties[contract.PropertyStart + i];
            if (property.Get == relative || property.Set == relative)
            {
                var getter = property.Get == relative;
                var other = getter ? property.Set : property.Get;
                return (_md.GetString(property.NameIndex), getter, other < 0 ? -1 : contract.MethodStart + other);
            }
        }
        return (null, false, -1);
    }

    private static void ApplyInterfaceSlot(TypeDefinition td, MethodDefinition body, InterfaceSlot slot,
        Dictionary<MethodDefinition, InterfaceSlot?> bindings)
    {
        var explicitImpl = body.IsPrivate;
        var prefix = explicitImpl ? slot.Qualifier + "." : "";
        static bool Eligible(MethodDefinition method) => method.IsNewSlot && (method.IsPrivate || method.IsPublic)
            && !method.IsAddMethod && !method.IsRemoveMethod && !method.IsAbstract;
        if (!Eligible(body) || slot.Qualifier.Contains('?') || slot.Qualifier.Contains("/*", StringComparison.Ordinal))
        {
            ShapeCounters.Hit("stub:interface:declined:dispatch");
            return;
        }
        var name = prefix + slot.Name;
        bool Collision(MethodDefinition method, string proposed) =>
            td.Methods.Any(m => m != method && m.Name == proposed && m.Signature is { } sig
                && sig.GenericParameterCount == method.Signature!.GenericParameterCount
                && sig.ParameterTypes.SequenceEqual(method.Signature.ParameterTypes, SignatureComparer.Default));
        if (Collision(body, name))
        {
            ShapeCounters.Hit("stub:interface:declined:collision");
            return;
        }

        var property = td.Properties.FirstOrDefault(p => p.GetMethod == body || p.SetMethod == body);
        // A stripped property row may leave one or both methods
        // unassociated. Require reciprocal slots on the same closed interface
        // before attaching either body. Never synthesize a getter or setter.
        if (slot.OtherAccessor >= 0 && (property?.GetMethod is null || property.SetMethod is null))
        {
            if (bindings.Where(p => p.Value?.Declaration == slot.OtherAccessor
                    && SignatureComparer.Default.Equals(p.Value.Interface, slot.Interface)).Take(2).ToArray()
                    is not [{ Key: var partner, Value: { } mate }]
                || partner == body || partner.IsPrivate != explicitImpl || !Eligible(partner) || Collision(partner, prefix + mate.Name)
                || mate.OtherAccessor != slot.Declaration || mate.Getter == slot.Getter
                || mate.Property != slot.Property || mate.Qualifier != slot.Qualifier)
            {
                ShapeCounters.Hit("stub:interface:declined:missing-accessor");
                return;
            }
            var getter = slot.Getter ? body : partner;
            var setter = slot.Getter ? partner : body;
            var rows = td.Properties.Where(p => p.GetMethod == body || p.SetMethod == body
                || p.GetMethod == partner || p.SetMethod == partner || p.Name == prefix + slot.Property).Take(2).ToArray();
            property = rows.FirstOrDefault();
            if (rows.Length > 1 || getter.Signature is not { GenericParameterCount: 0 } get
                || setter.Signature is not { GenericParameterCount: 0, ReturnType.FullName: "System.Void" } set
                || set.ParameterTypes.Count != get.ParameterTypes.Count + 1
                || !SignatureComparer.Default.Equals(get.ReturnType, set.ParameterTypes[^1])
                || !get.ParameterTypes.SequenceEqual(set.ParameterTypes.SkipLast(1), SignatureComparer.Default)
                || property is not null && (property.GetMethod != getter && property.SetMethod != setter
                    || property.GetMethod is not null && property.GetMethod != getter
                    || property.SetMethod is not null && property.SetMethod != setter
                    || property.Signature is not { HasThis: true } sig
                    || !get.ParameterTypes.SequenceEqual(sig.ParameterTypes, SignatureComparer.Default)
                    || !SignatureComparer.Default.Equals(get.ReturnType, sig.ReturnType)))
            {
                ShapeCounters.Hit("stub:interface:declined:accessor-conflict");
                return;
            }
            if (property is null)
            {
                property = new PropertyDefinition(prefix + slot.Property, PropertyAttributes.None,
                    PropertySignature.CreateInstance(get.ReturnType, get.ParameterTypes.ToList()));
                td.Properties.Add(property);
            }
            if (property.GetMethod is null) property.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            if (property.SetMethod is null) property.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            ShapeCounters.Hit("stub:interface:paired-accessors");
        }
        if (property is not null)
        {
            var other = slot.Getter ? property.SetMethod : property.GetMethod;
            if (slot.Property is null || slot.Getter != (property.GetMethod == body)
                || (other is not null && (other.IsPrivate != explicitImpl || !bindings.TryGetValue(other, out var sibling)
                    || sibling?.Property != slot.Property || sibling.Getter == slot.Getter
                    || !SignatureComparer.Default.Equals(sibling.Interface, slot.Interface))))
            {
                ShapeCounters.Hit("stub:interface:declined:accessors");
                return;
            }
            property.Name = prefix + slot.Property;
        }
        else if (slot.Property is not null)
        {
            // Only a real interface Property row can supply the missing row.
            if (!slot.Getter || body.Signature is not { ParameterTypes.Count: 0 } sig
                || td.Properties.Any(p => p.Name == prefix + slot.Property))
            {
                ShapeCounters.Hit("stub:interface:declined:property");
                return;
            }
            property = new PropertyDefinition(prefix + slot.Property, PropertyAttributes.None,
                PropertySignature.CreateInstance(sig.ReturnType, []));
            property.Semantics.Add(new MethodSemantics(body, MethodSemanticsAttributes.Getter));
            td.Properties.Add(property);
            ShapeCounters.Hit("stub:interface:property");
        }

        body.Name = name;
        if (!td.Interfaces.Any(i => SignatureComparer.Default.Equals(i.Interface, slot.Interface)))
        {
            td.Interfaces.Add(new InterfaceImplementation(slot.Interface));
            ShapeCounters.Hit("stub:interface:restored-base");
        }
        if (explicitImpl)
        {
            td.MethodImplementations.Add(new MethodImplementation(
                new MemberReference(slot.Interface, slot.Name, slot.Signature), body));
            ShapeCounters.Hit("stub:interface:explicit");
        }
        else ShapeCounters.Hit("stub:interface:implicit");
    }

    // Older metadata may lack dispatch tables. Preserve an exact, unique
    // non-generic name/signature match on a listed interface. No slot guesses.
    private void RestoreMetadataOnlyOverrides(ModuleDefinition module, Il2CppTypeDefinition def, TypeDefinition td)
    {
        for (var m = def.MethodStart; m < def.MethodStart + def.MethodCount; m++)
        {
            var body = _methodDefs[m]!;
            if (!body.IsPrivate || !body.IsVirtual || body.IsStatic || body.Name!.Value.Contains('.')) continue;
            var targets = new List<MemberReference>();
            foreach (var impl in td.Interfaces)
            {
                if (impl.Interface is not { } iface || IndexOfTypeReference(iface) is not (>= 0 and var ii)) continue;
                var contract = _md.TypeDefinitions[ii];
                if (!contract.IsInterface || contract.GenericContainerIndex >= 0) continue;
                for (var k = contract.MethodStart; k < contract.MethodStart + contract.MethodCount; k++)
                {
                    if (_md.GetString(_md.Methods[k].NameIndex) != body.Name!.Value
                        || !HasSlotTypes(_md.Methods[k]) || !HasSlotTypes(_md.Methods[m])) continue;
                    var signature = RebuildSignature(module, k);
                    if (MatchesInterfaceSlot(signature, null, body.Signature!))
                        targets.Add(new MemberReference(iface, body.Name, signature));
                }
            }
            if (targets is [var target])
            {
                td.MethodImplementations.Add(new MethodImplementation(target, body));
                ShapeCounters.Hit("stub:interface:metadata-name");
            }
            else ShapeCounters.Hit("stub:interface:declined:metadata-name");
        }
    }
}
