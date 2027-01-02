using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Security.Cryptography;
using AsmResolver;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class StubAssemblyBuilder
{
    private void PopulateType(ModuleDefinition module, int t, List<(uint Token, IHasCustomAttribute Target)> attrTargets)
    {
        var def = _md.TypeDefinitions[t];
        var td = _typeDefs[t]!;
        try
        {
            if (def.IsEnum)
                td.BaseType = GetSystemEnumRef(module);
            else if (def.ParentIndex >= 0)
                td.BaseType = ToTypeDefOrRef(module, def.ParentIndex);
            for (var i = 0; i < def.InterfacesCount; i++)
            {
                var ti = _md.Interfaces[def.InterfacesStart + i];
                var iface = ToTypeDefOrRef(module, ti);
                if (_reg is null && TypeDefOfTypeIndex(ti) is >= 0 and var ii
                    && _md.TypeDefinitions[ii] is { IsInterface: true, GenericContainerIndex: < 0 })
                    iface = TypeRefFor(module, ii);
                if (iface is not null) td.Interfaces.Add(new InterfaceImplementation(iface));
            }
            if (_reg is null)
            {
                _typeByFullName ??= _model.Types.GroupBy(x => x.FullName).ToDictionary(g => g.Key, g => g.First().Index, StringComparer.Ordinal);
                foreach (var gi in ExplicitInterfaceRecovery.Recover(_md, def, module, n => _typeByFullName.GetValueOrDefault(n, -1), TypeRefFor))
                    if (!td.Interfaces.Any(x => x.Interface?.FullName == gi.FullName)) td.Interfaces.Add(new InterfaceImplementation(gi));
            }
        }
        catch (Exception ex)
        {
            _sink.Warn(DiagnosticCategory.SignatureParsing, DiagnosticCodes.SignatureMismatch, $"Base/interface of {_model.Types[t].FullName}: {ex.Message}", new() { TypeName = _model.Types[t].FullName });
        }

        var missingExplicitOffset = false;
        if (def.IsValueType && _reg is not null && def.FieldCount == 0
            && _reg.GetValueTypeSize(t) is > 0 and var vtSize)
            td.ClassLayout = new ClassLayout(1, (uint)vtSize);
        // Compiler-generated event backing fields share their event's name. A C# reference assembly that declares
        // both is ambiguous at every use site (CS0229: 'Application.lowMemory' vs 'Application.lowMemory'), so the
        // field is renamed while the event keeps its name and accessors.
        HashSet<string>? eventNames = null;
        for (var e = 0; e < def.EventCount; e++)
        {
            var eventDef = _md.Events[def.EventStart + e];
            if (eventDef.NameIndex < 0) continue;
            (eventNames ??= new HashSet<string>(StringComparer.Ordinal)).Add(_md.GetString(eventDef.NameIndex));
        }
        for (var f = 0; f < def.FieldCount; f++)
        {
            var fi = def.FieldStart + f;
            var fd = _md.Fields[fi];
            var attrs = _reg is not null && _reg.TryGetType(fd.TypeIndex, out var ft) ? (FieldAttributes)ft.Attrs : FieldAttributes.Public;
            byte[]? rvaBytes = null;
            if ((attrs & FieldAttributes.HasFieldRva) != 0 && _reg is not null)
            {
                var rvaTd = TypeDefOfTypeIndex(fd.TypeIndex);
                var rvaSize = rvaTd >= 0 ? _reg.GetValueTypeSize(rvaTd) : 0;
                if (rvaSize > 0)
                {
                    _defaults ??= new DefaultValueReader(_md, _reg);
                    if (_defaults.TryGetFieldRvaBytes(fi, rvaSize, out var bytes))
                        rvaBytes = bytes;
                }
            }
            var cleanAttrs = rvaBytes is not null ? attrs : (attrs & ~FieldAttributes.HasFieldRva);
            if ((cleanAttrs & FieldAttributes.Literal) == 0) cleanAttrs &= ~FieldAttributes.InitOnly;
            var fieldName = _md.GetString(fd.NameIndex);
            if (eventNames is not null && eventNames.Contains(fieldName)
                && (attrs & FieldAttributes.FieldAccessMask) == FieldAttributes.Private)
                fieldName += "_BackingField";
            var fieldSig = ToSig(module, fd.TypeIndex);
            if (def.IsEnum && fieldName == "value__" && fieldSig.ElementType == ElementType.Object)
                fieldSig = module.CorLibTypeFactory.Int32;
            var field = new FieldDefinition(fieldName, cleanAttrs, fieldSig);
            if (rvaBytes is not null) field.FieldRva = new DataSegment(rvaBytes);
            if ((attrs & FieldAttributes.HasDefault) != 0 && Constant(fi) is { } constant) field.Constant = constant;
            else field.Attributes &= ~FieldAttributes.HasDefault;
            if (fd.Token != 0) attrTargets.Add((fd.Token, field));
            if (td.IsExplicitLayout && (field.Attributes & FieldAttributes.Static) == 0)
            {
                if (_reg is not null && _reg.GetFieldOffset(t, f) is >= 0 and var rawOff)
                    field.FieldOffset = Math.Max(0, rawOff - (def.IsValueType ? _reg.Ptr * 2 : 0));
                else
                    missingExplicitOffset = true;
            }
            _fieldDefs[fi] = field;
            td.Fields.Add(field);
        }
        if (missingExplicitOffset) td.Attributes &= ~TypeAttributes.ExplicitLayout;
        if (def.IsValueType) MarkByRefLike(module, td);

        for (var m = 0; m < def.MethodCount; m++)
        {
            var mi = def.MethodStart + m;
            var method = BuildMethod(module, mi, attrTargets);
            _methodDefs[mi] = method;
            td.Methods.Add(method);
            if (IsDelegateRuntimeMethod(method))
            {
                // Runtime-implemented delegate member: the declaration is the whole
                // source form, so no placeholder body may stand in for it.
                method.CilMethodBody = null;
                method.ImplAttributes |= MethodImplAttributes.Runtime;
            }
        }
        // C# requires equality operators in pairs (CS0216). IL2CPP metadata may carry only one of the pair
        // (the other stripped as unused in the native build); synthesize the missing partner over the existing one.
        var eqMethod = td.Methods.FirstOrDefault(m => m.Name?.Value == "op_Equality");
        var neMethod = td.Methods.FirstOrDefault(m => m.Name?.Value == "op_Inequality");
        if ((eqMethod is null) != (neMethod is null))
        {
            var src = eqMethod ?? neMethod!;
            if (src.IsStatic && src.GenericParameters.Count == 0
                && src.Signature is { ParameterTypes.Count: 2, ReturnType.ElementType: ElementType.Boolean }
                && src.Signature.ParameterTypes[0].FullName == src.Signature.ParameterTypes[1].FullName)
            {
                var partner = new MethodDefinition(eqMethod is null ? "op_Equality" : "op_Inequality",
                    src.Attributes, MethodSignature.CreateStatic(src.Signature.ReturnType, src.Signature.ParameterTypes.ToArray()));
                foreach (var pd in src.ParameterDefinitions)
                    partner.ParameterDefinitions.Add(new ParameterDefinition(pd.Sequence, pd.Name, pd.Attributes));
                var body = new CilMethodBody();
                body.Instructions.Add(CilOpCodes.Ldarg_0);
                body.Instructions.Add(CilOpCodes.Ldarg_1);
                body.Instructions.Add(CilOpCodes.Call, src);
                body.Instructions.Add(CilOpCodes.Ldc_I4_0);
                body.Instructions.Add(CilOpCodes.Ceq);
                body.Instructions.Add(CilOpCodes.Ret);
                partner.CilMethodBody = body;
                td.Methods.Add(partner);
            }
        }


        var addedDefaultMember = false;
        for (var p = 0; p < def.PropertyCount; p++)
        {
            var pd = _md.Properties[def.PropertyStart + p];
            var getter = pd.Get >= 0 ? _methodDefs[def.MethodStart + pd.Get] : null;
            var setter = pd.Set >= 0 ? _methodDefs[def.MethodStart + pd.Set] : null;
            var accessor = getter ?? setter;
            if (accessor is null) continue;
            var propType = getter?.Signature!.ReturnType ?? setter!.Signature!.ParameterTypes[^1];
            var indexParams = getter is not null ? getter.Signature!.ParameterTypes.ToList() : setter!.Signature!.ParameterTypes.Take(setter.Signature.ParameterTypes.Count - 1).ToList();
            var sig = accessor.IsStatic ? PropertySignature.CreateStatic(propType, indexParams) : PropertySignature.CreateInstance(propType, indexParams);
            // An obfuscated override property keeps its metadata name while
            // its accessor was renamed to the base slot name (get_ResultType);
            // the property declaration must use that base name to override.
            var propName = _md.GetString(pd.NameIndex);
            var accessorName = accessor.Name?.Value;
            if (accessorName is not null && accessorName.Length > 4
                && (accessorName.StartsWith("get_", StringComparison.Ordinal)
                    || accessorName.StartsWith("set_", StringComparison.Ordinal))
                && !accessorName[4..].Contains('.'))
                propName = accessorName[4..];
            var prop = new PropertyDefinition(propName, (PropertyAttributes)pd.Attrs, sig);
            if (getter is not null) prop.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            if (setter is not null) prop.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            // Attribute named arguments must be read-write properties; stripped auto-property getters otherwise
            // make `[Attr(name = ...)]` fail with CS0617. The backing field still exists, so restore the getter.
            if (getter is null && setter is not null && !setter.IsStatic
                && td.BaseType is { Name.Value: "Attribute" }
                && td.Fields.FirstOrDefault(f => f.Name == "<" + prop.Name!.Value + ">k__BackingField") is { } backing)
            {
                var synthesized = new MethodDefinition("get_" + prop.Name!.Value,
                    MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName,
                    MethodSignature.CreateInstance(prop.Signature!.ReturnType));
                var body = new CilMethodBody();
                body.Instructions.Add(CilOpCodes.Ldarg_0);
                body.Instructions.Add(CilOpCodes.Ldfld, backing);
                body.Instructions.Add(CilOpCodes.Ret);
                synthesized.CilMethodBody = body;
                td.Methods.Add(synthesized);
                prop.Semantics.Insert(0, new MethodSemantics(synthesized, MethodSemanticsAttributes.Getter));
            }
            td.Properties.Add(prop);
            if (pd.Token != 0) attrTargets.Add((pd.Token, prop));
            if (indexParams.Count > 0 && !addedDefaultMember && !prop.Name!.Value.Contains('.'))
            {
                AddDefaultMemberAttribute(module, td, prop.Name.Value);
                addedDefaultMember = true;
            }
        }

        var boundAccessors = td.Properties.SelectMany(p => p.Semantics).Select(s => s.Method).ToHashSet();
        var itemGetters = td.Methods.Where(m => !m.IsStatic && m.Name?.Value == "get_Item"
            && m.Signature is { ParameterTypes.Count: >= 1 } && !boundAccessors.Contains(m)).ToList();
        var itemSetters = td.Methods.Where(m => !m.IsStatic && m.Name?.Value == "set_Item"
            && m.Signature is { ParameterTypes.Count: >= 2 } && !boundAccessors.Contains(m)).ToList();
        var synthesizedIndexer = false;
        foreach (var getter in itemGetters)
        {
            var gSig = getter.Signature!;
            var setter = itemSetters.FirstOrDefault(s =>
                s.Signature!.ParameterTypes.Count == gSig.ParameterTypes.Count + 1
                && Enumerable.Range(0, gSig.ParameterTypes.Count).All(i => SignatureComparer.Default.Equals(s.Signature.ParameterTypes[i], gSig.ParameterTypes[i]))
                && SignatureComparer.Default.Equals(s.Signature.ParameterTypes[^1], gSig.ReturnType));
            if (setter is not null) itemSetters.Remove(setter);
            var prop = new PropertyDefinition("Item", PropertyAttributes.None,
                PropertySignature.CreateInstance(gSig.ReturnType, gSig.ParameterTypes.ToList()));
            prop.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
            if (setter is not null) prop.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            td.Properties.Add(prop);
            synthesizedIndexer = true;
        }
        foreach (var setter in itemSetters)
        {
            var sSig = setter.Signature!;
            var prop = new PropertyDefinition("Item", PropertyAttributes.None,
                PropertySignature.CreateInstance(sSig.ParameterTypes[^1], sSig.ParameterTypes.Take(sSig.ParameterTypes.Count - 1).ToList()));
            prop.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
            td.Properties.Add(prop);
            synthesizedIndexer = true;
        }
        if (synthesizedIndexer && !addedDefaultMember)
            AddDefaultMemberAttribute(module, td, "Item");


        for (var e = 0; e < def.EventCount; e++)
        {
            var ed = _md.Events[def.EventStart + e];
            if (ToTypeDefOrRef(module, ed.TypeIndex) is not { } evType) continue;
            var evName = _md.GetString(ed.NameIndex);
            var ev = new EventDefinition(evName, 0, evType);
            if (ed.Add >= 0 && _methodDefs[def.MethodStart + ed.Add] is { } add) ev.Semantics.Add(new MethodSemantics(add, MethodSemanticsAttributes.AddOn));
            if (ed.Remove >= 0 && _methodDefs[def.MethodStart + ed.Remove] is { } rem) ev.Semantics.Add(new MethodSemantics(rem, MethodSemanticsAttributes.RemoveOn));
            if (ev.Semantics.Count > 0)
            {
                // Field-like events keep their compiler-generated backing field in metadata. Dropping the Event
                // row in that case turned add_/remove_ into plain methods, so classes redeclaring the interface
                // no longer implemented it (CS0535/CS0470). The decompiler recognizes the backing field itself.
                td.Events.Add(ev);
                if (ed.Token != 0) attrTargets.Add((ed.Token, ev));
            }
        }
        RestoreInterfaceOverrides(module, t, td);
        RepairIndexerParameterNames(td);
        DisambiguateReturnOverloads(td, (name, original) =>
            _returnOverloads[(ImageOfType(t), _model.Types[t].FullName, name)] = original);
    }

    // C# reserves value for the final setter parameter. Rename index
    // parameters by position on both accessors before arguments become text.
    internal static void RepairIndexerParameterNames(TypeDefinition type)
    {
        foreach (var property in type.Properties)
        {
            if (property.SetMethod is not { } setter || property.Signature is not { ParameterTypes.Count: > 0 } signature)
                continue;
            var parameters = setter.ParameterDefinitions.Concat(property.GetMethod?.ParameterDefinitions ?? []).ToList();
            var names = parameters.Select(p => p.Name?.Value).ToHashSet(StringComparer.Ordinal);
            for (var index = 1; index <= signature.ParameterTypes.Count; index++)
            {
                if (!parameters.Any(p => p.Sequence == index && p.Name == "value")) continue;
                var name = "index";
                for (var suffix = 2; !names.Add(name); suffix++) name = "index" + suffix;
                foreach (var parameter in parameters.Where(p => p.Sequence == index)) parameter.Name = name;
                ShapeCounters.Hit("stub:indexer:value-parameter");
            }
        }
    }

    private int TypeDefOfTypeIndex(int typeIndex)
    {
        if (typeIndex < 0) return -1;
        if (_reg is not null && _reg.TryGetType(typeIndex, out var t))
        {
            if (t.Type == Il2CppTypeEnum.GenericInst)
            {
                var gc = _reg.ReadGenericClass(t.Data);
                t = _reg.GetTypeAt(gc.TypeVa);
            }
            return _names.ResolveTypeDefIndex(t);
        }
        _byvalToTypeDef ??= _md.TypeDefinitions.Select((x, i) => (x.ByvalTypeIndex, i)).Where(x => x.ByvalTypeIndex >= 0)
            .GroupBy(x => x.ByvalTypeIndex).ToDictionary(g => g.Key, g => g.First().i);
        return _byvalToTypeDef.GetValueOrDefault(typeIndex, -1);
    }

    private bool ImplementsInterfaceEvent(Il2CppTypeDefinition def, string evName)
    {
        var visited = new HashSet<int>();
        var queue = new Queue<int>();
        var cur = def;
        for (var hop = 0; hop < 16; hop++)
        {
            for (var i = 0; i < cur.InterfacesCount; i++)
            {
                var idx = TypeDefOfTypeIndex(_md.Interfaces[cur.InterfacesStart + i]);
                if (idx >= 0 && visited.Add(idx)) queue.Enqueue(idx);
            }
            var parentTd = TypeDefOfTypeIndex(cur.ParentIndex);
            if ((uint)parentTd >= (uint)_md.TypeDefinitions.Length) break;
            cur = _md.TypeDefinitions[parentTd];
        }
        while (queue.Count > 0)
        {
            var ii = queue.Dequeue();
            if ((uint)ii >= (uint)_md.TypeDefinitions.Length) continue;
            var iface = _md.TypeDefinitions[ii];
            for (var e = 0; e < iface.EventCount; e++)
            {
                var ifaceEvName = _md.GetString(_md.Events[iface.EventStart + e].NameIndex);
                if (evName == ifaceEvName || evName.EndsWith("." + ifaceEvName, StringComparison.Ordinal))
                    return true;
            }
            for (var i = 0; i < iface.InterfacesCount; i++)
            {
                var sub = TypeDefOfTypeIndex(_md.Interfaces[iface.InterfacesStart + i]);
                if (sub >= 0 && visited.Add(sub)) queue.Enqueue(sub);
            }
        }
        return false;
    }

    /// <summary>
    /// The base virtual method occupying this method's vtable slot, when the
    /// slot alone identifies it. Obfuscated overrides can carry a name that
    /// differs from the base declaration; the slot is the identity, and the
    /// source declaration necessarily used the base name.
    /// </summary>
    private string? BaseSlotMethodName(Il2CppMethodDefinition md)
    {
        if ((uint)md.DeclaringType >= (uint)_md.TypeDefinitions.Length) return null;
        var parent = TypeDefOfTypeIndex(_md.TypeDefinitions[md.DeclaringType].ParentIndex);
        var seen = new HashSet<int>();
        while (parent >= 0 && (uint)parent < (uint)_md.TypeDefinitions.Length && seen.Add(parent))
        {
            var pdef = _md.TypeDefinitions[parent];
            for (var i = pdef.MethodStart; i < pdef.MethodStart + pdef.MethodCount; i++)
            {
                var candidate = _md.Methods[i];
                if (candidate.Slot == md.Slot && (candidate.Flags & 0x0040) != 0
                    && candidate.ParameterCount == md.ParameterCount)
                    return _md.GetString(candidate.NameIndex);
            }
            parent = TypeDefOfTypeIndex(pdef.ParentIndex);
        }
        return null;
    }

    private MethodAttributes? BaseSlotMethodAccess(Il2CppMethodDefinition md, ModuleDefinition module)
    {
        if ((uint)md.DeclaringType >= (uint)_md.TypeDefinitions.Length) return null;
        var parent = TypeDefOfTypeIndex(_md.TypeDefinitions[md.DeclaringType].ParentIndex);
        var seen = new HashSet<int>();
        while (parent >= 0 && (uint)parent < (uint)_md.TypeDefinitions.Length && seen.Add(parent))
        {
            var pdef = _md.TypeDefinitions[parent];
            for (var i = pdef.MethodStart; i < pdef.MethodStart + pdef.MethodCount; i++)
            {
                var candidate = _md.Methods[i];
                if (candidate.Slot == md.Slot)
                    return (MethodAttributes)candidate.Flags & MethodAttributes.MemberAccessMask;
                // Slot indices do not always line up across the chain in this metadata, and
                // per-usage type records can duplicate the same type at different indices;
                // the overridden method is still uniquely identified by name and by resolved
                // signature type names.
                if (candidate.ParameterCount == md.ParameterCount
                    && _md.GetString(candidate.NameIndex) == _md.GetString(md.NameIndex)
                    && TypeFullName(module, candidate.ReturnType) is { } candRet
                    && candRet == TypeFullName(module, md.ReturnType)
                    && ParamsMatch(candidate, md, module))
                    return (MethodAttributes)candidate.Flags & MethodAttributes.MemberAccessMask;
            }
            parent = TypeDefOfTypeIndex(pdef.ParentIndex);
        }
        return null;
    }

    private bool ParamsMatch(Il2CppMethodDefinition a, Il2CppMethodDefinition b, ModuleDefinition module)
    {
        for (var p = 0; p < a.ParameterCount; p++)
        {
            if (TypeFullName(module, _md.Parameters[a.ParameterStart + p].TypeIndex) is not { } ta
                || ta != TypeFullName(module, _md.Parameters[b.ParameterStart + p].TypeIndex))
                return false;
        }
        return true;
    }

    private string? TypeFullName(ModuleDefinition module, int typeIndex)
    {
        if (_reg is null || !_reg.TryGetType(typeIndex, out _)) return null;
        try { return ToSig(module, typeIndex).FullName; }
        catch (Exception) { return null; }
    }

    private static void AddDefaultMemberAttribute(ModuleDefinition module, TypeDefinition td, string memberName)
    {
        if (td.CustomAttributes.Any(a => a.Constructor?.DeclaringType?.Name == "DefaultMemberAttribute")) return;
        var f = module.CorLibTypeFactory;
        var dmType = new TypeReference(module, f.CorLibScope, "System.Reflection", "DefaultMemberAttribute");
        var dmCtor = new MemberReference(dmType, ".ctor", MethodSignature.CreateInstance(f.Void, [f.String]));
        var caSig = new CustomAttributeSignature(new CustomAttributeArgument(f.String, memberName));
        td.CustomAttributes.Add(new CustomAttribute(dmCtor, caSig));
    }

}
