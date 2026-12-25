using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class MemoryResolver
{
    // ------------------------------------------------------------------ type helpers

    /// <summary>Whether a signature denotes a type C# requires to live in a <c>ref struct</c> (never boxable).</summary>
    internal bool IsByRefLikeType(TypeSignature? sig)
    {
        if (StubAssemblyBuilder.IsByRefLikeType(sig)) return true;
        // Cross-image references arrive as TypeReference rows, which carry no attributes alive
        // in this module: resolve through the metadata index to the stub definition instead.
        var td = TypeDefOf(sig);
        return td >= 0 && StubAssemblyBuilder.IsByRefLikeType(_stubs.GetTypeDef(td)?.ToTypeSignature(true));
    }

    internal (FieldExpr First, FieldExpr Second)? TryProjectPackedArgument(ArgExpr argument)
    {
        var type = argument.Type;
        if (type is ByReferenceTypeSignature || !SignatureComparer.Default.Equals(type, argument.Parameter.ParameterType)
            || SequentialRefLikeFields(argument, 16, [0, 8]) is not [var first, var second]
            || second.Type.ElementType is not (ElementType.I4 or ElementType.U4))
            return null;

        if (first.Type.ElementType is not (ElementType.I or ElementType.U or ElementType.I8 or ElementType.U8))
        {
            if (SequentialRefLikeFields(first, 8, [0]) is not [var wrapped]
                || wrapped.Type.ElementType is not (ElementType.I or ElementType.U or ElementType.I8 or ElementType.U8))
                return null;
            first = wrapped;
        }
        return (first, second);
    }

    private FieldExpr[]? SequentialRefLikeFields(Expr owner, int size, ReadOnlySpan<int> offsets)
    {
        if (owner.Type is not { IsValueType: true } ownerType || CallEmitter.HasOpenGenericParam(ownerType)
            || TypeDefOf(ownerType) is not (var typeDef and >= 0) || _ptr != 8 || _md.Version.HasTypeInlineArrays)
            return null;

        const uint defaultClassSizeAndPacking = (1u << 10) | (1u << 11);
        var def = _md.TypeDefinitions[typeDef];
        var reportedSize = _reg.GetValueTypeSize(typeDef);
        if (!def.IsValueType || !def.IsByRefLike || def.IsEnum || (def.Flags & 0x18) != 0x08
            || (def.Bitfield & defaultClassSizeAndPacking) != defaultClassSizeAndPacking
            || reportedSize != 0 && reportedSize != size
            || def.FieldStart < 0 || def.FieldStart > _md.Fields.Length - def.FieldCount)
            return null;
        if (def.GenericContainerIndex >= 0 && (ownerType is not GenericInstanceTypeSignature generic
            || (uint)def.GenericContainerIndex >= (uint)_md.GenericContainers.Length
            || generic.TypeArguments.Count != _md.GenericContainers[def.GenericContainerIndex].TypeArgc))
            return null;

        var result = new FieldExpr[offsets.Length];
        var instanceCount = 0;
        for (var ordinal = 0; ordinal < def.FieldCount; ordinal++)
        {
            var fieldIndex = def.FieldStart + ordinal;
            var fieldDef = _md.Fields[fieldIndex];
            if (!_reg.TryGetType(fieldDef.TypeIndex, out var nativeType)) return null;
            if ((nativeType.Attrs & 0x50) != 0) continue;
            if (instanceCount >= offsets.Length) return null;
            var offset = offsets[instanceCount];
            var reportedOffset = _reg.GetFieldOffset(typeDef, ordinal);
            if (reportedOffset > 0 && reportedOffset != ObjectHeaderSize + offset) return null;

            var field = new ResolvedField(fieldIndex, typeDef, offset, fieldDef.TypeIndex, false);
            if (FieldRef(field, ownerType) is not { } member) return null;
            result[instanceCount++] = new FieldExpr(owner, member, FieldType(field, ownerType));
        }
        return instanceCount == offsets.Length ? result : null;
    }

    private int DefinitionIndexOf(TypeSignature? sig)
    {
        if (sig is ByReferenceTypeSignature br) sig = br.BaseType;
        var core = sig switch
        {
            GenericInstanceTypeSignature generic => generic.GenericType,
            TypeDefOrRefSignature tdr => tdr.Type,
            _ => null,
        };
        return core is null ? -1 : _stubs.IndexOfTypeReference(core);
    }

    internal GenericInstanceTypeSignature? InstantiateAgainstBase(TypeSignature actual, int targetDef)
    {
        if (targetDef < 0) return null;
        var currentDef = DefinitionIndexOf(actual);
        for (var hop = 0; hop < 16 && (uint)currentDef < (uint)_md.TypeDefinitions.Length; hop++)
        {
            if (currentDef == targetDef) return actual as GenericInstanceTypeSignature;
            if (!_reg.TryGetType(_md.TypeDefinitions[currentDef].ParentIndex, out var parent)) return null;
            var parentSignature = _stubs.ToSig(_module, parent);
            actual = actual is GenericInstanceTypeSignature generic
                ? parentSignature.InstantiateGenericTypes(GenericContext.FromType(generic))
                : parentSignature;
            currentDef = DefinitionIndexOf(parentSignature);
        }
        return null;
    }

    /// <summary>Typedef index of a signature's underlying type (generic instances → definition), or -1.</summary>
    public int TypeDefOf(TypeSignature? sig)
    {
        if (sig is null) return -1;
        if (sig is ByReferenceTypeSignature br) sig = br.BaseType;
        if (sig is GenericInstanceTypeSignature g) sig = g.GenericType.ToTypeSignature(g.IsValueType);
        if (sig is not TypeDefOrRefSignature and not CorLibTypeSignature) return -1;
        var name = sig.FullName.Replace('/', '+');
        return _typeDefByName.GetValueOrDefault(name, -1);
    }

    /// <summary>Generic category of a type for shape counters; never a name.</summary>
    internal string TypeCategory(TypeSignature? sig)
    {
        if (sig is null) return "untyped";
        if (sig is ByReferenceTypeSignature br) return "byref-" + TypeCategory(br.BaseType);
        if (sig is SzArrayTypeSignature) return "array";
        if (sig is GenericParameterSignature) return "typeparam";
        if (sig is PointerTypeSignature) return "pointer";
        if (sig.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Char
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I1
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U1
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I2
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U2
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I4
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U4
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I8
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U8
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R4
            or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.R8)
            return "primitive";
        var td = TypeDefOf(sig);
        if (td < 0 || td >= _md.TypeDefinitions.Length)
            return sig.ElementType is AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object
                or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.String ? "class" : "primitive";
        var def = _md.TypeDefinitions[td];
        return def.IsInterface ? "interface" : def.IsEnum ? "enum" : def.IsValueType ? "struct" : "class";
    }

    /// <summary>
    /// Finer generic category for deref-provenance counters: distinguishes the
    /// runtime-layout types whose length/header offsets are not metadata fields
    /// (array base, string, object) from ordinary classes/structs. Only a fixed
    /// framework vocabulary is named; every other type stays a category.
    /// </summary>
    internal string SpecialTypeCategory(TypeSignature? sig)
    {
        if (sig is null) return "untyped";
        if (sig is ByReferenceTypeSignature br) return "byref-" + SpecialTypeCategory(br.BaseType);
        if (sig is SzArrayTypeSignature) return "szarray";
        if (sig is ArrayTypeSignature) return "mdarray";
        if (sig is GenericParameterSignature) return "typeparam";
        if (sig is PointerTypeSignature) return "pointer";
        if (sig is GenericInstanceTypeSignature) return "generic-inst-" + TypeCategory(sig);
        return sig.FullName switch
        {
            "System.Array" => "sys-array",
            "System.String" => "sys-string",
            "System.Object" => "sys-object",
            "System.ValueType" => "sys-valuetype",
            "System.Enum" => "sys-enum",
            "System.Delegate" or "System.MulticastDelegate" => "sys-delegate",
            "System.Type" => "sys-type",
            "System.IntPtr" or "System.UIntPtr" => "sys-intptr",
            _ => TypeCategory(sig),
        };
    }

    /// <summary>
    /// How a displacement sits against the receiver type's known instance-field
    /// map, for deref-decline counters: exact field, inside a field, in a gap,
    /// before the first / after the last field, no fields, or no typedef. The
    /// nearest field's distance/size/category are appended so a header/length
    /// offset (no field, fixed displacement) separates from a missed field.
    /// </summary>
    internal string FieldMapRelation(TypeSignature? receiverType, long disp, int size)
    {
        var td = TypeDefOf(receiverType);
        if (td < 0) return "relation=no-typedef:fields0:nearest=none";
        var fields = FieldsOf(td, receiverType).Where(f => !f.IsStatic)
            .OrderBy(f => f.Offset).ToList();
        if (fields.Count == 0) return "relation=no-fields:fields0:nearest=none";
        string relation;
        if (fields.Any(f => f.Offset == disp)) relation = "exact";
        else if (fields.Any(f => disp > f.Offset
                     && disp < f.Offset + Math.Max(1, ValueSize(FieldType(f, receiverType)))))
            relation = "containing";
        else if (disp < fields[0].Offset) relation = "before-first";
        else if (disp > fields[^1].Offset) relation = "after-last";
        else relation = "gap";
        var nearest = fields.OrderBy(f => Math.Abs(f.Offset - disp)).First();
        var delta = Math.Abs(nearest.Offset - disp);
        var nearestType = FieldType(nearest, receiverType);
        return $"relation={relation}:fields{Math.Min(fields.Count, 16)}"
            + $":nearestdelta{(delta == 0 ? "0" : delta <= 8 ? "le8" : delta <= 32 ? "le32" : "gt32")}"
            + $":nearestsize{Math.Min(ValueSize(nearestType), 32)}"
            + $":nearesttype={TypeCategory(nearestType)}";
    }

    public TypeSignature FieldType(ResolvedField f, TypeSignature? ownerSig)
    {
        var t = _stubs.ToSig(_module, f.TypeIndex);
        if (!ContainsGenericTypeParam(t)) return t;

        // A field belongs to its declaring class's generic scope. Inflate each parent from the
        // receiver upwards, so Derived : Base<int> accesses Base<T>'s fields with T = int.
        return DeclaringSignature(f.DeclaringTypeDef, ownerSig) is GenericInstanceTypeSignature instance
            ? SubstituteGenericType(t, instance)
            : t;
    }

    private TypeSignature? DeclaringSignature(int declaringDef, TypeSignature? ownerSig)
    {
        for (var depth = 0; depth < 32; depth++)
        {
            var ownerDef = TypeDefOf(ownerSig);
            if (ownerDef == declaringDef) return ownerSig;
            if ((uint)ownerDef >= (uint)_md.TypeDefinitions.Length
                || _md.TypeDefinitions[ownerDef].ParentIndex < 0
                || !_reg.TryGetType(_md.TypeDefinitions[ownerDef].ParentIndex, out var parent))
                break;
            var parentType = _stubs.ToSig(_module, parent);
            ownerSig = ownerSig is GenericInstanceTypeSignature generic ? SubstituteGenericType(parentType, generic) : parentType;
        }
        return null;
    }

    private static TypeSignature SubstituteGenericType(TypeSignature t, GenericInstanceTypeSignature gi) => t switch
    {
        GenericParameterSignature { ParameterType: GenericParameterType.Type } gp when gp.Index < gi.TypeArguments.Count =>
            gi.TypeArguments[gp.Index],
        GenericInstanceTypeSignature n when n.TypeArguments.Any(ContainsGenericTypeParam) =>
            new GenericInstanceTypeSignature(n.GenericType, n.IsValueType, n.TypeArguments.Select(a => SubstituteGenericType(a, gi)).ToArray()),
        SzArrayTypeSignature sz when ContainsGenericTypeParam(sz.BaseType) =>
            new SzArrayTypeSignature(SubstituteGenericType(sz.BaseType, gi)),
        ByReferenceTypeSignature br when ContainsGenericTypeParam(br.BaseType) =>
            new ByReferenceTypeSignature(SubstituteGenericType(br.BaseType, gi)),
        PointerTypeSignature ptr when ContainsGenericTypeParam(ptr.BaseType) =>
            new PointerTypeSignature(SubstituteGenericType(ptr.BaseType, gi)),
        _ => t,
    };

    private static bool ContainsGenericTypeParam(TypeSignature t) => t switch
    {
        GenericParameterSignature { ParameterType: GenericParameterType.Type } => true,
        GenericInstanceTypeSignature g => g.TypeArguments.Any(ContainsGenericTypeParam),
        SzArrayTypeSignature sz => ContainsGenericTypeParam(sz.BaseType),
        ByReferenceTypeSignature br => ContainsGenericTypeParam(br.BaseType),
        PointerTypeSignature ptr => ContainsGenericTypeParam(ptr.BaseType),
        _ => false,
    };

    public IFieldDescriptor? FieldRef(ResolvedField f) => _stubs.FieldRefFor(_module, f.FieldIndex, f.DeclaringTypeDef);

    /// <summary>
    /// An inherited generic field needs a member reference to its actual closed base. A reference to the open
    /// definition loses the field type even if the lift used the correct instantiated type for the store.
    /// </summary>
    private IFieldDescriptor? FieldRefForLoadedBase(ResolvedField f, TypeSignature? ownerSig)
    {
        if (_md.Version.Major < 21) return FieldRef(f, ownerSig);
        var field = FieldRef(f);
        if (ownerSig is GenericInstanceTypeSignature generic
            && (HasConcreteFieldLayout(generic)
                || field?.Signature is { FieldType: var fieldType } && ContainsGenericTypeParam(fieldType)
                    && !ContainsGenericTypeParam(generic) && f.DeclaringTypeDef == TypeDefOf(generic)))
            return FieldRef(f, ownerSig);
        if (field?.Signature is FieldSignature signature && TypeDefOf(ownerSig) != f.DeclaringTypeDef
            && DeclaringSignature(f.DeclaringTypeDef, ownerSig) is GenericInstanceTypeSignature declaring)
        {
            return new MemberReference(new TypeSpecification(declaring), field.Name, signature);
        }
        if (field is not null && ownerSig is GenericInstanceTypeSignature own
            && f.DeclaringTypeDef == TypeDefOf(own))
            return new MemberReference(new TypeSpecification(own), field.Name,
                new FieldSignature(_stubs.ToSig(_module, _md.Fields[f.FieldIndex].TypeIndex)));
        return field;
    }

    public IFieldDescriptor? FieldRef(ResolvedField f, TypeSignature? ownerSig)
    {
        var fr = FieldRef(f);
        if (fr is null) return null;
        if (ownerSig is GenericInstanceTypeSignature gi && f.DeclaringTypeDef == TypeDefOf(gi)
            && fr.Signature is FieldSignature fs)
            return new MemberReference(new TypeSpecification(gi), fr.Name, fs);
        return fr;
    }

    public int FindFieldOffset(FieldExpr fe)
    {
        var td = TypeDefOf(fe.Instance.Type);
        if (td < 0) return -1;
        foreach (var rf in FieldsOf(td, fe.Instance.Type))
        {
            if (rf.IsStatic) continue;
            if (FieldRef(rf, fe.Instance.Type) is { } fr && fr.Name == fe.Field.Name)
                return rf.Offset;
        }
        return -1;
    }

    public IFieldDescriptor? ResolveFieldRefDescriptor(int fieldRefIndex)
    {
        if ((uint)fieldRefIndex >= (uint)_md.FieldRefs.Length) return null;
        var fr = _md.FieldRefs[fieldRefIndex];
        if (!_reg.TryGetType(fr.TypeIndex, out var t)) return null;
        var declTd = _names.ResolveTypeDefIndex(t);
        if ((uint)declTd >= (uint)_md.TypeDefinitions.Length) return null;
        var absIdx = _md.TypeDefinitions[declTd].FieldStart + fr.FieldIndex;
        return (uint)absIdx < (uint)_md.Fields.Length ? _stubs.FieldRefFor(_module, absIdx, declTd) : null;
    }

}
