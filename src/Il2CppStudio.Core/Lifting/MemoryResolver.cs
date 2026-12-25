using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;
using ElementType = AsmResolver.PE.DotNet.Metadata.Tables.ElementType;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Address of an lvalue (struct local / argument / field), i.e. ldloca / ldarga / ldflda / ldsflda.</summary>
public sealed class AddressExpr(Expr target) : Expr
{
    public Expr Target => target;
    public override ValueKind Kind => ValueKind.Native;
    public override void Emit(EmitContext ctx)
    {
        switch (target)
        {
            case LocalExpr l when l.Type is ByReferenceTypeSignature: ctx.IL.Add(CilOpCodes.Ldloc, l.Local); break;
            case LocalExpr l: ctx.IL.Add(CilOpCodes.Ldloca, l.Local); break;
            case ArgExpr a when a.Type is ByReferenceTypeSignature: ctx.IL.Add(CilOpCodes.Ldarg, a.Parameter); break;
            case ArgExpr a: ctx.IL.Add(CilOpCodes.Ldarga, a.Parameter); break;
            case ThisStructExpr: ctx.IL.Add(CilOpCodes.Ldarg_0); break;   // value-type `this` is already a managed pointer
            case IndirectStructExpr i: i.Address.Emit(ctx); break;
            case FieldExpr f:
                if (f.Instance.Kind == ValueKind.Struct && f.Instance is LocalExpr or ArgExpr or ThisStructExpr or IndirectStructExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
                    new AddressExpr(f.Instance).Emit(ctx);
                else
                    f.Instance.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Ldflda, f.Field);
                break;
            case StaticFieldExpr s: ctx.IL.Add(CilOpCodes.Ldsflda, s.Field); break;
            case ArrayElementExpr ae:
                ae.Array.Emit(ctx);
                Expr.EmitAs(ctx, ae.Index, ctx.Module.CorLibTypeFactory.Int32);
                ctx.IL.Add(CilOpCodes.Ldelema, ae.Type.ToTypeDefOrRef());
                break;
            default: ctx.Native("&" + target.Describe()); break;
        }
    }
}

/// <summary>
/// An 8/16-byte chunk of a struct moved through a GPR/XMM register (struct copy idiom).
/// When the chunk provably covers a whole value — the entire struct at offset 0, or one
/// field exactly — <see cref="ProvenValue"/> carries that value and a typed consumer
/// (<see cref="Expr.EmitAs"/>) emits it instead of native residue. A chunk that covers
/// only part of a value, straddles a field, or whose layout is unproven keeps
/// <see cref="ProvenValue"/> null and stays visible residue: reconstructing it would
/// invent the uncovered bytes.
/// </summary>
public sealed class StructChunkExpr(Expr source, int offset, int size) : Expr
{
    public Expr Source => source;
    public int Offset => offset;
    public int Size => size;

    /// <summary>Whole-struct or exact-field value this chunk covers, when proven at creation.</summary>
    public Expr? ProvenValue { get; init; }

    /// <summary>
    /// Exact packed bits when every chunk byte is covered by a proven scalar
    /// field; a numeric consumer emits this instead of native residue.
    /// </summary>
    public Expr? PackedValue { get; init; }

    /// <summary>Generic coverage class for shape counters: whole/field/fields/partial/unknown.</summary>
    public string Coverage { get; init; } = "unknown";

    public override ValueKind Kind => ValueKind.I8;
    public override void Emit(EmitContext ctx)
    {
        ShapeCounters.Hit($"struct-chunk-emit:source={source.GetType().Name}/{source.Kind}:offset{offset}:size{size}:coverage={Coverage}");
        if (ShapeCounters.Enabled && Coverage is "whole" or "field")
        {
            // Ceiling instrument: which typed consumer shape still emits a
            // full-coverage chunk bare (our own method names only).
            var frames = new System.Diagnostics.StackTrace(1, false).GetFrames()
                .Select(f => f.GetMethod()?.Name ?? "?").Take(4);
            ShapeCounters.Hit($"struct-chunk-emit-caller:coverage={Coverage}:{string.Join(">", frames)}");
        }
        if (PackedValue is not null
            && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_STRUCT_PACKED_CHUNK") != "1")
        {
            ShapeCounters.Hit($"struct-chunk-packed-emit:size{size}:coverage={Coverage}");
            PackedValue.Emit(ctx);
            return;
        }
        ctx.Native($"struct_chunk({source.Describe()}+0x{offset:X}, {size})");
    }
}

/// <summary>A field matched by native offset, with its declaring type definition index.</summary>
public readonly record struct ResolvedField(int FieldIndex, int DeclaringTypeDef, int Offset, int TypeIndex, bool IsStatic);

/// <summary>
/// Resolves native memory operands against IL2CPP object layouts: instance fields (fieldOffsets, with the
/// 16-byte header removed for unboxed value types), static fields (Il2CppClass::static_fields + offset),
/// arrays (max_length at 0x18, data at 0x20), strings (length at 0x10), the klass pointer at [obj+0] and the
/// vtable (VirtualInvokeData[] at klass+0x138).
/// </summary>
public sealed partial class MemoryResolver
{
    public const int StaticFieldsOffset64 = 0xB8;
    public const int StaticFieldsOffset64V108 = 0x98;
    public const int VTableOffset64 = 0x138;
    public const int VTableOffset64V108 = 0x130;

    /// <summary>Il2CppClass::element_class (after image, gc_desc, name, namespaze, byval_arg, this_arg) on 64-bit v24+.</summary>
    public const int ElementClassOffset64 = 0x40;
    public const int ArrayLengthOffset64 = 0x18;
    public const int ArrayDataOffset64 = 0x20;
    public const int StringLengthOffset64 = 0x10;

    private readonly int _ptr;

    /// <summary>Pointer width of the image being lifted (8 for x64/ARM64, 4 for wasm32/ARMv7/x86).</summary>
    public int PointerSize => _ptr;

    // Il2CppClass/Il2CppObject/Il2CppArray/Il2CppString layouts differ with pointer width (and v108 reordered Il2CppClass).
    public int StaticFieldsOffset => StaticFieldsOffsetFor(_ptr, _md.Version.Major);
    internal static int StaticFieldsOffsetFor(int pointerSize, int majorVersion) => pointerSize == 8
        ? (majorVersion >= 108 ? StaticFieldsOffset64V108 : StaticFieldsOffset64)
        : (majorVersion >= 108 ? 0x4C : majorVersion < 21 ? 0x50 : 0x5C);
    public int RgctxDataOffset => StaticFieldsOffset + _ptr;
    public int MethodInfoKlassOffset => _ptr == 8
        ? (_md.Version.Major >= 29 ? 0x20 : 0x18)
        : (_md.Version.Major >= 29 ? 0x10 : 0x0C);
    public int MethodInfoRgctxOffset => _ptr == 8 ? 0x38 : 0x1C;
    public int VTableOffset => _ptr == 8
        ? (_md.Version.Major >= 108 && !_hasTypeObjectField ? VTableOffset64V108 : VTableOffset64)
        : (_md.Version.Major >= 29 ? 0xC0 : 0xB8);
    internal static ulong TypeHierarchyOffset64For(int metadataMajor) =>
        metadataMajor >= 108 ? 0xA8UL : metadataMajor == 107 ? 0xB0UL : 0xC8UL;
    internal static ulong TypeHierarchyDepthOffset64For(int metadataMajor, bool hasTypeObjectField) =>
        metadataMajor >= 108 && !hasTypeObjectField ? 0x128UL : 0x130UL;
    public ulong TypeHierarchyOffset64 => TypeHierarchyOffset64For(_md.Version.Major);
    public ulong TypeHierarchyDepthOffset64 => TypeHierarchyDepthOffset64For(_md.Version.Major, _hasTypeObjectField);
    public int VTableEntrySize => _ptr * 2;
    public int ElementClassOffset => _ptr == 8 ? ElementClassOffset64 : (_md.Version.Major < 21 ? 0x18 : 0x20);
    public int ArrayLengthOffset => _ptr == 8 ? ArrayLengthOffset64 : 0x0C;
    public int ArrayDataOffset => _ptr == 8 ? ArrayDataOffset64 : 0x10;
    public int StringLengthOffset => _ptr == 8 ? StringLengthOffset64 : 0x08;
    /// <summary>Il2CppString chars follow klass/monitor/length: 0x14 on 64-bit, 0x0C on 32-bit.</summary>
    public int StringCharsOffset => StringLengthOffset + 4;
    public int ObjectHeaderSize => _ptr * 2;

    private readonly GlobalMetadata _md;
    private readonly MetadataModel _model;
    private readonly Il2CppRegistration _reg;
    private readonly TypeNameService _names;
    private readonly StubAssemblyBuilder _stubs;
    private readonly ModuleDefinition _module;
    private readonly Dictionary<string, int> _typeDefByName;
    private readonly Dictionary<int, List<ResolvedField>> _fieldsCache = [];
    private readonly Dictionary<(int TypeDef, string OwnerFullName), List<ResolvedField>> _genericFieldsCache = [];
    public Action<EmitContext, Expr, Expr>? BeforeFieldStored { get; set; }
    public Action<Expr, Expr>? OnFieldStored { get; set; }
    internal int CurrentMethodIndex { get; init; } = -1;

    /// <summary>Unique spill origin of a local, when the lifter recorded one (affine index expansion).</summary>
    internal Func<AsmResolver.DotNet.Code.Cil.CilLocalVariable, Expr?>? SpillOriginResolver { get; set; }

    private readonly bool _hasTypeObjectField;

    public MemoryResolver(GlobalMetadata md, MetadataModel model, Il2CppRegistration reg, TypeNameService names, StubAssemblyBuilder stubs,
        ModuleDefinition module, Dictionary<string, int> typeDefByName, int? pointerSize = null, bool hasTypeObjectField = false)
    {
        _md = md; _model = model; _reg = reg; _names = names; _stubs = stubs; _module = module; _typeDefByName = typeDefByName;
        _ptr = pointerSize ?? reg.Ptr;
        _hasTypeObjectField = hasTypeObjectField;
    }

    public static Dictionary<string, int> BuildTypeIndex(MetadataModel model)
    {
        var d = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (var t in model.Types) d.TryAdd(t.FullName, t.Index);
        return d;
    }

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

    /// <summary>All fields of a type and its base types with native offsets (instance) or static-data offsets.</summary>
    public IReadOnlyList<ResolvedField> FieldsOf(int typeDef)
    {
        if (_fieldsCache.TryGetValue(typeDef, out var cached)) return cached;
        var list = new List<ResolvedField>();
        var seen = new HashSet<int>();
        var current = typeDef;
        while ((uint)current < (uint)_md.TypeDefinitions.Length && seen.Add(current))
        {
            var (declared, needsNaturalLayout) = DeclaredFields(current);
            list.AddRange(needsNaturalLayout ? NaturalLayoutFields(current, declared) : declared);
            var def = _md.TypeDefinitions[current];
            if (def.ParentIndex < 0 || !_reg.TryGetType(def.ParentIndex, out var parent)) break;
            current = _names.ResolveTypeDefIndex(parent);
        }
        _fieldsCache[typeDef] = list;
        return list;
    }

    /// <summary>
    /// Fields declared by one type, with reported instance offsets made absolute where they turn out to be relative to
    /// the instance fields' start. The second value says the reported table describes no usable layout at all.
    /// </summary>
    private (List<ResolvedField> Fields, bool NeedsNaturalLayout) DeclaredFields(int typeDef)
    {
        var def = _md.TypeDefinitions[typeDef];
        var fields = new List<ResolvedField>(def.FieldCount);
        var needsNaturalLayout = false;
        for (var k = 0; k < def.FieldCount; k++)
        {
            var fi = def.FieldStart + k;
            var fd = _md.Fields[fi];
            var isStatic = _reg.TryGetType(fd.TypeIndex, out var ft) && (ft.Attrs & 0x10) != 0;
            var isLiteral = (ft.Attrs & 0x40) != 0;
            if (isLiteral) continue;
            var off = _reg.GetFieldOffset(typeDef, k);
            if (off < 0)
            {
                // No reported offset at all: the only recourse is a synthesized layout for the whole type.
                if (!isStatic) needsNaturalLayout = true;
                continue;
            }
            if (!isStatic && def.IsValueType)
            {
                off -= ObjectHeaderSize;
                // Open generic value types can report 0 for every field offset; after removing the
                // object header that is negative, so the table is unusable and needs natural layout.
                if (off < 0)
                {
                    needsNaturalLayout = true;
                    continue;
                }
            }
            fields.Add(new ResolvedField(fi, typeDef, off, fd.TypeIndex, isStatic));
        }
        // An open generic definition can report an unusable table: zero for every instance field. Duplicate offsets
        // cannot describe distinct slots there, but explicit-layout unions intentionally overlap their fields.
        var explicitLayout = (def.Flags & 0x18) == 0x10;
        var instanceOffsets = fields.Where(f => !f.IsStatic).Select(f => f.Offset).ToList();
        if (!explicitLayout && instanceOffsets.Count > 1 && instanceOffsets.Distinct().Count() < instanceOffsets.Count)
            needsNaturalLayout = true;
        // A definition can also report offsets relative to the instance fields' start (0, 8, …) instead of absolutely
        // (0x10, 0x18, …). No instance field lives in the object header, so a non-negative offset below it, with the
        // rest in order, means the table is header-relative and the header has to be added.
        var instance = fields.Where(f => !f.IsStatic).Select(f => f.Offset).ToList();
        if (!needsNaturalLayout && !def.IsValueType && instance.Count > 0 && instance.Min() < ObjectHeaderSize
            && instance.Min() >= 0
            && fields.Where(f => !f.IsStatic && f.Offset >= 0).Select(f => f.Offset).SequenceEqual(
                fields.Where(f => !f.IsStatic && f.Offset >= 0).Select(f => f.Offset).Distinct().Order()))
        {
            for (var i = 0; i < fields.Count; i++)
                if (!fields[i].IsStatic && fields[i].Offset >= 0)
                    fields[i] = fields[i] with { Offset = fields[i].Offset + ObjectHeaderSize };
        }
        return (fields, needsNaturalLayout);
    }

    /// <summary>
    /// Natural-alignment layout for a type whose reported offsets are unusable: statics keep their data offsets and
    /// instance fields are packed after the reported instance size of the base type.
    /// </summary>
    private List<ResolvedField> NaturalLayoutFields(int typeDef, List<ResolvedField> declared)
    {
        var def = _md.TypeDefinitions[typeDef];
        var fields = declared.Where(f => f.IsStatic).ToList();
        var cursor = def.IsValueType ? 0 : ObjectHeaderSize;
        if (!def.IsValueType && def.ParentIndex >= 0 && _reg.TryGetType(def.ParentIndex, out var baseType))
        {
            // Reported instance sizes already include the header and inherited fields.
            var baseTypeDef = _names.ResolveTypeDefIndex(baseType);
            cursor = Math.Max(cursor, _reg.GetInstanceSize(baseTypeDef));
        }
        for (var k = 0; k < def.FieldCount; k++)
        {
            var fi = def.FieldStart + k;
            var fd = _md.Fields[fi];
            var isStatic = _reg.TryGetType(fd.TypeIndex, out var ft) && (ft.Attrs & 0x10) != 0;
            var isLiteral = (ft.Attrs & 0x40) != 0;
            if (isLiteral || isStatic) continue;
            var fType = _stubs.ToSig(_module, fd.TypeIndex);
            var align = FieldAlignment(fType);
            cursor = (cursor + align - 1) / align * align;
            var off = cursor;
            cursor += Math.Max(1, ValueSize(fType));
            fields.Add(new ResolvedField(fi, typeDef, off, fd.TypeIndex, false));
        }
        return fields;
    }

    /// <summary>Fields of a type, computing natural-alignment layout for closed generic instantiations whose open definition has unknown offsets.</summary>
    public IReadOnlyList<ResolvedField> FieldsOf(int typeDef, TypeSignature? ownerSig)
    {
        var baseFields = FieldsOf(typeDef);
        if (ownerSig is not GenericInstanceTypeSignature generic)
            return baseFields;
        // These generic types lay out their concrete fields in declaration order. The open
        // definition may instead report offsets for pointer-sized shared payloads.
        var closedLayout = HasConcreteFieldLayout(typeDef, generic);
        var totalInstanceFields = 0;
        var countSeen = new HashSet<int>();
        var countCur = typeDef;
        while ((uint)countCur < (uint)_md.TypeDefinitions.Length && countSeen.Add(countCur))
        {
            var cdef = _md.TypeDefinitions[countCur];
            for (var k = 0; k < cdef.FieldCount; k++)
            {
                var fd = _md.Fields[cdef.FieldStart + k];
                var isStaticOrLiteral = _reg.TryGetType(fd.TypeIndex, out var ft) && (ft.Attrs & 0x50) != 0;
                if (!isStaticOrLiteral) totalInstanceFields++;
            }
            if (cdef.ParentIndex < 0 || !_reg.TryGetType(cdef.ParentIndex, out var cparent)) break;
            countCur = _names.ResolveTypeDefIndex(cparent);
        }
        if (!closedLayout && baseFields.Where(f => !f.IsStatic).Select(f => f.Offset).Distinct().Count() >= totalInstanceFields)
            return baseFields;
        var cacheKey = (typeDef, ownerSig.FullName);
        if (_genericFieldsCache.TryGetValue(cacheKey, out var cached)) return cached;
        if (closedLayout)
            Diagnostics.ShapeCounters.Hit("generic-layout:closed-value");
        var knownOffsets = new Dictionary<int, int>();
        foreach (var f in baseFields)
            if (!f.IsStatic && (!closedLayout || f.DeclaringTypeDef != typeDef))
                knownOffsets[f.FieldIndex] = f.Offset;

        var list = new List<ResolvedField>();
        var seen = new HashSet<int>();
        var current = typeDef;
        var cursor = 0;
        var initializedCursor = false;
        while ((uint)current < (uint)_md.TypeDefinitions.Length && seen.Add(current))
        {
            var def = _md.TypeDefinitions[current];
            if (!initializedCursor)
            {
                cursor = def.IsValueType ? 0 : ObjectHeaderSize;
                initializedCursor = true;
            }
            for (var k = 0; k < def.FieldCount; k++)
            {
                var fi = def.FieldStart + k;
                var fd = _md.Fields[fi];
                var isStatic = _reg.TryGetType(fd.TypeIndex, out var ft) && (ft.Attrs & 0x10) != 0;
                var isLiteral = (ft.Attrs & 0x40) != 0;
                if (isLiteral || isStatic) continue;
                var fType = FieldType(new ResolvedField(fi, current, 0, fd.TypeIndex, false), ownerSig);
                // Reuse the normalized (header-adjusted) offset the definition already knew; only fields whose
                // offset stayed unknown fall back to a synthesized natural-alignment slot.
                var off = knownOffsets.TryGetValue(fi, out var knownOff) ? knownOff : -1;
                if (off < 0)
                {
                    var align = FieldAlignment(fType);
                    cursor = (cursor + align - 1) / align * align;
                    off = cursor;
                }
                var fsz = Math.Max(1, ValueSize(fType));
                cursor = Math.Max(cursor, off + fsz);
                list.Add(new ResolvedField(fi, current, off, fd.TypeIndex, false));
            }
            if (def.ParentIndex < 0 || !_reg.TryGetType(def.ParentIndex, out var parent)) break;
            current = _names.ResolveTypeDefIndex(parent);
        }
        _genericFieldsCache[cacheKey] = list;
        return list;
    }

    private int FieldAlignment(TypeSignature t, int depth = 0)
    {
        if (depth >= 8) return _ptr;
        switch (Expr.KindOf(t))
        {
            case ValueKind.I4:
                return Math.Min(_ptr, ValueSize(t, depth));
            case ValueKind.R4:
                return Math.Min(_ptr, 4);
            case ValueKind.Struct:
                var td = TypeDefOf(t);
                if (td < 0) return _ptr;
                var maxAlign = 1;
                foreach (var f in FieldsOf(td, t))
                {
                    if (f.IsStatic) continue;
                    var fa = FieldAlignment(FieldType(f, t), depth + 1);
                    if (fa > maxAlign) maxAlign = fa;
                }
                return Math.Min(_ptr, maxAlign);
            default:
                return _ptr;
        }
    }

    internal bool IsEnum(TypeSignature sig) => IsEnumType(sig);

    private bool IsEnumType(TypeSignature sig) =>
        TypeDefOf(sig) is var td and >= 0 && (uint)td < (uint)_md.TypeDefinitions.Length && _md.TypeDefinitions[td].IsEnum;

    private static bool HasConcreteFieldLayout(GenericInstanceTypeSignature type) =>
        type.GenericType.FullName == "System.Nullable`1"
        || !type.TypeArguments.Any(ContainsGenericTypeParam)
        && (type.GenericType.FullName == "System.Collections.Generic.KeyValuePair`2"
            || type.GenericType.Name?.Value.StartsWith("<>f__AnonymousType", StringComparison.Ordinal) == true);

    /// <summary>
    /// A closed generic value type lays out its substituted fields in
    /// declaration order at natural alignment. The open definition instead
    /// reports offsets for pointer-sized shared payloads, so a small
    /// instantiation (two int32 arguments) reports a trailing field four
    /// bytes past its native slot and an element size four bytes too large.
    /// Explicit-layout definitions keep their reported offsets, and any
    /// field whose substituted struct type cannot be resolved declines the
    /// synthesized layout rather than guessing its size.
    /// </summary>
    private bool IsClosedGenericValueLayout(int typeDef, GenericInstanceTypeSignature type)
    {
        if ((uint)typeDef >= (uint)_md.TypeDefinitions.Length) return false;
        var def = _md.TypeDefinitions[typeDef];
        if (!def.IsValueType || (def.Flags & 0x18) == 0x10) return false;
        if (type.TypeArguments.Any(ContainsGenericTypeParam)) return false;
        for (var k = 0; k < def.FieldCount; k++)
        {
            var fd = _md.Fields[def.FieldStart + k];
            var isStaticOrLiteral = _reg.TryGetType(fd.TypeIndex, out var ft) && (ft.Attrs & 0x50) != 0;
            if (isStaticOrLiteral) continue;
            var fieldType = FieldType(new ResolvedField(def.FieldStart + k, typeDef, 0, fd.TypeIndex, false), type);
            if (Expr.KindOf(fieldType) == ValueKind.Struct && TypeDefOf(fieldType) < 0)
                return false;
        }
        return true;
    }

    private bool HasConcreteFieldLayout(int typeDef, GenericInstanceTypeSignature type) =>
        HasConcreteFieldLayout(type) || IsClosedGenericValueLayout(typeDef, type);

    private IReadOnlyList<ResolvedField> InstanceFields(int typeDef, TypeSignature? owner) =>
        owner is GenericInstanceTypeSignature generic && HasConcreteFieldLayout(typeDef, generic)
            ? FieldsOf(typeDef, generic)
            : FieldsOf(typeDef);

    public ResolvedField? FindInstanceField(int typeDef, long offset) => FindInstanceField(typeDef, offset, null);

    private ResolvedField? FindInstanceField(int typeDef, long offset, TypeSignature? owner)
    {
        if ((uint)typeDef < (uint)_md.TypeDefinitions.Length && _md.TypeDefinitions[typeDef].IsEnum) return null;
        return InstanceFields(typeDef, owner).Where(f => !f.IsStatic && f.Offset == offset).Cast<ResolvedField?>().FirstOrDefault();
    }

    public ResolvedField? FindStaticField(int typeDef, long offset, TypeSignature? ownerSig = null)
    {
        if ((uint)typeDef >= (uint)_md.TypeDefinitions.Length) return null;
        // Statics are per declaring type only (no inheritance).
        var direct = FieldsOf(typeDef).Where(f => f.IsStatic && f.DeclaringTypeDef == typeDef && f.Offset == offset).Cast<ResolvedField?>().FirstOrDefault();
        if (direct is not null || ownerSig is not GenericInstanceTypeSignature) return direct;
        return ComputedStaticFields(typeDef, ownerSig).Where(f => f.Offset == offset).Cast<ResolvedField?>().FirstOrDefault();
    }

    private List<ResolvedField> ComputedStaticFields(int typeDef, TypeSignature ownerSig)
    {
        var list = new List<ResolvedField>();
        var def = _md.TypeDefinitions[typeDef];
        var cursor = 0;
        for (var k = 0; k < def.FieldCount; k++)
        {
            var fi = def.FieldStart + k;
            var fd = _md.Fields[fi];
            var isStatic = _reg.TryGetType(fd.TypeIndex, out var ft) && (ft.Attrs & 0x10) != 0;
            var isLiteral = (ft.Attrs & 0x40) != 0;
            if (!isStatic || isLiteral) continue;
            var probe = new ResolvedField(fi, typeDef, 0, fd.TypeIndex, true);
            var fType = FieldType(probe, ownerSig);
            var rawOff = _reg.GetFieldOffset(typeDef, k);
            var align = FieldAlignment(fType);
            var off = rawOff >= 0 && (list.Count == 0 || rawOff > 0) ? rawOff : (cursor + align - 1) / align * align;
            cursor = Math.Max(cursor, off + Math.Max(1, ValueSize(fType)));
            list.Add(new ResolvedField(fi, typeDef, off, fd.TypeIndex, true));
        }
        return list;
    }

    /// <summary>Field of a value type that starts at <paramref name="offset"/>, descending into nested structs.</summary>
    public Expr? StructField(Expr structValue, int typeDef, long offset, int depth = 0, int desiredSize = 0, ValueKind? desiredKind = null, bool stopAtExactField = false)
    {
        if (depth > 6) return null;
        if ((uint)typeDef < (uint)_md.TypeDefinitions.Length && _md.TypeDefinitions[typeDef].IsEnum) return null;
        var fields = FieldsOf(typeDef, structValue.Type).Where(f => !f.IsStatic).OrderBy(f => f.Offset).ToList();
        (FieldExpr Field, TypeSignature Type, int Size)? firstExact = null;
        foreach (var f in fields)
        {
            var ft = FieldType(f, structValue.Type);
            var size = ValueSize(ft);
            if (f.Offset == offset && FieldRef(f, structValue.Type) is { } fr)
            {
                var fe = new FieldExpr(structValue, fr, ft);
                if (desiredKind is { } dk && Expr.KindOf(ft) != dk)
                {
                    firstExact ??= (fe, ft, size);
                    continue;
                }
                // Offset 0 of a nested struct: prefer the innermost scalar unless caller asked for the whole nested struct size.
                var inner = TypeDefOf(ft);
                return !stopAtExactField && inner >= 0 && _md.TypeDefinitions[inner].IsValueType && Expr.KindOf(ft) == ValueKind.Struct
                    && (desiredSize == 0 || desiredSize < size)
                    ? StructField(fe, inner, 0, depth + 1, desiredSize, desiredKind, stopAtExactField) ?? fe
                    : fe;
            }
            if (offset > f.Offset && offset < f.Offset + size && FieldRef(f, structValue.Type) is { } nr)
            {
                if (Expr.KindOf(ft) == ValueKind.Struct)
                {
                    var inner = TypeDefOf(ft);
                    if (inner >= 0) return StructField(new FieldExpr(structValue, nr, ft), inner, offset - f.Offset, depth + 1, desiredSize, desiredKind, stopAtExactField);
                }
                if (Expr.KindOf(ft) is ValueKind.I4 or ValueKind.I8)
                {
                    var k = Expr.KindOf(ft);
                    return new BinaryExpr(CilOpCodes.Shr_Un, new FieldExpr(structValue, nr, ft), new ConstExpr((int)((offset - f.Offset) * 8), ValueKind.I4), k);
                }
            }
        }
        if (firstExact is { } exact)
        {
            var inner = TypeDefOf(exact.Type);
            return !stopAtExactField && inner >= 0 && _md.TypeDefinitions[inner].IsValueType && Expr.KindOf(exact.Type) == ValueKind.Struct
                && (desiredSize == 0 || desiredSize < exact.Size)
                ? StructField(exact.Field, inner, 0, depth + 1, desiredSize, desiredKind, stopAtExactField) ?? exact.Field
                : exact.Field;
        }
        return null;
    }

    /// <summary>Byte size of a value of the given type as laid out natively.</summary>
    public int ValueSize(TypeSignature t, int depth = 0)
    {
        switch (Expr.KindOf(t))
        {
            case ValueKind.I4:
                return t.ElementType switch
                {
                    AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I1
                        or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U1 => 1,
                    AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Char or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.I2
                        or AsmResolver.PE.DotNet.Metadata.Tables.ElementType.U2 => 2,
                    _ => 4,
                };
            case ValueKind.R4: return 4;
            case ValueKind.Struct:
                var td = TypeDefOf(t);
                if (td < 0) return _ptr;
                if (t is not GenericInstanceTypeSignature)
                {
                    var regSize = _reg.GetValueTypeSize(td);
                    if (regSize > 0) return regSize;
                }
                if (depth >= 8) return _ptr;
                var computed = 0;
                var maxAlign = 1;
                foreach (var f in FieldsOf(td, t))
                {
                    if (f.IsStatic) continue;
                    var fType = FieldType(f, t);
                    var fsz = Math.Max(1, ValueSize(fType, depth + 1));
                    var align = FieldAlignment(fType, depth + 1);
                    if (align > maxAlign) maxAlign = align;
                    computed = (computed + align - 1) / align * align;
                    if (f.Offset > computed) computed = f.Offset;
                    computed += fsz;
                }
                var structAlign = Math.Min(_ptr, maxAlign);
                return computed > 0 ? (computed + structAlign - 1) / structAlign * structAlign : _ptr;
            default: return _ptr;
        }
    }

    /// <summary>Matches a value-type receiver address to a field (possibly nested) of the enclosing struct's reported layout.</summary>
    internal AddressExpr? ResolveThisFieldAddress(Expr receiver, TypeSignature expectedType)
    {
        if (!TryGetThisOffset(receiver, out var instance, out var offset)
            || instance.Type is not { IsValueType: true } owner
            || SignatureComparer.Default.Equals(owner, expectedType))
            return null;
        if (ResolveFieldAtOffset(instance, owner, offset, 0) is not { } resolved
            || !SignatureComparer.Default.Equals(resolved.Type, expectedType))
            return null;
        return new AddressExpr(resolved.Field);
    }

    internal AddressExpr? ResolveByRefFieldAddress(Expr pointer, TypeSignature expectedType)
    {
        if (TryGetThisOffset(pointer, out var instance, out var offset))
            return ResolveExactFieldAddress(instance, instance.Type, offset, expectedType, 0);

        var (basePointer, displacement) = pointer switch
        {
            BinaryExpr { Op.Code: CilCode.Add, Left: var vertex, Right: ConstExpr { Value: >= 0 and var delta } } => (vertex, delta),
            BinaryExpr { Op.Code: CilCode.Add, Left: ConstExpr { Value: >= 0 and var delta }, Right: var vertex } => (vertex, delta),
            _ => (pointer, 0L),
        };
        var storage = basePointer switch
        {
            AddressExpr { Target.Type.IsValueType: true } address => address.Target,
            (ArgExpr or LocalExpr) and { Type: ByReferenceTypeSignature { BaseType.IsValueType: true } reference } =>
                new IndirectStructExpr(reference.BaseType, basePointer),
            _ => null
        };
        return storage?.Type is { } type && (displacement != 0 || !SignatureComparer.Default.Equals(type, expectedType))
            ? ResolveExactFieldAddress(storage, type, displacement, expectedType, 0) : null;
    }

    private AddressExpr? ResolveExactFieldAddress(Expr instance, TypeSignature owner, long offset, TypeSignature expectedType, int depth)
    {
        if (offset == 0 && SignatureComparer.Default.Equals(owner, expectedType)) return new AddressExpr(instance);
        if (depth == 6 || !owner.IsValueType || TypeDefOf(owner) is not (>= 0 and var typeDef) || _md.TypeDefinitions[typeDef].IsEnum
            || _stubs.TypeRefFor(_module, typeDef) is not { } ownerRef
            || !SignatureComparer.Default.Equals(owner is GenericInstanceTypeSignature generic ? generic.GenericType : owner.ToTypeDefOrRef(), ownerRef))
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        var exact = needsNaturalLayout
            ? offset == 0 ? FirstSequentialInstanceField(typeDef) : null
            : UniqueFieldCoveringOffset(fields, owner, offset);
        if (exact is not { } first
            || FieldRef(first, owner) is not { } member)
            return null;

        var fieldType = FieldType(first, owner);
        return ResolveExactFieldAddress(new FieldExpr(instance, member, fieldType), fieldType, offset - first.Offset, expectedType, depth + 1);
    }

    private ResolvedField? UniqueFieldCoveringOffset(List<ResolvedField> fields, TypeSignature owner, long offset)
    {
        ResolvedField? match = null;
        foreach (var field in fields)
        {
            if (field.IsStatic || field.Offset > offset) continue;
            if (field.Offset < offset && offset - field.Offset >= ValueSize(FieldType(field, owner))) continue;
            if (match is not null) return null;
            match = field;
        }
        return match;
    }

    private ResolvedField? FirstSequentialInstanceField(int typeDef)
    {
        var declaration = _md.TypeDefinitions[typeDef];
        if (declaration.GenericContainerIndex < 0 || (declaration.Flags & 0x18) != 0x08) return null;
        for (var index = declaration.FieldStart; index < declaration.FieldStart + declaration.FieldCount; index++)
        {
            var field = _md.Fields[index];
            if (!_reg.TryGetType(field.TypeIndex, out var type)) return null;
            if ((type.Attrs & 0x50) == 0) return new ResolvedField(index, typeDef, 0, field.TypeIndex, false);
        }
        return null;
    }

    /// <summary>The concrete field type reached by a value-type receiver offset, or null.</summary>
    internal TypeSignature? ResolveThisFieldType(Expr receiver)
    {
        if (!TryGetThisOffset(receiver, out var instance, out var offset)
            || instance.Type is not { IsValueType: true } owner)
            return null;
        return ResolveFieldAtOffset(instance, owner, offset, 0)?.Type;
    }

    private static bool TryGetThisOffset(Expr receiver, out ThisStructExpr instance, out long offset)
    {
        switch (receiver)
        {
            case AddressExpr { Target: ThisStructExpr self }:
                instance = self; offset = 0; return true;
            // A bare struct-this receiver already is the address at offset zero.
            case ThisStructExpr self:
                instance = self; offset = 0; return true;
            case BinaryExpr { Op.Code: CilCode.Add, Left: var left, Right: ConstExpr { Value: >= 0 and var displacement } } when
                (left is AddressExpr { Target: ThisStructExpr } || left is ThisStructExpr):
                instance = left is AddressExpr { Target: ThisStructExpr l } ? l : (ThisStructExpr)left;
                offset = displacement; return true;
            case BinaryExpr { Op.Code: CilCode.Add, Left: ConstExpr { Value: >= 0 and var displacement2 }, Right: var right } when
                (right is AddressExpr { Target: ThisStructExpr } || right is ThisStructExpr):
                instance = right is AddressExpr { Target: ThisStructExpr r } ? r : (ThisStructExpr)right;
                offset = displacement2; return true;
            default:
                instance = null!; offset = 0; return false;
        }
    }

    private (FieldExpr Field, TypeSignature Type)? ResolveFieldAtOffset(Expr instance, TypeSignature owner, long offset, int depth)
    {
        if (depth > 8) return null;
        var td = TypeDefOf(owner);
        if (td < 0 || _md.TypeDefinitions[td].IsEnum) return null;
        var (fields, needsNaturalLayout) = DeclaredFields(td);
        if (needsNaturalLayout)
        {
            // An open generic definition reports an unusable offset table (zero for
            // every instance field); sequential layout still puts the first declared
            // instance field at offset zero.
            if (offset != 0) return null;
            var first = fields.FirstOrDefault(f => !f.IsStatic);
            if (first == default || FieldRef(first, owner) is not { } firstMember) return null;
            var firstType = FieldType(first, owner);
            return (new FieldExpr(instance, firstMember, firstType), firstType);
        }
        // Prefer a field that starts exactly at the offset, matching its declared type.
        foreach (var field in fields)
        {
            if (field.IsStatic || field.Offset != offset) continue;
            var fieldType = FieldType(field, owner);
            if (FieldRef(field, owner) is { } member)
                return (new FieldExpr(instance, member, fieldType), fieldType);
        }
        // Otherwise descend into the struct field whose extent contains the offset.
        foreach (var field in fields)
        {
            if (field.IsStatic || field.Offset > offset) continue;
            var fieldType = FieldType(field, owner);
            var subTd = TypeDefOf(fieldType);
            if (subTd < 0 || _md.TypeDefinitions[subTd].IsEnum || !fieldType.IsValueType
                || TypeDefOf(fieldType) == td && offset == field.Offset)
                continue;
            var fieldSize = ValueSize(fieldType);
            var relative = offset - field.Offset;
            if (fieldSize > 0 && relative >= fieldSize) continue;
            if (FieldRef(field, owner) is not { } member) continue;
            var outer = new FieldExpr(instance, member, fieldType);
            if (ResolveFieldAtOffset(outer, fieldType, relative, depth + 1) is { } nested)
                return nested;
        }
        return null;
    }

    /// <summary>Address of an instance field at <c>baseExpr + disp</c> when <paramref name="baseExpr"/> is an object reference.</summary>
    public AddressExpr? ResolveFieldAddress(Expr baseExpr, long disp)
    {
        if (TryRebaseFieldAddress(baseExpr, disp, out var rb, out var rd))
        {
            baseExpr = rb;
            disp = rd;
        }
        if (baseExpr is MarkerExpr { Marker: MarkerKind.StaticFields } sm)
        {
            var ownerSig = StaticOwnerSignature(sm);
            if (FindStaticField(sm.Index, disp, ownerSig) is { } sf && FieldRef(sf, ownerSig) is { } sfr)
                return new AddressExpr(new StaticFieldExpr(sfr, FieldType(sf, ownerSig)));
            return null;
        }
        if (baseExpr.Kind != ValueKind.Ref || baseExpr.Type is null) return null;
        var td = TypeDefOf(baseExpr.Type);
        if (td < 0) return null;
        if (FindInstanceField(td, disp, baseExpr.Type) is { } f && FieldRefForLoadedBase(f, baseExpr.Type) is { } fr)
            return new AddressExpr(new FieldExpr(baseExpr, fr, FieldType(f, baseExpr.Type)));
        if (FindContainingInstance(td, disp, baseExpr.Type) is { } of && FieldRefForLoadedBase(of, baseExpr.Type) is { } ofr)
        {
            var oft = FieldType(of, baseExpr.Type);
            var outer = new FieldExpr(baseExpr, ofr, oft);
            var otd = TypeDefOf(oft);
            if (otd >= 0 && StructField(outer, otd, disp - of.Offset, stopAtExactField: true) is { } inner) return new AddressExpr(inner);
        }
        return null;
    }

    private bool TryRebaseFieldAddress(Expr baseExpr, long disp, out Expr rebasedBase, out long rebasedDisp)
    {
        if (disp != 0 && baseExpr is AddressExpr { Target: FieldExpr fe } && fe.Instance.Type is not null)
        {
            var td = TypeDefOf(fe.Instance.Type);
            if (td >= 0)
            {
                foreach (var f in InstanceFields(td, fe.Instance.Type))
                {
                    if (!f.IsStatic && FieldRef(f) is { } fr && string.Equals(fr.Name, fe.Field.Name, StringComparison.Ordinal)
                        && (SignatureComparer.Default.Equals(fr.DeclaringType, fe.Field.DeclaringType)
                            || fe.Instance.Type is GenericInstanceTypeSignature generic && HasConcreteFieldLayout(generic)
                            && SignatureComparer.Default.Equals(FieldRef(f, generic)?.DeclaringType, fe.Field.DeclaringType)))
                    {
                        var feSize = fe.Type is not null ? ValueSize(fe.Type) : ValueSize(FieldType(f, fe.Instance.Type));
                        if (disp > 0 && (feSize <= 0 || disp < feSize))
                        {
                            rebasedBase = baseExpr;
                            rebasedDisp = disp;
                            return false;
                        }
                        rebasedBase = Expr.KindOf(fe.Instance.Type) == ValueKind.Ref ? fe.Instance : new AddressExpr(fe.Instance);
                        rebasedDisp = f.Offset + disp;
                        return true;
                    }
                }
            }
        }
        if (baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: var inner, Right: ConstExpr c } && inner.Kind == ValueKind.Ref)
        {
            rebasedBase = inner;
            rebasedDisp = disp + c.Value;
            return true;
        }
        rebasedBase = baseExpr;
        rebasedDisp = disp;
        return false;
    }

    // ------------------------------------------------------------------ loads

    internal bool RecoverStructMemory { get; init; }

    /// <summary>A pointer-sized struct with one reference at offset zero carries that reference in a register.</summary>
    internal FieldExpr? SingleReferenceField(Expr value)
    {
        if (!RecoverStructMemory || value is not (LocalExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr)
            || value is not { Kind: ValueKind.Struct, Type: TypeDefOrRefSignature { IsValueType: true } type }
            || TypeDefOf(type) is not (>= 0 and var typeDef)
            || _md.TypeDefinitions[typeDef] is not { IsValueType: true, IsEnum: false, GenericContainerIndex: < 0 }
            || _reg.GetValueTypeSize(typeDef) != _ptr)
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        if (needsNaturalLayout || fields.Where(f => !f.IsStatic).ToArray() is not [{ Offset: 0 } field]
            || FieldRef(field, type) is not { } fieldRef)
            return null;

        var fieldType = FieldType(field, type);
        return Expr.KindOf(fieldType) == ValueKind.Ref ? new FieldExpr(value, fieldRef, fieldType) : null;
    }

    /// <summary>
    /// Unboxes an object-typed reference at <see cref="ObjectHeaderSize"/> when a preceding
    /// class-equality trap check proved it holds a boxed instance of <paramref name="typeDefIndex"/>.
    /// </summary>
    internal Expr? TryUnboxLoad(Expr baseExpr, int typeDefIndex, long disp, int size)
    {
        if (disp != ObjectHeaderSize || baseExpr.Kind != ValueKind.Ref
            || baseExpr.Type?.ElementType != ElementType.Object
            || typeDefIndex < 0
            || _stubs.GetTypeDef(typeDefIndex) is not { IsValueType: true } td
            || _stubs.TypeRefFor(_module, typeDefIndex) is not { } typeRef)
            return null;
        if (ValueSize(td.ToTypeSignature(true)) != size) return null;
        return new UnboxExpr(baseExpr, typeRef.ToTypeSignature(isValueType: true));
    }

    /// <summary>
    /// Value loaded from [base + index*scale + disp] with the given access size, or null when unrecognized.
    /// </summary>
    public Expr? Load(Expr baseExpr, Expr? index, int scale, long disp, int size, ValueKind? desiredKind = null)
    {
        if (index is null && disp != 0 && TryRebaseFieldAddress(baseExpr, disp, out var rb, out var rd)
            && (!ReferenceEquals(rb, baseExpr) || rd != disp))
            return Load(rb, null, scale, rd, size, desiredKind);
        // Address of a struct lvalue → its field (or a chunk for wide copies).
        if (baseExpr is AddressExpr addr && index is null && disp == 0 && addr.Target.Type is { } att)
        {
            var elem = att is ByReferenceTypeSignature br ? br.BaseType : att;
            var elemTd = TypeDefOf(elem);
            if (size <= Math.Max(4, ValueSize(elem)) && (Expr.KindOf(elem) != ValueKind.Struct || (elemTd >= 0 && _md.TypeDefinitions[elemTd].IsEnum)))
                return att is ByReferenceTypeSignature ? new IndirectExpr(addr, elem) : addr.Target;
        }
        if (baseExpr is AddressExpr { Target: var addrTarget } && TypeDefOf(addrTarget.Type) is var std and >= 0)
        {
            if (index is not null) return null;
            if (TryLoadPackedWordPair(addrTarget, std, disp, size, desiredKind) is { } wordPair) return wordPair;
            var field = StructField(addrTarget, std, disp, desiredSize: size, desiredKind: desiredKind);
            if (field is not null && FitsSingleField(std, disp, size, field))
            {
                if (field.Type is not null && ValueSize(field.Type) > size && Expr.KindOf(field.Type) is ValueKind.I4 or ValueKind.I8)
                {
                    var mask = size == 1 ? 0xFFL : size == 2 ? 0xFFFFL : 0xFFFFFFFFL;
                    return new BinaryExpr(CilOpCodes.And, field, new ConstExpr(mask, ValueKind.I4), ValueKind.I4);
                }
                return field;
            }
            return MakeChunk(addrTarget, addrTarget.Type, (int)disp, size);
        }
        if (baseExpr.Type is ByReferenceTypeSignature brDirect && index is null)
        {
            var elem = brDirect.BaseType;
            if (disp == 0 && (Expr.KindOf(elem) != ValueKind.Struct || IsEnumType(elem)))
            {
                if (size <= Math.Max(4, ValueSize(elem)))
                    return new IndirectExpr(baseExpr, elem);
            }
            if (TypeDefOf(elem) is var btd and >= 0 && Expr.KindOf(elem) == ValueKind.Struct && !IsEnumType(elem))
            {
                var indStruct = new IndirectStructExpr(elem, baseExpr);
                if (TryLoadPackedWordPair(indStruct, btd, disp, size, desiredKind) is { } wordPair) return wordPair;
                var field = StructField(indStruct, btd, disp, desiredSize: size, desiredKind: desiredKind);
                if (field is not null && FitsSingleField(btd, disp, size, field)) return field;
                return MakeChunk(indStruct, indStruct.Type, (int)disp, size);
            }
        }
        if (baseExpr is IndirectStructExpr indirect && index is null && TypeDefOf(indirect.Type) is var itd and >= 0)
        {
            if (TryLoadPackedWordPair(indirect, itd, disp, size, desiredKind) is { } wordPair) return wordPair;
            var field = StructField(indirect, itd, disp, desiredSize: size, desiredKind: desiredKind);
            if (field is not null && FitsSingleField(itd, disp, size, field)) return field;
            return MakeChunk(indirect, indirect.Type, (int)disp, size);
        }

        if (baseExpr is MarkerExpr m)
        {
            switch (m.Marker)
            {
                case MarkerKind.MethodInfo when disp == 0 && index is null && size == _ptr
                    && m.Base is MarkerExpr { Marker: MarkerKind.RgctxData }:
                    return new MarkerExpr(MarkerKind.MethodPointer, m.Index, $"*({m.Describe()})", m, m.Usage);
                case MarkerKind.MethodInfo when index is null && size == _ptr && (disp == MethodInfoKlassOffset || (_ptr == 8 && disp is 0x18 or 0x20)):
                {
                    var declTd = m.Usage is { Kind: MetadataUsageKind.MethodRef } mu && (uint)mu.Index < (uint)_reg.MethodSpecs.Count
                        ? _md.Methods[_reg.MethodSpecs[mu.Index].MethodDefinitionIndex].DeclaringType
                        : (uint)m.Index < (uint)_md.Methods.Length ? _md.Methods[m.Index].DeclaringType : -1;
                    return (uint)declTd < (uint)_md.TypeDefinitions.Length
                        ? new MarkerExpr(MarkerKind.TypeInfo, declTd, $"{_names.TypeDefName(declTd, true)}_Class") { Origin = m }
                        : null;
                }
                case MarkerKind.MethodInfo when index is null && size == _ptr && disp == MethodInfoRgctxOffset:
                {
                    // For a MethodRef marker the index addresses the method-spec
                    // table. RGCTX entries are keyed by the definition's token.
                    var methodIndex = m.Usage is { Kind: MetadataUsageKind.MethodRef } spec
                        ? (uint)spec.Index < (uint)_reg.MethodSpecs.Count
                            ? _reg.MethodSpecs[spec.Index].MethodDefinitionIndex : -1
                        : m.Index;
                    return (uint)methodIndex < (uint)_md.Methods.Length
                        ? new MarkerExpr(MarkerKind.RgctxData, methodIndex, $"{m.Describe()}.rgctx_data",
                            baseExpr: m, usage: new MetadataUsage(0, MetadataUsageKind.MethodDef, methodIndex))
                        : null;
                }
                case MarkerKind.TypeInfo when disp == 0 && index is null && size == _ptr:
                    // The TypeInfo runtime-metadata global holds Il2CppClass* itself; [TypeInfo] is the klass pointer.
                    return new MarkerExpr(MarkerKind.Klass, m.Index, $"{_names.TypeDefName(m.Index, true)}->klass", m, m.Usage);
                case MarkerKind.TypeInfo when disp == StaticFieldsOffset && index is null:
                    return new MarkerExpr(MarkerKind.StaticFields, m.Index, $"{_names.TypeDefName(m.Index, true)}.static_fields", usage: m.Usage)
                        { ResolvedType = m.ResolvedType, Origin = m.Origin };
                case MarkerKind.TypeInfo when index is null && disp == ElementClassOffset && size == _ptr:
                    return new MarkerExpr(MarkerKind.ElementClass, m.Index, $"{_names.TypeDefName(m.Index, true)}.element_class", m, m.Usage);
                case MarkerKind.TypeInfo when disp == RgctxDataOffset && index is null && size == _ptr:
                    return new MarkerExpr(MarkerKind.RgctxData, m.Index, $"{_names.TypeDefName(m.Index, true)}.rgctx_data", usage: m.Usage)
                        { Origin = m.Origin ?? (m.Marker == MarkerKind.MethodInfo ? m : null) };
                case MarkerKind.TypeInfo when index is null && ((size == 1 && disp >= 0x70 && disp <= 0x180) || (size == 4 && disp is 0x70 or 0x74 or 0xE4 or 0xE8 or 0xEC)):
                    return new MarkerExpr(MarkerKind.InitFlag, m.Index, $"{_names.TypeDefName(m.Index, true)}.initialized", m, m.Usage);
                case MarkerKind.RgctxData when index is null && disp >= 0 && disp % _ptr == 0:
                    return size == _ptr ? ResolveRgctxLoad(m, (int)(disp / _ptr)) : null;
                case MarkerKind.StaticFields when index is null:
                {
                    if (m.Index < 0 && disp == 0 && size == _ptr
                        && _typeDefByName.TryGetValue("System.String", out var strTd)
                        && FindStaticField(strTd, 0) is { } emptyField && FieldRef(emptyField) is { } emptyRef)
                        return new StaticFieldExpr(emptyRef, _module.CorLibTypeFactory.String);
                    var ownerSig = StaticOwnerSignature(m);
                    if (FindStaticField(m.Index, disp, ownerSig) is { } sf && FieldRef(sf, ownerSig) is { } sfr)
                    {
                        var ft = FieldType(sf, ownerSig);
                        var se = new StaticFieldExpr(sfr, ft);
                        return size < ValueSize(ft) && Expr.KindOf(ft) == ValueKind.Struct ? StructFieldOrChunk(se, ft, 0, size) : se;
                    }
                    if (FindContainingStatic(m.Index, disp, ownerSig) is { } outer && FieldRef(outer, ownerSig) is { } ofr)
                    {
                        var oft = FieldType(outer, ownerSig);
                        return StructFieldOrChunk(new StaticFieldExpr(ofr, oft), oft, (int)(disp - outer.Offset), size);
                    }
                    return null;
                }
                case MarkerKind.Klass when _md.Version.Major < 21 && disp == StaticFieldsOffset && index is null:
                    return new MarkerExpr(MarkerKind.StaticFields, m.Index, $"{_names.TypeDefName(m.Index, true)}.static_fields", usage: m.Usage);
                case MarkerKind.Klass when _md.Version.Major < 21 && disp == RgctxDataOffset && index is null && size == _ptr:
                    return new MarkerExpr(MarkerKind.RgctxData, m.Index, $"{_names.TypeDefName(m.Index, true)}.rgctx_data", usage: m.Usage)
                        { Origin = m.Origin ?? (m.Marker == MarkerKind.MethodInfo ? m : null) };
                case MarkerKind.Klass when index is null && disp == ElementClassOffset && size == _ptr:
                    // Il2CppClass::element_class - read by the array-store covariance check before stelem.ref.
                    return new MarkerExpr(MarkerKind.ElementClass, m.Index, $"{m.Describe()}.element_class", m.Base);
                case MarkerKind.Klass when index is null && size == _ptr && disp >= VTableOffset && (disp - VTableOffset) % VTableEntrySize == 0:
                    return new MarkerExpr(MarkerKind.VTableEntry, (int)((disp - VTableOffset) / VTableEntrySize), $"vtable[{(disp - VTableOffset) / VTableEntrySize}]", m.Base, new(0, MetadataUsageKind.TypeInfo, m.Index));
                case MarkerKind.Klass when index is null && size == _ptr && disp >= VTableOffset && (disp - VTableOffset) % VTableEntrySize == _ptr:
                    return new MarkerExpr(MarkerKind.MethodInfo, (int)((disp - VTableOffset) / VTableEntrySize), $"vtable[{(disp - VTableOffset) / VTableEntrySize}].method", m.Base);
                case MarkerKind.VTableEntry when index is null && disp == 0 && size == _ptr:
                    return m;
                case MarkerKind.VTableEntry when index is null && disp == _ptr && size == _ptr:
                    return new MarkerExpr(MarkerKind.MethodInfo, m.Index, $"{m.Describe()}.method", m.Base, m.Usage);
            }
            Diagnostics.ShapeCounters.Hit(
                $"marker-load-decline:{m.Marker}:disp{(disp is >= 0 and <= 0x400 ? disp.ToString("X") : "other")}:idx{(index is null ? "no" : index.GetType().Name)}:size{size}");
            return null;
        }
        if (baseExpr is NativeExpr ne && ne.Describe().StartsWith("global_", StringComparison.Ordinal)
            && index is null && disp == StaticFieldsOffset && size == _ptr)
        {
            return new MarkerExpr(MarkerKind.StaticFields, -1, $"{ne.Describe()}.static_fields");
        }

        NormalizeArrayPointerExpr(ref baseExpr, ref index, ref scale, ref disp);
        var kind = baseExpr.Kind;
        var type = baseExpr.Type;
        if (kind != ValueKind.Ref || type is null) return null;

        if (disp == 0 && index is null && size == _ptr)
            return new MarkerExpr(MarkerKind.Klass, TypeDefOf(type), $"{baseExpr.Describe()}->klass", baseExpr);

        if (type is SzArrayTypeSignature arr)
        {
            PeelScale(ref index, ref scale);
            if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var innerIdx, Right: ConstExpr { Value: var c } })
            {
                index = innerIdx;
                disp += c * scale;
            }
            if (index is null && disp == ArrayLengthOffset) return new ArrayLengthExpr(baseExpr);
            if (ByteOffsetIndex(arr, index, scale, disp) is { } byteIdx) return new ArrayElementExpr(baseExpr, byteIdx, arr.BaseType);
            int elemSize = ValueSize(arr.BaseType);
            if (index is not null && scale == elemSize && disp >= 0 && (disp - ArrayDataOffset) % elemSize == 0)
                return new ArrayElementExpr(baseExpr, OffsetIndex(index, (disp - ArrayDataOffset) / elemSize), arr.BaseType);
            if (size == 1 && arr.BaseType.ElementType is ElementType.U1 or ElementType.I1
                && index is { Kind: ValueKind.I4 or ValueKind.I8 } && scale > 1 && disp >= ArrayDataOffset)
            {
                var scaledIndex = new BinaryExpr(CilOpCodes.Mul, index, new ConstExpr(scale, index.Kind), index.Kind);
                return new ArrayElementExpr(baseExpr, OffsetIndex(scaledIndex, disp - ArrayDataOffset), arr.BaseType);
            }
            if (index is null && disp >= ArrayDataOffset && (disp - ArrayDataOffset) % elemSize == 0)
                return new ArrayElementExpr(baseExpr, new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4), arr.BaseType);
            if (index is null && disp >= ArrayDataOffset && Expr.KindOf(arr.BaseType) == ValueKind.Struct && TypeDefOf(arr.BaseType) is >= 0)
            {
                var elem = new ArrayElementExpr(baseExpr, new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4), arr.BaseType);
                var fieldOff = (disp - ArrayDataOffset) % elemSize;
                return fieldOff == 0 && size >= elemSize ? elem : StructFieldOrChunk(elem, arr.BaseType, (int)fieldOff, size);
            }
            if (index is not null && scale > 0 && elemSize % scale == 0 && disp >= ArrayDataOffset && Expr.KindOf(arr.BaseType) == ValueKind.Struct && TypeDefOf(arr.BaseType) is var etd and >= 0)
            {
                var elemIdx = OffsetIndex(UnscaleIndex(index, elemSize / scale), (disp - ArrayDataOffset) / elemSize);
                var elem = new ArrayElementExpr(baseExpr, elemIdx, arr.BaseType);
                var fieldOff = (disp - ArrayDataOffset) % elemSize;
                return fieldOff == 0 && size >= elemSize ? elem : StructFieldOrChunk(elem, arr.BaseType, (int)fieldOff, size);
            }
            if (Expr.KindOf(arr.BaseType) == ValueKind.Struct && TypeDefOf(arr.BaseType) >= 0
                && TryAffineElement(index, scale, disp, elemSize, size, out var affineIdx, out var affineOff)
                && affineIdx is not null)
            {
                var elem = new ArrayElementExpr(baseExpr, affineIdx, arr.BaseType);
                return affineOff == 0 && size >= elemSize
                    ? elem
                    : StructFieldOrChunk(elem, arr.BaseType, affineOff, size);
            }
            // Array-element decline ceiling: which side of the element proof
            // failed (element size vs scale, displacement vs data offset,
            // element typedef resolution), by generic shape only.
            Diagnostics.ShapeCounters.Hit(
                $"array-load-decline:elem={SpecialTypeCategory(arr.BaseType)}:elemsize{elemSize}"
                + $":scale{scale}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}"
                + $":idx{(index is null ? "none" : index.GetType().Name + "/" + index.Kind)}"
                + $":etd{(TypeDefOf(arr.BaseType) >= 0 ? "yes" : "no")}");
            if (index is not null)
                Diagnostics.ShapeCounters.Hit(
                    $"array-index-shape:elemsize{elemSize}:scale{scale}"
                    + $":disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}"
                    + $":{IndexShape(index, 0)}");
            if (Diagnostics.ShapeCounters.Enabled
                && Expr.KindOf(arr.BaseType) == ValueKind.Struct
                && TypeDefOf(arr.BaseType) is var elemTd && elemTd >= 0)
            {
                var layout = string.Join(",", FieldsOf(elemTd, arr.BaseType)
                    .Where(f => !f.IsStatic)
                    .Select(f => $"{f.Offset}:{ValueSize(FieldType(f, arr.BaseType))}"
                        + $":{SpecialTypeCategory(FieldType(f, arr.BaseType))}"));
                Diagnostics.ShapeCounters.Hit(
                    $"array-elem-layout:elemsize{elemSize}:scale{scale}:{layout}");
            }
            return null;
        }

        if (type.FullName == "System.Array" && index is null && disp == ArrayLengthOffset && size == 4)
            return new SystemArrayLengthExpr(baseExpr, type);

        if (type.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.String)
        {
            if (index is null && disp == StringLengthOffset)
                return new StringLengthExpr(baseExpr);
            // String indexer: 16-bit char load at chars + index*2. The CIL indexer
            // (get_Chars) carries the same null/bounds semantics as the native load
            // sequence's explicit checks, which the branch lifter already recovered.
            if (size == 2 && index is not null && scale == 2 && disp == StringCharsOffset
                && index.Kind is ValueKind.I4 or ValueKind.I8)
                return new StringCharExpr(baseExpr, index);
            if (size == 2 && index is null && disp >= StringCharsOffset && (disp - StringCharsOffset) % 2 == 0)
                return new StringCharExpr(baseExpr, new ConstExpr((disp - StringCharsOffset) / 2, ValueKind.I4));
            if (size == 2 && index is BinaryExpr { Op.Code: CilCode.Add, Left: var charIdx, Right: ConstExpr { Value: var charOff } }
                && scale == 2 && disp == StringCharsOffset && charIdx.Kind is ValueKind.I4 or ValueKind.I8)
                return new StringCharExpr(baseExpr, OffsetIndex(charIdx, charOff));
        }

        var td = TypeDefOf(type);
        if (td >= 0 && index is not null && scale > 0 && IsBoolSelectIndex(index))
        {
            if (FindInstanceField(td, disp, type) is { } f0 && FieldRef(f0, type) is { } fr0
                && FindInstanceField(td, disp + scale, type) is { } f1 && FieldRef(f1, type) is { } fr1)
            {
                var ft0 = FieldType(f0, type);
                var ft1 = FieldType(f1, type);
                if (SignatureComparer.Default.Equals(ft0, ft1) && ValueSize(ft0) == size)
                    return new CondSelectExpr(index, new FieldExpr(baseExpr, fr1, ft1), new FieldExpr(baseExpr, fr0, ft0), ft0);
            }
        }
        if (td < 0 || index is not null) return null;
        if (desiredKind is { } wanted
            && StructField(baseExpr, td, disp, desiredSize: size, desiredKind: wanted) is { } unionField)
            return unionField;
        if (FindInstanceField(td, disp, type) is { } f && FieldRefForLoadedBase(f, baseExpr.Type) is { } fr)
        {
            var ft = FieldType(f, type);
            var fe = new FieldExpr(baseExpr, fr, ft);
            return size < ValueSize(ft) && Expr.KindOf(ft) == ValueKind.Struct ? StructFieldOrChunk(fe, ft, 0, size) : fe;
        }
        if (FindContainingInstance(td, disp, type) is { } of && FieldRefForLoadedBase(of, type) is { } ofr2)
        {
            var oft = FieldType(of, type);
            return StructFieldOrChunk(new FieldExpr(baseExpr, ofr2, oft), oft, (int)(disp - of.Offset), size);
        }
        return null;
    }

    private Expr StructFieldOrChunk(Expr structValue, TypeSignature structType, int offset, int size)
    {
        var td = TypeDefOf(structType);
        if (TryLoadPackedWordPair(structValue, td, offset, size, null) is { } wordPair) return wordPair;
        if (td >= 0 && StructField(structValue, td, offset, desiredSize: size) is { } f && FitsSingleField(td, offset, size, f)) return f;
        return MakeChunk(structValue, structType, offset, size);
    }

    /// <summary>
    /// Creates a struct chunk with its full-coverage proof attached when one exists:
    /// offset 0 covering at least the whole struct value, or exactly one field (possibly
    /// nested) of the chunk's size. Multi-field exact tiling is classified for the
    /// copy path but carries no single proven value. Anything else is partial/unknown
    /// and must stay residue at typed consumers.
    /// </summary>
    internal StructChunkExpr MakeChunk(Expr source, TypeSignature? structType, int offset, int size)
    {
        var coverage = "unknown";
        Expr? proven = null;
        if (structType is { IsValueType: true } && offset >= 0 && size > 0)
        {
            var td = TypeDefOf(structType);
            if (offset == 0 && size >= ValueSize(structType)
                && source.Type is { } sourceType && SignatureComparer.Default.Equals(sourceType, structType))
            {
                coverage = "whole";
                proven = source;
            }
            else if (td >= 0 && StructField(source, td, offset, desiredSize: size, stopAtExactField: true)
                     is { Type: { } fieldType } field && ValueSize(fieldType) == size)
            {
                coverage = "field";
                proven = field;
            }
            else if (td >= 0)
                coverage = FieldsTileExactly(td, structType, offset, size) ? "fields" : "partial";
        }
        ShapeCounters.Hit($"struct-chunk-create:source={source.GetType().Name}:offset{(offset == 0 ? "0" : "other")}:size{size}:coverage={coverage}");
        var packed = TryBuildPackedChunk(source, structType, offset, size);
        return new StructChunkExpr(source, offset, size)
        {
            ProvenValue = proven,
            PackedValue = packed,
            Coverage = coverage,
        };
    }

    /// <summary>
    /// Field-wise packed-bits proof for a chunk of at most eight bytes: every
    /// byte in [offset, offset+size) must be covered exactly once by a scalar
    /// field (integral/enum/bool/char/float, nested structs recursed), with no
    /// padding gap, overlap, edge straddle of a scalar field, reference or
    /// pointer lane, or byte beyond the struct's native size. Anything else
    /// declines with a counted reason and the chunk stays native residue.
    /// </summary>
    internal Expr? TryBuildPackedChunk(Expr source, TypeSignature? structType, int offset, int size)
    {
        string? decline = null;
        Expr? result = null;
        if (size is < 1 or > 8 || offset < 0)
            decline = "size";
        else if (structType is not { IsValueType: true } || source.Type is not { } sourceType
                 || !SignatureComparer.Default.Equals(sourceType, structType))
            decline = "source-type";
        else if (offset + size > ValueSize(structType))
            decline = "beyond-size";
        else if (TypeDefOf(structType) is not (var td and >= 0))
            decline = "unknown-type";
        else
        {
            var lanes = new List<PackedLane>();
            var cursor = offset;
            decline = CollectPackedLanes(source, td, structType, 0, offset, offset + size, offset, lanes, ref cursor, 0);
            if (decline is null && cursor != offset + size) decline = "gap";
            if (decline is null) result = new PackedChunkExpr(lanes, size);
        }
        ShapeCounters.Hit(result is not null
            ? $"struct-chunk-packed:size{size}"
            : $"struct-chunk-packed-decline:{decline}:size{size}");
        return result;
    }

    private string? CollectPackedLanes(
        Expr source, int typeDef, TypeSignature owner, int absoluteBase,
        int rangeStart, int rangeEnd, int chunkStart, List<PackedLane> lanes, ref int cursor, int depth)
    {
        if (depth > 6) return "depth";
        foreach (var f in FieldsOf(typeDef, owner).Where(f => !f.IsStatic).OrderBy(f => f.Offset))
        {
            var fieldType = FieldType(f, owner);
            var fieldSize = Math.Max(1, ValueSize(fieldType));
            var fieldStart = absoluteBase + f.Offset;
            var fieldEnd = fieldStart + fieldSize;
            if (fieldEnd <= rangeStart || fieldStart >= rangeEnd) continue;
            var innerDef = TypeDefOf(fieldType);
            var isNestedStruct = Expr.KindOf(fieldType) == ValueKind.Struct && innerDef >= 0
                && !_md.TypeDefinitions[innerDef].IsEnum;
            if (!isNestedStruct && (fieldStart < rangeStart || fieldEnd > rangeEnd))
                return "straddle";
            if (Math.Max(fieldStart, rangeStart) != cursor)
                return Math.Max(fieldStart, rangeStart) < cursor ? "overlap" : "gap";
            if (StructField(source, typeDef, f.Offset, stopAtExactField: true) is not FieldExpr field
                || field.Type is null || !SignatureComparer.Default.Equals(field.Type, fieldType))
                return "unresolved-field";
            if (isNestedStruct)
            {
                var subStart = Math.Max(fieldStart, rangeStart);
                var subEnd = Math.Min(fieldEnd, rangeEnd);
                var decline = CollectPackedLanes(field, innerDef, fieldType, fieldStart,
                    subStart, subEnd, chunkStart, lanes, ref cursor, depth + 1);
                if (decline is not null) return decline;
                continue;
            }
            if (Expr.KindOf(fieldType) is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8))
                return Expr.KindOf(fieldType) == ValueKind.Ref ? "ref-lane" : "native-lane";
            if (fieldSize > 8) return "lane-size";
            lanes.Add(new PackedLane(fieldStart - chunkStart, fieldSize, field));
            cursor = fieldEnd;
        }
        return null;
    }

    /// <summary>
    /// True when instance fields tile [offset, offset+size) with no field straddling
    /// either edge and no overlap. Padding gaps are allowed (unobservable in managed
    /// form); a straddling field is not, because a field-wise copy would write bytes
    /// outside the native chunk.
    /// </summary>
    internal bool FieldsTileExactly(int typeDef, TypeSignature owner, int offset, int size)
    {
        var end = offset + size;
        var cursor = offset;
        foreach (var f in FieldsOf(typeDef, owner).Where(f => !f.IsStatic).OrderBy(f => f.Offset))
        {
            var fSize = Math.Max(1, ValueSize(FieldType(f, owner)));
            if (f.Offset + fSize <= offset || f.Offset >= end) continue;
            if (f.Offset < offset || f.Offset + fSize > end || f.Offset < cursor) return false;
            cursor = f.Offset + fSize;
        }
        return cursor > offset;
    }

    private BinaryExpr? TryLoadPackedWordPair(Expr instance, int typeDef, long offset, int size, ValueKind? desiredKind)
    {
        if (!RecoverStructMemory || ArgumentLocations.Abi != NativeAbi.Win64 || size != 4
            || desiredKind is not (null or ValueKind.I4) || offset is < 0 or > int.MaxValue - 4
            || instance.Type is not TypeDefOrRefSignature { IsValueType: true } owner
            || (uint)typeDef >= (uint)_md.TypeDefinitions.Length
            || _md.TypeDefinitions[typeDef] is not { IsValueType: true, IsEnum: false, GenericContainerIndex: < 0 })
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        if (needsNaturalLayout
            || UniqueFieldCoveringOffset(fields, owner, offset) is not { } low || low.Offset != offset
            || UniqueFieldCoveringOffset(fields, owner, offset + 2) is not { } high || high.Offset != offset + 2
            || UniqueFieldCoveringOffset(fields, owner, offset + 1) != low
            || UniqueFieldCoveringOffset(fields, owner, offset + 3) != high
            || FieldType(low, owner) is not CorLibTypeSignature { ElementType: ElementType.U2 } lowType
            || FieldType(high, owner) is not CorLibTypeSignature { ElementType: ElementType.U2 } highType
            || FieldRef(low, owner) is not { } lowRef || FieldRef(high, owner) is not { } highRef)
            return null;

        var upperBits = new BinaryExpr(CilOpCodes.Shl, new FieldExpr(instance, highRef, highType), new ConstExpr(16, ValueKind.I4), ValueKind.I4);
        return new BinaryExpr(CilOpCodes.Or, new FieldExpr(instance, lowRef, lowType), upperBits, ValueKind.I4);
    }

    public PackedFloatsExpr? TryLoadFloatPair(Expr baseExpr, long disp)
    {
        if (Load(baseExpr, null, 1, disp, 4) is { Kind: ValueKind.R4 } lo
            && Load(baseExpr, null, 1, disp + 4, 4) is { Kind: ValueKind.R4 } hi)
            return new PackedFloatsExpr(lo, hi, _module.CorLibTypeFactory.Single);
        return null;
    }

    public PackedFloat4Expr? TryLoadFloat4(Expr baseExpr, long disp)
    {
        if (Load(baseExpr, null, 1, disp, 4) is { Kind: ValueKind.R4 } l0
            && Load(baseExpr, null, 1, disp + 4, 4) is { Kind: ValueKind.R4 } l1
            && Load(baseExpr, null, 1, disp + 8, 4) is { Kind: ValueKind.R4 } l2
            && Load(baseExpr, null, 1, disp + 12, 4) is { Kind: ValueKind.R4 } l3)
            return new PackedFloat4Expr(l0, l1, l2, l3, _module.CorLibTypeFactory.Single);
        return null;
    }

    public PackedIntsExpr? TryLoadIntPair(Expr baseExpr, long disp)
    {
        if (Load(baseExpr, null, 1, disp, 4) is { Kind: ValueKind.I4 } lo
            && Load(baseExpr, null, 1, disp + 4, 4) is { Kind: ValueKind.I4 } hi)
            return new PackedIntsExpr(lo, hi);
        return null;
    }

    internal PackedIntsExpr? TryProjectPackedDwordLanes(Expr value)
    {
        var (source, offset) = value switch
        {
            StructChunkExpr { Size: >= 8 } chunk => (chunk.Source, chunk.Offset),
            _ => (value, 0),
        };
        if (!RecoverStructMemory || ArgumentLocations.Abi != NativeAbi.Win64
            || source is not (LocalExpr or ArgExpr)
            || source.Type is not TypeDefOrRefSignature { IsValueType: true } owner
            || TypeDefOf(owner) is not (var typeDef and >= 0)
            || _md.TypeDefinitions[typeDef] is not { IsValueType: true, IsEnum: false, GenericContainerIndex: < 0 }
            || offset < 0 || offset > ValueSize(owner) - 8)
            return null;

        var (fields, needsNaturalLayout) = DeclaredFields(typeDef);
        if (needsNaturalLayout || ExactLane(offset) is not { } low || ExactLane(offset + 4) is not { } high)
            return null;
        return new PackedIntsExpr(low, high);

        FieldExpr? ExactLane(int start)
        {
            if (UniqueFieldCoveringOffset(fields, owner, start) is not { } field || field.Offset != start
                || FieldType(field, owner) is not CorLibTypeSignature { ElementType: ElementType.I4 or ElementType.U4 } fieldType
                || FieldRef(field, owner) is not { } fieldRef)
                return null;
            for (var byteOffset = start + 1; byteOffset < start + 4; byteOffset++)
                if (UniqueFieldCoveringOffset(fields, owner, byteOffset) != field) return null;
            return new FieldExpr(source, fieldRef, fieldType);
        }
    }

    private static void NormalizeArrayPointerExpr(ref Expr baseExpr, ref Expr? index, ref int scale, ref long disp)
    {
        if (baseExpr.Type is not SzArrayTypeSignature && scale == 1 && index is { Type: SzArrayTypeSignature })
            (baseExpr, index) = (index, baseExpr);

        if (baseExpr.Type is not SzArrayTypeSignature && index is null
            && baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: var bLeft, Right: var bRight })
        {
            if (bLeft.Type is SzArrayTypeSignature)
            {
                baseExpr = bLeft;
                if (bRight is ConstExpr rc) disp += rc.Value;
                else { index = bRight; scale = 1; }
            }
            else if (bRight.Type is SzArrayTypeSignature)
            {
                baseExpr = bRight;
                if (bLeft is ConstExpr lc) disp += lc.Value;
                else { index = bLeft; scale = 1; }
            }
            else if (bLeft is BinaryExpr { Op.Code: CilCode.Add, Left: var lArr, Right: ConstExpr lOff } && lArr.Type is SzArrayTypeSignature)
            {
                baseExpr = lArr;
                disp += lOff.Value;
                if (bRight is ConstExpr rOff) disp += rOff.Value;
                else { index = bRight; scale = 1; }
            }
            else if (bRight is BinaryExpr { Op.Code: CilCode.Add, Left: var rArr, Right: ConstExpr rOff } && rArr.Type is SzArrayTypeSignature)
            {
                baseExpr = rArr;
                disp += rOff.Value;
                if (bLeft is ConstExpr lOff2) disp += lOff2.Value;
                else { index = bLeft; scale = 1; }
            }
        }
        else if (index is not null && baseExpr is BinaryExpr { Op.Code: CilCode.Add, Left: var arrL, Right: ConstExpr arrC } && arrL.Type is SzArrayTypeSignature)
        {
            baseExpr = arrL;
            disp += arrC.Value;
        }
    }

    private ResolvedField? FindContainingInstance(int td, long disp, TypeSignature? owner) =>
        InstanceFields(td, owner).Where(f => !f.IsStatic && disp > f.Offset).Select(f => (f, t: FieldType(f,
            owner is GenericInstanceTypeSignature g && HasConcreteFieldLayout(g) ? owner : null)))
            .Where(x => Expr.KindOf(x.t) == ValueKind.Struct && disp < x.f.Offset + ValueSize(x.t)).Select(x => (ResolvedField?)x.f).FirstOrDefault();

    private static bool IsBoolSelectIndex(Expr e) => e switch
    {
        CompareExpr => true,
        FieldExpr { Type.ElementType: AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean } => true,
        ArgExpr { Type.ElementType: AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean } => true,
        LocalExpr { Type.ElementType: AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Boolean } => true,
        ConvExpr ce => IsBoolSelectIndex(ce.Operand),
        BinaryExpr { Op.Code: CilCode.And or CilCode.Or } b =>
            (IsBoolSelectIndex(b.Left) && (IsBoolSelectIndex(b.Right) || b.Right is ConstExpr { Value: 0 or 1 }))
            || (b.Left is ConstExpr { Value: 0 or 1 } && IsBoolSelectIndex(b.Right)),
        _ => false,
    };

    private Expr? ResolveRgctxLoad(MarkerExpr m, int slot)
    {
        IReadOnlyList<Il2CppRgctxEntry> entries = [];
        if (_md.RgctxEntries.Length > 0)
        {
            var (start, count) = m.Usage is { Kind: MetadataUsageKind.MethodDef } mu2 && (uint)mu2.Index < (uint)_md.Methods.Length
                ? (_md.Methods[mu2.Index].RgctxStartIndex, _md.Methods[mu2.Index].RgctxCount)
                : (uint)m.Index < (uint)_md.TypeDefinitions.Length
                    ? (_md.TypeDefinitions[m.Index].RgctxStartIndex, _md.TypeDefinitions[m.Index].RgctxCount)
                    : (-1, 0);
            if (start >= 0 && count > 0 && start + count <= _md.RgctxEntries.Length)
                entries = new ArraySegment<Il2CppRgctxEntry>(_md.RgctxEntries, start, count);
        }
        if (entries.Count == 0)
        {
            int img;
            uint token;
            if (m.Usage is { Kind: MetadataUsageKind.MethodDef } mu)
            {
                if ((uint)mu.Index >= (uint)_md.Methods.Length) return null;
                var decl = _md.Methods[mu.Index].DeclaringType;
                img = _stubs.ImageOfType(decl);
                token = _md.Methods[mu.Index].Token;
            }
            else
            {
                if ((uint)m.Index >= (uint)_md.TypeDefinitions.Length) return null;
                img = _stubs.ImageOfType(m.Index);
                token = _md.TypeDefinitions[m.Index].Token;
            }
            if (img < 0 || token == 0) return null;
            entries = _reg.GetRgctx(_stubs.ImageName(img), token);
        }
        if ((uint)slot >= (uint)entries.Count) return null;
        var e = entries[slot];
        if (e.Index < 0) return null;
        var origin = m.Origin ?? m.Base as MarkerExpr;
        if (e.Kind == Il2CppRgctxDataType.Method)
        {
            // The RGCTX method slot is the instantiation's own MethodInfo: keep it
            // structured so the call emitter can read the exact spec from it.
            if ((uint)e.Index >= (uint)_reg.MethodSpecs.Count) return null;
            var originUsage = FindMethodRefUsage(m);
            if (originUsage is { Kind: MetadataUsageKind.MethodRef } originRef
                && originRef.Index != e.Index && (uint)originRef.Index < (uint)_reg.MethodSpecs.Count
                && CloseRelatedMethodSpec(e.Index, originRef.Index) is var relatedSpec and >= 0)
            {
                return new MarkerExpr(MarkerKind.MethodInfo, relatedSpec,
                    $"rgctx_method[{slot}]", m, new MetadataUsage(0, MetadataUsageKind.MethodRef, relatedSpec))
                    { Origin = origin };
            }
            if (originUsage is { Kind: MetadataUsageKind.MethodRef } originMethodUsage
                && OriginSuppliesMethodInstantiation(e.Index, originMethodUsage.Index))
                return new MarkerExpr(MarkerKind.MethodInfo, originMethodUsage.Index,
                    $"rgctx_method[{slot}]", m, new MetadataUsage(0, MetadataUsageKind.MethodRef, originMethodUsage.Index))
                    { Origin = origin };
            return new MarkerExpr(MarkerKind.MethodInfo, e.Index,
                $"rgctx_method[{slot}]", m, new MetadataUsage(0, MetadataUsageKind.MethodRef, e.Index))
                { Origin = origin };
        }
        if (e.Kind is Il2CppRgctxDataType.Type or Il2CppRgctxDataType.Class or Il2CppRgctxDataType.Array
            && _reg.TryGetType(e.Index, out var slotType))
        {
            var template = _stubs.ToSig(_module, slotType);
            TypeSignature? closed = null;
            if (m is { Usage.Kind: MetadataUsageKind.MethodDef, Base: MarkerExpr { Usage.Kind: MetadataUsageKind.MethodRef } })
            {
                var callerType = (uint)CurrentMethodIndex < (uint)_md.Methods.Length
                    ? _md.Methods[CurrentMethodIndex].DeclaringType
                    : -1;
                // The scope must match the owner method's own generic context exactly: a
                // wrong-but-arity-compatible scope silently substitutes another call's
                // arguments into this slot's template.
                if (ReadRgctxScope(m, callerType, 0) is { } exactScope
                    && m.Usage is { Index: var ownerIndex }
                    && ScopeMatchesOwner(exactScope.Class, exactScope.Method, ownerIndex))
                {
                    // Caller type parameters are legitimate only for the verified entry
                    // method's own RGCTX; a nested origin must close fully.
                    var allowCaller = IsEntryMethodRgctx(m, CurrentMethodIndex)
                        || IsEntryClassRgctx(m, callerType);
                    closed = CallEmitter.HasOpenGenericParam(template)
                        ? CloseRgctxArguments([template], new GenericInstanceMethodSignature(exactScope.Class),
                            new GenericInstanceMethodSignature(exactScope.Method), allowCallerParameters: allowCaller)?[0]
                        : template;
                }
            }
            if (closed is null)
            {
                // Fall back to inflating the slot template with the instantiation recorded
                // anywhere in the origin chain; reject erased or still-open results so a
                // raw template never reaches the allocator.
                if (FindMethodRefUsage(m) is { Kind: MetadataUsageKind.MethodRef, Index: var specIndex }
                    && (uint)specIndex < (uint)_reg.MethodSpecs.Count)
                {
                    var spec = _reg.MethodSpecs[specIndex];
                    var classArgs = ReadInstantiation(spec.ClassInstIndex);
                    var methodArgs = ReadInstantiation(spec.MethodInstIndex);
                    var specDeclMethod = (uint)spec.MethodDefinitionIndex < (uint)_md.Methods.Length
                        ? _md.Methods[spec.MethodDefinitionIndex] : default;
                    var specClassContainer = specDeclMethod.DeclaringType >= 0
                        && (uint)specDeclMethod.DeclaringType < (uint)_md.TypeDefinitions.Length
                        ? _md.TypeDefinitions[specDeclMethod.DeclaringType].GenericContainerIndex : -1;
                    bool BoundErased(GenericInstanceMethodSignature? args, int container) =>
                        args is not null && args.TypeArguments
                            .Select((arg, i) => IsConstraintBoundErasure(arg, container, i)).Any(b => b);
                    if (classArgs?.TypeArguments.Any(IsErasedArgument) != true
                        && methodArgs?.TypeArguments.Any(IsErasedArgument) != true
                        && !BoundErased(classArgs, specClassContainer)
                        && !BoundErased(methodArgs, specDeclMethod.GenericContainerIndex))
                    {
                        var inflated = template.InstantiateGenericTypes(new GenericContext(classArgs, methodArgs));
                        if (!CallEmitter.HasOpenGenericParam(inflated) && !IsErasedArgument(inflated))
                            closed = inflated;
                    }
                }
            }
            if (closed is not null)
            {
                var isType = e.Kind == Il2CppRgctxDataType.Type;
                return new MarkerExpr(isType ? MarkerKind.Il2CppType : MarkerKind.TypeInfo, TypeDefOf(closed),
                    $"rgctx_{(isType ? "type" : "class")}[{slot}]", usage: new MetadataUsage(0,
                        isType ? MetadataUsageKind.Il2CppType : MetadataUsageKind.TypeInfo, e.Index))
                    { ResolvedType = closed, Origin = origin };
            }
        }
        return e.Kind switch
        {
            Il2CppRgctxDataType.Type => new MarkerExpr(MarkerKind.Il2CppType,
                _reg.TryGetType(e.Index, out var rt) ? _names.ResolveTypeDefIndex(rt) : -1,
                $"rgctx_type[{slot}]", usage: new MetadataUsage(0, MetadataUsageKind.Il2CppType, e.Index))
                { Origin = origin },
            Il2CppRgctxDataType.Class or Il2CppRgctxDataType.Array => new MarkerExpr(MarkerKind.TypeInfo,
                _reg.TryGetType(e.Index, out var rc) ? _names.ResolveTypeDefIndex(rc) : -1,
                $"rgctx_class[{slot}]", usage: new MetadataUsage(0, MetadataUsageKind.TypeInfo, e.Index))
                { Origin = origin },
            _ => null,
        };

        bool OriginSuppliesMethodInstantiation(int targetIndex, int originIndex)
        {
            if ((uint)targetIndex >= (uint)_reg.MethodSpecs.Count
                || (uint)originIndex >= (uint)_reg.MethodSpecs.Count) return false;
            var targetSpec = _reg.MethodSpecs[targetIndex];
            var originSpec = _reg.MethodSpecs[originIndex];
            if ((uint)targetSpec.MethodDefinitionIndex >= (uint)_md.Methods.Length) return false;
            var container = _md.Methods[targetSpec.MethodDefinitionIndex].GenericContainerIndex;
            if ((uint)container >= (uint)_md.GenericContainers.Length) return false;
            return CanUseMethodOrigin(targetSpec, originSpec, _md.GenericContainers[container], ReadInstantiation);
        }

        static MetadataUsage? FindMethodRefUsage(MarkerExpr marker)
        {
            for (Expr? cursor = marker; cursor is not null; cursor = cursor switch
            {
                MarkerExpr mm => mm.Origin ?? mm.Base,
                _ => null,
            })
            {
                if (cursor is MarkerExpr { Usage: { Kind: MetadataUsageKind.MethodRef } methodRef })
                    return methodRef;
            }
            return null;
        }

    }

    /// <summary>
    /// True when a field of <paramref name="originTypeDef"/>, after substituting the origin's class
    /// arguments, has the target declaring type instantiated with those same arguments.
    /// </summary>
    private bool DeclaringTypeWrapsInstantiation(int originTypeDef, int targetTypeDef, TypeSignature[] originClassArgs)
    {
        if ((uint)originTypeDef >= (uint)_md.TypeDefinitions.Length) return false;
        var def = _md.TypeDefinitions[originTypeDef];
        var context = new GenericContext(new GenericInstanceMethodSignature(originClassArgs), null);
        for (var i = def.FieldStart; i < def.FieldStart + def.FieldCount; i++)
        {
            var field = _md.Fields[i];
            if (!_reg.TryGetType(field.TypeIndex, out var fieldType)) continue;
            var sig = _stubs.ToSig(_module, fieldType);
            if (sig is not GenericInstanceTypeSignature generic) continue;
            var closed = generic.InstantiateGenericTypes(context);
            if (TypeDefOf(closed) == targetTypeDef && closed is GenericInstanceTypeSignature closedGi
                && closedGi.TypeArguments.Count == originClassArgs.Length
                && closedGi.TypeArguments.Select((a, idx) => SignatureComparer.Default.Equals(a, originClassArgs[idx])).All(x => x))
                return true;
        }
        return false;
    }

    private Dictionary<int, List<int>>? _methodSpecsByDef;

    /// <summary>
    /// A method RGCTX slot may name the open template of a shared generic body while the
    /// runtime MethodInfo being loaded belongs to a related wrapper method whose spec carries
    /// the concrete class arguments (same name, parameter count, namespace and declaring-type
    /// arity). Close the template with those concrete arguments and return the matching
    /// MethodSpec when one exists in the registration table.
    /// </summary>
    private int CloseRelatedMethodSpec(int templateSpecIndex, int originSpecIndex)
    {
        if (_methodSpecsByDef is null)
        {
            var map = new Dictionary<int, List<int>>();
            for (var i = 0; i < _reg.MethodSpecs.Count; i++)
            {
                var d = _reg.MethodSpecs[i].MethodDefinitionIndex;
                if (!map.TryGetValue(d, out var list)) map[d] = list = [];
                list.Add(i);
            }
            _methodSpecsByDef = map;
        }
        return CloseRelatedMethodSpec(_reg.MethodSpecs, _md.Methods, _md.TypeDefinitions, _md.GenericContainers,
            _md.GetString, ReadInstantiation, DeclaringTypeWrapsInstantiation, templateSpecIndex, originSpecIndex,
            def => _methodSpecsByDef.TryGetValue(def, out var list) ? list : null);
    }

    /// <summary>
    /// Pure form of <see cref="CloseRelatedMethodSpec(int, int)"/> over explicit metadata tables and
    /// instantiation/wrapper readers so wrapper, ambiguity, and missing-spec shapes are testable
    /// without a synthetic registration image.
    /// </summary>
    internal static int CloseRelatedMethodSpec(
        IReadOnlyList<Il2CppMethodSpecRecord> methodSpecs,
        IReadOnlyList<Il2CppMethodDefinition> methods,
        IReadOnlyList<Il2CppTypeDefinition> typeDefinitions,
        IReadOnlyList<Il2CppGenericContainer> genericContainers,
        Func<int, string> stringOf,
        Func<int, GenericInstanceMethodSignature?> readInstantiation,
        Func<int, int, TypeSignature[], bool> declaringTypeWraps,
        int templateSpecIndex,
        int originSpecIndex,
        Func<int, IReadOnlyList<int>?>? candidatesForDefinition = null)
    {
        if ((uint)templateSpecIndex >= (uint)methodSpecs.Count
            || (uint)originSpecIndex >= (uint)methodSpecs.Count)
            return -1;
        var template = methodSpecs[templateSpecIndex];
        if (readInstantiation(template.ClassInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) != true
            && readInstantiation(template.MethodInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) != true)
            return -1;
        var origin = methodSpecs[originSpecIndex];
        if ((uint)template.MethodDefinitionIndex >= (uint)methods.Count
            || (uint)origin.MethodDefinitionIndex >= (uint)methods.Count)
            return -1;
        var templateDef = methods[template.MethodDefinitionIndex];
        var originDef = methods[origin.MethodDefinitionIndex];
        if (templateDef.DeclaringType == originDef.DeclaringType
            || (uint)templateDef.DeclaringType >= (uint)typeDefinitions.Count
            || (uint)originDef.DeclaringType >= (uint)typeDefinitions.Count)
            return -1;
        if (stringOf(templateDef.NameIndex) != stringOf(originDef.NameIndex)
            || templateDef.ParameterCount != originDef.ParameterCount
            || Arity(typeDefinitions[templateDef.DeclaringType].GenericContainerIndex)
                != Arity(typeDefinitions[originDef.DeclaringType].GenericContainerIndex))
            return -1;
        var originClass = readInstantiation(origin.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
        var originMethod = readInstantiation(origin.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
        if (originClass.Any(IsErasedArgument) || originMethod.Any(IsErasedArgument)) return -1;
        if (!declaringTypeWraps(originDef.DeclaringType, templateDef.DeclaringType, originClass))
            return -1;
        var templateClass = readInstantiation(template.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
        var templateMethod = readInstantiation(template.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
        if (templateClass.Length != originClass.Length || templateMethod.Length != originMethod.Length) return -1;
        var context = new GenericContext(
            new GenericInstanceMethodSignature(originClass),
            new GenericInstanceMethodSignature(originMethod));
        var closedClass = templateClass.Length == 0 ? [] : templateClass.Select(a => a.InstantiateGenericTypes(context)).ToArray();
        var closedMethod = templateMethod.Length == 0 ? [] : templateMethod.Select(a => a.InstantiateGenericTypes(context)).ToArray();
        if (closedClass.Any(IsErasedArgument) || closedClass.Any(CallEmitter.HasOpenGenericParam)
            || closedMethod.Any(IsErasedArgument) || closedMethod.Any(CallEmitter.HasOpenGenericParam))
            return -1;
        var candidates = candidatesForDefinition?.Invoke(template.MethodDefinitionIndex);
        if (candidates is null)
        {
            var scanned = new List<int>();
            for (var i = 0; i < methodSpecs.Count; i++)
                if (methodSpecs[i].MethodDefinitionIndex == template.MethodDefinitionIndex) scanned.Add(i);
            candidates = scanned;
        }
        var found = -1;
        foreach (var si in candidates)
        {
            var spec = methodSpecs[si];
            var cls = readInstantiation(spec.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
            var mth = readInstantiation(spec.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
            if (cls.Length != closedClass.Length || mth.Length != closedMethod.Length) continue;
            var match = true;
            for (var i = 0; i < cls.Length && match; i++)
                if (!SignatureComparer.Default.Equals(cls[i], closedClass[i])) match = false;
            for (var i = 0; i < mth.Length && match; i++)
                if (!SignatureComparer.Default.Equals(mth[i], closedMethod[i])) match = false;
            if (!match) continue;
            if (found >= 0) return -1; // ambiguous: refuse to guess between matching specs
            found = si;
        }
        return found;

        int Arity(int container) =>
            (uint)container < (uint)genericContainers.Count ? genericContainers[container].TypeArgc : 0;
    }

    private GenericInstanceMethodSignature? ReadInstantiation(int index) =>
        (uint)index < (uint)_reg.GenericInstVas.Count
            ? new GenericInstanceMethodSignature(_reg.ReadGenericInst(_reg.GenericInstVas[index])
                .TypeArgVas.Select(va => _stubs.ToSig(_module, _reg.GetTypeAt(va))))
            : null;

    internal (TypeSignature[] Class, TypeSignature[] Method)? CloseRgctxCall(MarkerExpr? marker, int methodIndex, int callerType)
    {
        if (marker is not { Base: MarkerExpr { Marker: MarkerKind.RgctxData } }
            || ReadRgctxCallArguments(marker, methodIndex, callerType, 0) is not { } result
            || !result.Substituted)
            return null;
        return (result.Class, result.Method);
    }

    private (TypeSignature[] Class, TypeSignature[] Method, bool Substituted)? ReadRgctxCallArguments(
        MarkerExpr marker, int methodIndex, int callerType, int depth)
    {
        if (depth >= 8 || marker is not { Marker: MarkerKind.MethodInfo, Usage: { Kind: MetadataUsageKind.MethodRef, Index: var specIndex } }
            || (uint)specIndex >= (uint)_reg.MethodSpecs.Count || (uint)methodIndex >= (uint)_md.Methods.Length)
            return null;

        var target = _reg.MethodSpecs[specIndex];
        if (target.MethodDefinitionIndex != methodIndex) return null;
        var classTemplate = ReadInstantiation(target.ClassInstIndex)?.TypeArguments.ToArray() ?? [];
        var methodTemplate = ReadInstantiation(target.MethodInstIndex)?.TypeArguments.ToArray() ?? [];
        var declaration = _md.Methods[methodIndex];
        if (classTemplate.Length != Arity(_md.TypeDefinitions[declaration.DeclaringType].GenericContainerIndex)
            || methodTemplate.Length != Arity(declaration.GenericContainerIndex))
            return null;

        TypeSignature[] template = [.. classTemplate, .. methodTemplate];
        if (!template.Any(CallEmitter.HasOpenGenericParam))
        {
            // A no-open-param template whose argument is the declared constraint bound
            // is the canonical shared spec, not a concrete choice: the real argument
            // is carried by the RGCTX scope, so fall through to the closure below
            // instead of returning the bound as if it were the instantiation.
            var classContainer = _md.TypeDefinitions[declaration.DeclaringType].GenericContainerIndex;
            var boundErased = classTemplate.Select((arg, i) => IsConstraintBoundErasure(arg, classContainer, i)).Any(b => b)
                || methodTemplate.Select((arg, i) => IsConstraintBoundErasure(arg, declaration.GenericContainerIndex, i)).Any(b => b);
            if (template.Any(IsErasedArgument) || boundErased)
            {
                // No open param to substitute from the scope either: the scope can
                // only supply the caller's own parameters positionally when the
                // template mentions them. With a bound-only template there is
                // nothing to close, so refuse rather than lock in the bound.
                return null;
            }
            return (classTemplate, methodTemplate, false);
        }

        if (ReadRgctxScope(marker.Base, callerType, depth) is not { } scope) return null;
        var closed = CloseRgctxArguments(template, new GenericInstanceMethodSignature(scope.Class),
            new GenericInstanceMethodSignature(scope.Method), allowCallerParameters: true);
        return closed is null ? null : (closed[..classTemplate.Length], closed[classTemplate.Length..], true);
    }

    internal bool IsOpenMethodSpec(int specIndex)
    {
        var spec = _reg.MethodSpecs[specIndex];
        return ReadInstantiation(spec.ClassInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) == true
            || ReadInstantiation(spec.MethodInstIndex)?.TypeArguments.Any(CallEmitter.HasOpenGenericParam) == true;
    }

    /// <summary>True when a recovered RGCTX scope carries exactly the owner method's class and method arities.</summary>
    internal bool ScopeMatchesOwner(TypeSignature[] scopeClass, TypeSignature[] scopeMethod, int ownerMethod)
    {
        if ((uint)ownerMethod >= (uint)_md.Methods.Length) return false;
        var owner = _md.Methods[ownerMethod];
        if ((uint)owner.DeclaringType >= (uint)_md.TypeDefinitions.Length) return false;
        return ScopeMatchesArities(scopeClass.Length, scopeMethod.Length,
            Arity(_md.TypeDefinitions[owner.DeclaringType].GenericContainerIndex),
            Arity(owner.GenericContainerIndex));
    }

    /// <summary>True when a recovered scope carries exactly the expected class and method arities.</summary>
    internal static bool ScopeMatchesArities(int scopeClass, int scopeMethod, int expectedClass, int expectedMethod) =>
        scopeClass == expectedClass && scopeMethod == expectedMethod;

    private (TypeSignature[] Class, TypeSignature[] Method)? ReadRgctxScope(Expr? context, int callerType, int depth)
    {
        if (context is MarkerExpr { Marker: MarkerKind.RgctxData, Index: var owner,
            Usage: { Kind: MetadataUsageKind.MethodDef, Index: var declaredOwner }, Base: MarkerExpr origin } && owner == declaredOwner)
        {
            if (IsEntryMethodRgctx(context, CurrentMethodIndex) && (uint)owner < (uint)_md.Methods.Length
                && _md.Methods[owner].DeclaringType == callerType)
                return (ClassParameters(), Parameters(_md.Methods[owner].GenericContainerIndex, GenericParameterType.Method));
            if (ReadRgctxCallArguments(origin, owner, callerType, depth + 1) is { } outer)
                return (outer.Class, outer.Method);
        }
        if (IsEntryClassRgctx(context, callerType) && (uint)callerType < (uint)_md.TypeDefinitions.Length)
            return (ClassParameters(), []);
        if (ArgumentLocations.Abi == NativeAbi.Win64
            && ReadRegisteredClassRgctxOrigin(context, _reg.MethodSpecs, _md.Methods) is { } registered
            && (uint)registered.Owner < (uint)_md.TypeDefinitions.Length)
        {
            var containerIndex = _md.TypeDefinitions[registered.Owner].GenericContainerIndex;
            if ((uint)containerIndex < (uint)_md.GenericContainers.Length
                && _md.GenericContainers[containerIndex] is { IsMethod: 0, TypeArgc: > 0 } container
                && container.OwnerIndex == registered.Owner
                && ReadInstantiation(registered.Spec.ClassInstIndex) is { TypeArguments: var arguments }
                && arguments.Count == container.TypeArgc
                && !arguments.Select((argument, index) => IsErasedArgument(argument)
                    || IsConstraintBoundErasure(argument, containerIndex, index)).Any(erased => erased))
                return (arguments.ToArray(), []);
        }
        return null;

        TypeSignature[] ClassParameters() => Parameters(_md.TypeDefinitions[callerType].GenericContainerIndex, GenericParameterType.Type);
        TypeSignature[] Parameters(int container, GenericParameterType kind) => Enumerable.Range(0, Arity(container))
            .Select(index => (TypeSignature)new GenericParameterSignature(kind, index)).ToArray();
    }

    private int Arity(int container) => (uint)container < (uint)_md.GenericContainers.Length ? _md.GenericContainers[container].TypeArgc : 0;

    internal static bool IsEntryMethodRgctx(Expr? context, int callerMethod) => callerMethod >= 0
        && context is MarkerExpr { Marker: MarkerKind.RgctxData, Index: var owner,
            Usage: { Kind: MetadataUsageKind.MethodDef, Index: var usage },
            Base: MarkerExpr { Marker: MarkerKind.MethodInfo, Index: var entry, IsEntryMethodInfo: true, Base: null, Usage: null } }
        && owner == callerMethod && usage == owner && entry == owner;

    internal static bool IsEntryClassRgctx(Expr? context, int callerType) => callerType >= 0
        && context is MarkerExpr { Marker: MarkerKind.RgctxData, Index: var owner, Usage: null, Base: null,
            Origin: { IsEntryMethodInfo: true } }
        && owner == callerType;

    internal static (int Owner, Il2CppMethodSpecRecord Spec)? ReadRegisteredClassRgctxOrigin(Expr? context,
        IReadOnlyList<Il2CppMethodSpecRecord> specs, IReadOnlyList<Il2CppMethodDefinition> methods)
    {
        if (context is not MarkerExpr { Marker: MarkerKind.RgctxData, Index: >= 0 and var owner, Usage: null, Base: null,
            Origin: { Marker: MarkerKind.MethodInfo, Index: var origin, Base: null, Origin: null, IsEntryMethodInfo: false,
                Usage: { Kind: MetadataUsageKind.MethodRef, Va: > 0, Index: var specIndex } } }
            || origin != specIndex || (uint)specIndex >= (uint)specs.Count)
            return null;
        var spec = specs[specIndex];
        return spec.ClassInstIndex >= 0 && (uint)spec.MethodDefinitionIndex < (uint)methods.Count
            && methods[spec.MethodDefinitionIndex].DeclaringType == owner ? (owner, spec) : null;
    }

    internal static TypeSignature[]? CloseRgctxArguments(IReadOnlyList<TypeSignature> template,
        GenericInstanceMethodSignature? classArgs, GenericInstanceMethodSignature? methodArgs, bool allowCallerParameters = false)
    {
        if (!template.Any(CallEmitter.HasOpenGenericParam)) return null;
        if (!Covers(template, GenericParameterType.Type, classArgs?.TypeArguments.Count ?? 0)
            || !Covers(template, GenericParameterType.Method, methodArgs?.TypeArguments.Count ?? 0))
            return null;
        var context = new GenericContext(classArgs, methodArgs);
        var closed = template.Select(arg => arg.InstantiateGenericTypes(context)).ToArray();
        if (closed.Any(arg => ContainsErasedArgument(arg, allowCallerParameters))) return null;
        return closed;

        static bool Covers(IReadOnlyList<TypeSignature> template, GenericParameterType parameterType, int provided)
        {
            var required = 0;
            foreach (var arg in template) Visit(arg);
            return required <= provided;

            void Visit(TypeSignature signature)
            {
                switch (signature)
                {
                    case GenericParameterSignature parameter when parameter.ParameterType == parameterType:
                        required = Math.Max(required, parameter.Index + 1);
                        break;
                    case GenericInstanceTypeSignature generic:
                        foreach (var argument in generic.TypeArguments) Visit(argument);
                        break;
                    case TypeSpecificationSignature specification:
                        Visit(specification.BaseType);
                        break;
                }
            }
        }
    }

    internal static bool CanUseMethodOrigin(Il2CppMethodSpecRecord target, Il2CppMethodSpecRecord origin,
        Il2CppGenericContainer container, Func<int, GenericInstanceMethodSignature?> readInstantiation)
    {
        if (target.MethodDefinitionIndex != origin.MethodDefinitionIndex || target.ClassInstIndex != origin.ClassInstIndex
            || container.IsMethod == 0 || container.OwnerIndex != target.MethodDefinitionIndex || container.TypeArgc <= 0
            || target.MethodInstIndex < 0 || origin.MethodInstIndex < 0
            || readInstantiation(target.MethodInstIndex) is not { } targetArgs
            || readInstantiation(origin.MethodInstIndex) is not { } originArgs
            || targetArgs.TypeArguments.Count != container.TypeArgc || originArgs.TypeArguments.Count != container.TypeArgc
            || originArgs.TypeArguments.Any(IsErasedArgument))
            return false;

        var context = new GenericContext(null, originArgs);
        return targetArgs.TypeArguments.Any(CallEmitter.HasOpenGenericParam)
            && targetArgs.TypeArguments.Select(arg => arg.InstantiateGenericTypes(context))
                .SequenceEqual(originArgs.TypeArguments, SignatureComparer.Default);
    }

    internal static bool IsErasedArgument(TypeSignature type) => ContainsErasedArgument(type, false);

    /// <summary>Erasure with caller type parameters allowed: an open `T` from the caller's own
    /// generic context is a legitimate instantiation argument, not a canonical erasure. Only
    /// `object` (the canonical spec's placeholder) counts.</summary>
    internal static bool IsErasedArgumentAllowCallerParameters(TypeSignature type) => ContainsErasedArgument(type, true);

    /// <summary>True when an instantiation argument is exactly the declared constraint bound of
    /// the generic parameter it fills. The canonical shared-body spec stores that bound in the
    /// slot (e.g. <c>UnityEngine.Object</c> for <c>T where T : UnityEngine.Object</c>, an
    /// interface bound for <c>Value where Value : IBufferMessage</c>), which is not erased by
    /// the object test but is just as placeholder: the real argument differed per call site
    /// and is carried only by the RGCTX closure. Recognizing the bound keeps the placeholder
    /// from locking in as if concrete; the closure then substitutes the caller's own
    /// parameter or the concrete instantiation the call site actually used.</summary>
    internal bool IsConstraintBoundErasure(TypeSignature type, int containerIndex, int parameterIndex)
    {
        if ((uint)containerIndex >= (uint)_md.GenericContainers.Length) return false;
        var container = _md.GenericContainers[containerIndex];
        if (parameterIndex < 0 || parameterIndex >= container.TypeArgc) return false;
        var gpIndex = container.GenericParameterStart + parameterIndex;
        if ((uint)gpIndex >= (uint)_md.GenericParameters.Length) return false;
        var gp = _md.GenericParameters[gpIndex];
        for (var ci = 0; ci < gp.ConstraintsCount; ci++)
        {
            var idx = gp.ConstraintsStart + ci;
            if ((uint)idx >= (uint)_md.GenericParameterConstraints.Length) continue;
            var constraint = _stubs.ToSig(_module, _md.GenericParameterConstraints[idx]);
            if (constraint is null) continue;
            if (SignatureComparer.Default.Equals(type, constraint)) return true;
        }
        return false;
    }

    private static bool ContainsErasedArgument(TypeSignature type, bool allowCallerParameters) => type switch
    {
        GenericParameterSignature => !allowCallerParameters,
        GenericInstanceTypeSignature generic => generic.TypeArguments.Any(arg => ContainsErasedArgument(arg, allowCallerParameters)),
        TypeSpecificationSignature specification => ContainsErasedArgument(specification.BaseType, allowCallerParameters),
        _ => type.ElementType == ElementType.Object || CallEmitter.HasOpenGenericParam(type),
    };

    private TypeSignature? StaticOwnerSignature(MarkerExpr marker) =>
        marker.ResolvedType
        ?? (marker.Usage is { Kind: MetadataUsageKind.TypeInfo } su ? _stubs.ToSig(_module, su.Index) : null);

    private ResolvedField? FindContainingStatic(int td, long disp, TypeSignature? ownerSig = null)
    {
        var list = FieldsOf(td).Where(f => f.IsStatic && f.DeclaringTypeDef == td && disp > f.Offset);
        var match = list.Select(f => (f, t: FieldType(f, ownerSig)))
            .Where(x => Expr.KindOf(x.t) == ValueKind.Struct && disp < x.f.Offset + ValueSize(x.t))
            .Select(x => (ResolvedField?)x.f).FirstOrDefault();
        if (match is not null || ownerSig is not GenericInstanceTypeSignature) return match;
        return ComputedStaticFields(td, ownerSig).Where(f => disp > f.Offset)
            .Select(f => (f, t: FieldType(f, ownerSig)))
            .Where(x => Expr.KindOf(x.t) == ValueKind.Struct && disp < x.f.Offset + ValueSize(x.t))
            .Select(x => (ResolvedField?)x.f).FirstOrDefault();
    }

    /// <summary>
    /// Emits <c>new T { field = value }</c> for a primitive value flowing into
    /// a struct slot, only when T has exactly one instance field at offset 0
    /// covering the whole struct with a primitive type of the value's size.
    /// Every byte of the constructed value is then proven. Anything else
    /// declines without emitting.
    /// </summary>
    internal bool TryEmitSingleFieldStructValue(EmitContext ctx, Expr value, TypeSignature target)
    {
        if (ctx.NewLocal is null || Expr.KindOf(target) != ValueKind.Struct
            || value.Kind is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8)
            || TypeDefOf(target) is not (var td and >= 0))
            return false;
        var size = ValueSize(target);
        var valueSize = value.Kind is ValueKind.I4 or ValueKind.R4 ? 4 : 8;
        if (IsEnumType(target))
        {
            // Primitive bits into an enum slot are the underlying value:
            // emit the conversion to the underlying type and let the
            // consumer store it as the enum (a cast in source form).
            var enumFields = FieldsOf(td, target).Where(x => !x.IsStatic).ToList();
            var underlying = enumFields is [{ Offset: 0 } enumField] ? FieldType(enumField, target) : null;
            if (underlying is null || ValueSize(underlying) != size || size != valueSize)
            {
                Diagnostics.ShapeCounters.Hit(
                    $"enum-value-decline:size{size}:value={value.Kind}:fields{Math.Min(FieldsOf(td, target).Count(x => !x.IsStatic), 8)}");
                return false;
            }
            Diagnostics.ShapeCounters.Hit($"enum-value:size{size}:value={value.Kind}");
            Expr.EmitAs(ctx, value, underlying);
            return true;
        }
        if (size is not (4 or 8) || size != valueSize) return false;
        var temp = ctx.NewLocal(target);
        if (FieldsOf(td, target).Where(x => !x.IsStatic).ToList() is [{ Offset: 0 } onlyField]
            && FieldType(onlyField, target) is var fieldType
            && ValueSize(fieldType) == size
            && Expr.KindOf(fieldType) is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
            && FieldRef(onlyField, target) is { } fieldRef)
        {
            Diagnostics.ShapeCounters.Hit($"single-field-struct-value:size{size}:value={value.Kind}");
            ctx.IL.Add(CilOpCodes.Ldloca, temp);
            ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(target));
            ctx.IL.Add(CilOpCodes.Ldloca, temp);
            Expr.EmitAs(ctx, value, fieldType);
            ctx.IL.Add(CilOpCodes.Stfld, fieldRef);
            ctx.IL.Add(CilOpCodes.Ldloc, temp);
            return true;
        }
        // Multi-field struct whose scalar fields tile every byte exactly:
        // construct it field-wise from the primitive's packed bits. Any
        // padding gap, overlap, reference lane or straddle declines.
        var lanes = new List<PackedLane>();
        var cursor = 0;
        var decline = CollectPackedLanes(new LocalExpr(temp), td, target, 0, 0, size, 0, lanes, ref cursor, 0);
        if (decline is not null || cursor != size || lanes.Count == 0
            || lanes.Any(l => l.Value is not FieldExpr))
            return false;
        Diagnostics.ShapeCounters.Hit(
            $"packed-struct-value:size{size}:lanes{lanes.Count}:value={value.Kind}");
        var bitsType = size == 4 ? _module.CorLibTypeFactory.Int32 : _module.CorLibTypeFactory.Int64;
        var bits = ctx.NewLocal(bitsType);
        Expr.EmitAs(ctx, value, bitsType);
        ctx.IL.Add(CilOpCodes.Stloc, bits);
        ctx.IL.Add(CilOpCodes.Ldloca, temp);
        ctx.IL.Add(CilOpCodes.Initobj, Expr.TypeToken(target));
        foreach (var lane in lanes.OrderBy(l => l.Offset))
        {
            var field = (FieldExpr)lane.Value;
            new AddressExpr(field.Instance).Emit(ctx);
            Expr slice = new LocalExpr(bits);
            if (lane.Offset > 0)
                slice = new BinaryExpr(CilOpCodes.Shr_Un, slice,
                    new ConstExpr(lane.Offset * 8, ValueKind.I4), slice.Kind);
            if (lane.Width < size)
                slice = new BinaryExpr(CilOpCodes.And, slice,
                    new ConstExpr(lane.Width >= 8 ? -1L : (1L << (lane.Width * 8)) - 1, slice.Kind), slice.Kind);
            Expr.EmitAs(ctx, slice, field.Type!);
            ctx.IL.Add(CilOpCodes.Stfld, field.Field);
        }
        ctx.IL.Add(CilOpCodes.Ldloc, temp);
        return true;
    }

    /// <summary>
    /// Emits the sole field of a single-field struct value into a primitive
    /// slot, only when the field at offset 0 covers the whole struct and its
    /// primitive size matches the slot. Declines without emitting otherwise.
    /// </summary>
    internal bool TryEmitStructFieldValue(EmitContext ctx, Expr value, TypeSignature target)
    {
        if (value.Kind != ValueKind.Struct || value.Type is not { } sourceType
            || TypeDefOf(sourceType) is not (var td and >= 0))
            return false;
        var size = ValueSize(sourceType);
        var targetSize = Expr.KindOf(target) switch
        {
            ValueKind.I4 or ValueKind.R4 => 4,
            ValueKind.I8 or ValueKind.R8 or ValueKind.Native => _ptr,
            _ => 0,
        };
        if (size is not (4 or 8) || size != targetSize) return false;
        if (IsEnumType(sourceType))
        {
            Diagnostics.ShapeCounters.Hit($"enum-field-value:size{size}:target={Expr.KindOf(target)}");
            value.Emit(ctx);
            if (Expr.KindOf(target) == ValueKind.I8 && size == 4) ctx.IL.Add(CilOpCodes.Conv_I8);
            else if (Expr.KindOf(target) == ValueKind.I4 && size == 8) ctx.IL.Add(CilOpCodes.Conv_I4);
            return true;
        }
        if (FieldsOf(td, sourceType).Where(x => !x.IsStatic).ToList() is [{ Offset: 0 } onlyField]
            && FieldType(onlyField, sourceType) is var fieldType
            && ValueSize(fieldType) == size
            && Expr.KindOf(fieldType) is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
            && StructField(value, td, 0, desiredSize: size) is { } field)
        {
            Diagnostics.ShapeCounters.Hit($"struct-field-value:size{size}:target={Expr.KindOf(target)}");
            Expr.EmitAs(ctx, field, target);
            return true;
        }
        // Multi-field struct whose scalar fields tile every byte exactly:
        // the primitive slot holds the packed bits, reconstructed field-wise.
        // Any padding gap, overlap, reference lane or straddle declines.
        var lanes = new List<PackedLane>();
        var cursor = 0;
        var decline = CollectPackedLanes(value, td, sourceType, 0, 0, size, 0, lanes, ref cursor, 0);
        if (decline is not null || cursor != size || lanes.Count == 0)
        {
            Diagnostics.ShapeCounters.Hit(
                $"struct-packed-value-decline:{decline ?? "cursor"}:size{size}:fields{Math.Min(FieldsOf(td, sourceType).Count(x => !x.IsStatic), 8)}");
            return false;
        }
        Diagnostics.ShapeCounters.Hit(
            $"struct-packed-value:size{size}:lanes{lanes.Count}:target={Expr.KindOf(target)}");
        Expr.EmitAs(ctx, new PackedChunkExpr(lanes, size), target);
        return true;
    }

    // ------------------------------------------------------------------ stores

    /// <summary>
    /// Emits a store of <paramref name="value"/> to [base + index*scale + disp]. Returns false when the target
    /// cannot be expressed in CIL (the caller then emits a native fallback statement).
    /// </summary>
    public bool Store(EmitContext ctx, Expr baseExpr, Expr? index, int scale, long disp, int size, Expr value)
    {
        if (value is PackedFloatsExpr packed && size == 8)
            return Store(ctx, baseExpr, index, scale, disp, 4, packed.Lane0)
                && Store(ctx, baseExpr, index, scale, disp + 4, 4, packed.Lane1);
        if (value is PackedFloat4Expr pf4 && size == 16)
            return Store(ctx, baseExpr, index, scale, disp, 4, pf4.Lane0)
                && Store(ctx, baseExpr, index, scale, disp + 4, 4, pf4.Lane1)
                && Store(ctx, baseExpr, index, scale, disp + 8, 4, pf4.Lane2)
                && Store(ctx, baseExpr, index, scale, disp + 12, 4, pf4.Lane3);
        if (value is VectorConstExpr vc && size == 16)
        {
            for (var lane = 0; lane < 4; lane++)
                if (!Store(ctx, baseExpr, index, scale, disp + lane * 4, 4, vc.Lane(lane)))
                    return false;
            return true;
        }
        if (index is null && disp != 0 && TryRebaseFieldAddress(baseExpr, disp, out var rb, out var rd)
            && (!ReferenceEquals(rb, baseExpr) || rd != disp))
            return Store(ctx, rb, null, scale, rd, size, value);
        var il = ctx.IL;
        if (RecoverStructMemory && baseExpr is AddressExpr { Target: LocalExpr { Kind: ValueKind.Struct } destination }
            && index is null && disp == 0 && value.Type is { } sourceType
            && SignatureComparer.Default.Equals(sourceType, destination.Type) && size == ValueSize(destination.Type))
        {
            value.Emit(ctx);
            il.Add(CilOpCodes.Stloc, destination.Local);
            return true;
        }
        if (value is StructChunkExpr chunk && baseExpr is AddressExpr dst && TypeDefOf(dst.Target.Type) is var dtd and >= 0)
            return CopyChunk(ctx, chunk, dst.Target, dtd, (int)disp, size);

        if (RecoverStructMemory && index is null && value.Kind == ValueKind.Struct && value.Type is { } storedType
            && size == ValueSize(storedType)
            && (baseExpr is AddressExpr destinationAddress ? destinationAddress.Target : baseExpr as IndirectStructExpr)
                is { Type: { IsValueType: true } owner } structTarget
            && ResolveExactFieldAddress(structTarget, owner, disp, storedType, 0) is { Target: FieldExpr fullField })
        {
            BeforeFieldStored?.Invoke(ctx, value, fullField);
            // `stfld` takes the receiver itself for a reference instance and its address for a value-type instance.
            if (fullField.Instance.Kind == ValueKind.Struct) new AddressExpr(fullField.Instance).Emit(ctx);
            else fullField.Instance.Emit(ctx);
            value.Emit(ctx);
            il.Add(CilOpCodes.Stfld, fullField.Field);
            NotifyStored(value, fullField);
            return true;
        }

        if (baseExpr is AddressExpr scalarAddr && index is null && disp == 0 && scalarAddr.Target.Type is { } satt)
        {
            var elem = satt is ByReferenceTypeSignature sbr ? sbr.BaseType : satt;
            var elemTd = TypeDefOf(elem);
            if (Expr.KindOf(elem) != ValueKind.Struct || (elemTd >= 0 && _md.TypeDefinitions[elemTd].IsEnum))
            {
                if (scalarAddr.Target is FieldExpr or StaticFieldExpr)
                    BeforeFieldStored?.Invoke(ctx, value, scalarAddr.Target);
                if (scalarAddr.Target is LocalExpr le && satt is not ByReferenceTypeSignature)
                {
                    Expr.EmitAs(ctx, value, elem);
                    il.Add(CilOpCodes.Stloc, le.Local);
                    return true;
                }
                scalarAddr.Emit(ctx);
                Expr.EmitAs(ctx, value, elem);
                IndirectExpr.EmitStore(ctx, elem);
                if (scalarAddr.Target is FieldExpr or StaticFieldExpr)
                    NotifyStored(value, scalarAddr.Target);
                return true;
            }
        }
        if (baseExpr.Type is ByReferenceTypeSignature sbrDirect && index is null)
        {
            var elem = sbrDirect.BaseType;
            if (disp == 0 && elem is GenericParameterSignature && value is ConstExpr { Value: 0 })
            {
                baseExpr.Emit(ctx);
                il.Add(CilOpCodes.Initobj, Expr.TypeToken(elem));
                return true;
            }
            if (disp == 0 && (Expr.KindOf(elem) != ValueKind.Struct || IsEnumType(elem)))
            {
                baseExpr.Emit(ctx);
                Expr.EmitAs(ctx, value, elem);
                IndirectExpr.EmitStore(ctx, elem);
                return true;
            }
            if (TypeDefOf(elem) is var btd and >= 0 && Expr.KindOf(elem) == ValueKind.Struct && !IsEnumType(elem))
                return Store(ctx, new IndirectStructExpr(elem, baseExpr), null, 1, disp, size, value);
        }

        if (baseExpr is AddressExpr a && TypeDefOf(a.Target.Type) is var std and >= 0 && index is null)
        {
            if (size == 16 && value is Const128Expr c128
                && StructField(a.Target, std, disp) is FieldExpr
                && StructField(a.Target, std, disp + 8) is FieldExpr)
            {
                return Store(ctx, baseExpr, null, 1, disp, 8, new ConstExpr(unchecked((long)c128.Lo), ValueKind.I8))
                    && Store(ctx, baseExpr, null, 1, disp + 8, 8, new ConstExpr(unchecked((long)c128.Hi), ValueKind.I8));
            }
            if (size is 2 or 4 or 8 && TryStorePackedScalarFields(ctx, a.Target, isStructAddr: true, std, a.Target.Type!, disp, size, value))
                return true;
            if (StructField(a.Target, std, disp) is FieldExpr zf && size > ValueSize(zf.Type!) && IsZero(value))
                return StoreZeros(ctx, a.Target, std, disp, size);   // `mov qword [x], 0`: zeroes two adjacent fields at once
            if (StructField(a.Target, std, disp) is FieldExpr fe)
            {
                BeforeFieldStored?.Invoke(ctx, value, fe);
                new AddressExpr(fe.Instance).Emit(ctx);
                Expr.EmitAs(ctx, value, fe.Type!);
                il.Add(CilOpCodes.Stfld, fe.Field);
                NotifyStored(value, fe);
                return true;
            }
            return false;
        }

        if (baseExpr is IndirectStructExpr ind && TypeDefOf(ind.Type) is var itd2 and >= 0 && index is null)
        {
            if (StructField(ind, itd2, disp) is FieldExpr fe2)
            {
                BeforeFieldStored?.Invoke(ctx, value, fe2);
                new AddressExpr(fe2.Instance).Emit(ctx);
                Expr.EmitAs(ctx, value, fe2.Type!);
                il.Add(CilOpCodes.Stfld, fe2.Field);
                NotifyStored(value, fe2);
                return true;
            }
            return false;
        }

        if (baseExpr is MarkerExpr { Marker: MarkerKind.StaticFields } sm && index is null)
        {
            var ownerSig = StaticOwnerSignature(sm);
            if (FindStaticField(sm.Index, disp, ownerSig) is { } sf && FieldRef(sf, ownerSig) is { } sfr)
            {
                var st = FieldType(sf, ownerSig);
                var se = new StaticFieldExpr(sfr, st);
                BeforeFieldStored?.Invoke(ctx, value, se);
                if (st is GenericParameterSignature && value is ConstExpr { Value: 0 })
                {
                    il.Add(CilOpCodes.Ldsflda, sfr);
                    il.Add(CilOpCodes.Initobj, Expr.TypeToken(st));
                }
                else
                {
                    Expr.EmitAs(ctx, value, st);
                    il.Add(CilOpCodes.Stsfld, sfr);
                }
                NotifyStored(value, se);
                return true;
            }
            if (FindContainingStatic(sm.Index, disp, ownerSig) is { } outer && FieldRef(outer, ownerSig) is { } ofr)
                return Store(ctx, new AddressExpr(new StaticFieldExpr(ofr, FieldType(outer, ownerSig))), null, 1, disp - outer.Offset, size, value);
            return false;
        }

        NormalizeArrayPointerExpr(ref baseExpr, ref index, ref scale, ref disp);
        if (baseExpr.Kind != ValueKind.Ref || baseExpr.Type is null) return false;

        if (baseExpr.Type is SzArrayTypeSignature arr)
        {
            int elemSize = ValueSize(arr.BaseType);
            PeelScale(ref index, ref scale);
            if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var innerIdx, Right: ConstExpr { Value: var c } })
            {
                index = innerIdx;
                disp += c * scale;
            }
            Expr? idx = index is not null && scale == elemSize && disp >= 0 && (disp - ArrayDataOffset) % elemSize == 0 ? OffsetIndex(index, (disp - ArrayDataOffset) / elemSize)
                : index is null && disp >= ArrayDataOffset && (disp - ArrayDataOffset) % elemSize == 0 ? new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4)
                : null;
            idx ??= ByteOffsetIndex(arr, index, scale, disp);
            if (idx is null)
            {
                if (Expr.KindOf(arr.BaseType) == ValueKind.Struct && disp >= ArrayDataOffset)
                {
                    Expr? elemIdx = index is not null && scale > 0 && elemSize % scale == 0
                        ? OffsetIndex(UnscaleIndex(index, elemSize / scale), (disp - ArrayDataOffset) / elemSize)
                        : index is null ? new ConstExpr((disp - ArrayDataOffset) / elemSize, ValueKind.I4) : null;
                    if (elemIdx is not null)
                        return Store(ctx, new AddressExpr(new ArrayElementExpr(baseExpr, elemIdx, arr.BaseType)), null, 1, (disp - ArrayDataOffset) % elemSize, size, value);
                    if (TryAffineElement(index, scale, disp, elemSize, size, out var affineIdx, out var affineOff)
                        && affineIdx is not null)
                        return Store(ctx, new AddressExpr(new ArrayElementExpr(baseExpr, affineIdx, arr.BaseType)), null, 1, affineOff, size, value);
                }
                return false;
            }
            if (Expr.KindOf(arr.BaseType) == ValueKind.Struct && (value is StructChunkExpr || size < elemSize && value.Kind != ValueKind.Struct))
                return Store(ctx, new AddressExpr(new ArrayElementExpr(baseExpr, idx, arr.BaseType)), null, 1, 0, size, value);
            baseExpr.Emit(ctx);
            Expr.EmitAs(ctx, idx, _module.CorLibTypeFactory.Int32);
            Expr.EmitAs(ctx, value, arr.BaseType);
            il.Add(CilOpCodes.Stelem, arr.BaseType.ToTypeDefOrRef());
            return true;
        }

        var td = TypeDefOf(baseExpr.Type);
        if (td < 0 || index is not null) return false;
        if (size == 16 && value is Const128Expr c128Obj
            && FindInstanceField(td, disp, baseExpr.Type) is not null && FindInstanceField(td, disp + 8, baseExpr.Type) is not null)
        {
            return Store(ctx, baseExpr, null, 1, disp, 8, new ConstExpr(unchecked((long)c128Obj.Lo), ValueKind.I8))
                && Store(ctx, baseExpr, null, 1, disp + 8, 8, new ConstExpr(unchecked((long)c128Obj.Hi), ValueKind.I8));
        }
        if (FindInstanceField(td, disp, baseExpr.Type) is { } f && FieldRefForLoadedBase(f, baseExpr.Type) is { } fr)
        {
            var ft = FieldType(f, baseExpr.Type);
            if (size is 2 or 4 or 8 && ValueSize(ft) < size
                && TryStorePackedScalarFields(ctx, baseExpr, isStructAddr: false, td, baseExpr.Type, disp, size, value))
                return true;
            if (Expr.KindOf(ft) == ValueKind.Struct && (value is StructChunkExpr || size < ValueSize(ft) && value.Kind != ValueKind.Struct))
                return Store(ctx, new AddressExpr(new FieldExpr(baseExpr, fr, ft)), null, 1, 0, size, value);
            // Whole-struct primitive store into a single-field struct: the one
            // instance field at offset 0 covers every byte, so storing the
            // primitive into that field is the exact value construction.
            // Multi-field structs decline: one primitive cannot name them.
            if (Expr.KindOf(ft) == ValueKind.Struct && IsEnumType(ft)
                && value.Kind is ValueKind.I4 or ValueKind.I8
                && size == ValueSize(ft))
            {
                Diagnostics.ShapeCounters.Hit($"enum-field-store:size{size}:value={value.Kind}");
                baseExpr.Emit(ctx);
                Expr.EmitAs(ctx, value, ft);
                ctx.IL.Add(CilOpCodes.Stfld, fr);
                return true;
            }
            if (Expr.KindOf(ft) == ValueKind.Struct && value.Kind is ValueKind.I4 or ValueKind.I8
                    or ValueKind.R4 or ValueKind.R8
                && size == ValueSize(ft) && TypeDefOf(ft) is var ftd and >= 0
                && FieldsOf(ftd, ft).Where(x => !x.IsStatic).ToList() is [{ Offset: 0 } onlyField]
                && ValueSize(FieldType(onlyField, ft)) == size)
            {
                Diagnostics.ShapeCounters.Hit($"single-field-struct-store:size{size}:value={value.Kind}");
                return Store(ctx, new AddressExpr(new FieldExpr(baseExpr, fr, ft)), null, 1, 0, size, value);
            }
            if (Expr.KindOf(ft) == ValueKind.Struct && value.Kind != ValueKind.Struct
                || Expr.KindOf(ft) == ValueKind.Struct && value.Type is { } vt
                    && !SignatureComparer.Default.Equals(vt, ft))
                Diagnostics.ShapeCounters.Hit(
                    $"struct-field-store:value={value.GetType().Name}/{value.Kind}:valuetype={TypeCategory(value.Type)}"
                    + $":target={TypeCategory(ft)}:size{size}:targetsize{ValueSize(ft)}"
                    + $":fields{(TypeDefOf(ft) is var tfd and >= 0 ? Math.Min(FieldsOf(tfd, ft).Count(x => !x.IsStatic), 8) : -1)}");
            var feObj = new FieldExpr(baseExpr, fr, ft);
            BeforeFieldStored?.Invoke(ctx, value, feObj);
            baseExpr.Emit(ctx);
            Expr.EmitAs(ctx, value, ft);
            il.Add(CilOpCodes.Stfld, fr);
            NotifyStored(value, feObj);
            return true;
        }
        if (FindContainingInstance(td, disp, baseExpr.Type) is { } of && FieldRefForLoadedBase(of, baseExpr.Type) is { } ofr2)
            return Store(ctx, new AddressExpr(new FieldExpr(baseExpr, ofr2, FieldType(of, baseExpr.Type))), null, 1, disp - of.Offset, size, value);
        // Store-decline field-map ceiling: how the displacement sits against
        // the known instance-field offsets (exact field present but unusable,
        // inside a field, in a gap, beyond the last field).
        var offsets = InstanceFields(td, baseExpr.Type).Where(f => !f.IsStatic)
            .Select(f => f.Offset).OrderBy(o => o).ToList();
        var relation = offsets.Contains((int)disp) ? "exact"
            : offsets.Count == 0 ? "no-fields"
            : disp < offsets[0] ? "before-first"
            : disp > offsets[^1] ? "after-last" : "gap";
        Diagnostics.ShapeCounters.Hit(
            $"store-field-map:base={TypeCategory(baseExpr.Type)}:relation={relation}"
            + $":disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}:size{size}"
            + $":fields{Math.Min(offsets.Count, 16)}:value={(value is ConstExpr { Value: 0 } ? "zero" : value.GetType().Name)}");
        var nearest = InstanceFields(td, baseExpr.Type).Where(f => !f.IsStatic)
            .OrderBy(f => Math.Abs(f.Offset - disp)).FirstOrDefault();
        Diagnostics.ShapeCounters.Hit(
            $"store-field-map-nearest:relation={relation}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}"
            + $":nearestoff{(nearest.Offset is >= 0 and <= 0x80 ? nearest.Offset.ToString("X") : "other")}"
            + $":nearesttype={TypeCategory(FieldType(nearest, baseExpr.Type))}"
            + $":nearestsize{ValueSize(FieldType(nearest, baseExpr.Type))}:size{size}");
        var declaringTd = (uint)CurrentMethodIndex < (uint)_md.Methods.Length
            ? _md.Methods[CurrentMethodIndex].DeclaringType : -1;
        Diagnostics.ShapeCounters.Hit(
            $"store-field-map-declaring:relation={relation}"
            + $":declaring={(declaringTd == td ? "same" : declaringTd < 0 ? "none" : FindInstanceField(declaringTd, disp) is not null ? "field-in-declaring" : "other")}"
            + $":baseexpr={baseExpr.GetType().Name}:disp{(disp is >= 0 and <= 0x80 ? disp.ToString("X") : "other")}");
        return false;
    }

    internal bool FitsSingleField(int td, long disp, int size, Expr field)
    {
        var fsz = ValueSize(field.Type!);
        if (size <= fsz) return true;
        if (size > 4) return false;
        foreach (var f in FieldsOf(td))
            if (!f.IsStatic && f.Offset > disp && f.Offset < disp + size)
                return false;
        return true;
    }

    private bool TryStorePackedScalarFields(
        EmitContext ctx, Expr owner, bool isStructAddr, int td, TypeSignature ownerType, long disp, int size, Expr value)
    {
        var hasConst = TryExtract64BitConstant(value, out var rawBits);
        if (!hasConst && value.Kind is not (ValueKind.I4 or ValueKind.I8))
            return false;
        var subFields = InstanceFields(td, ownerType)
            .Where(f => !f.IsStatic && f.Offset >= disp && f.Offset < disp + size)
            .OrderBy(f => f.Offset)
            .ToList();
        if (subFields.Count < (hasConst ? 2 : 1))
            return false;

        var parts = new List<(IFieldDescriptor Field, TypeSignature Type, Expr PartExpr, long Offset)>(subFields.Count);
        var prevEnd = disp;
        foreach (var sf in subFields)
        {
            if (sf.Offset < prevEnd || FieldRefForLoadedBase(sf, ownerType) is not { } sfr)
                return false;
            var sft = FieldType(sf, ownerType);
            var sk = Expr.KindOf(sft);
            var fsz = ValueSize(sft);
            if (fsz <= 0 || sf.Offset + fsz > disp + size)
                return false;
            var bitOff = (int)((sf.Offset - disp) * 8);
            var mask = fsz >= 8 ? ulong.MaxValue : ((1UL << (fsz * 8)) - 1UL);
            var slice = hasConst ? ((rawBits >> bitOff) & mask) : 0UL;
            if (sk == ValueKind.Ref)
            {
                if (!hasConst || slice != 0)
                    return false;
            }
            else if (sk is not (ValueKind.I4 or ValueKind.R4 or ValueKind.I8 or ValueKind.R8))
            {
                return false;
            }
            prevEnd = sf.Offset + fsz;
            Expr partExpr;
            if (hasConst)
            {
                partExpr = PackedSliceExpr(slice, sft, sk);
            }
            else
            {
                if (sk is not (ValueKind.I4 or ValueKind.I8))
                    return false;
                if (value.Kind == ValueKind.I4 && bitOff >= 32)
                {
                    partExpr = new ConstExpr(0, ValueKind.I4);
                }
                else
                {
                    Expr shifted = bitOff == 0
                        ? value
                        : new BinaryExpr(CilOpCodes.Shr_Un, value, new ConstExpr(bitOff, ValueKind.I4), value.Kind);
                    partExpr = fsz >= 4 || value.Kind == ValueKind.I8 && fsz >= 8
                        ? (shifted.Kind == ValueKind.I8 && fsz <= 4 ? new ConvExpr(shifted, _module.CorLibTypeFactory.Int32) : shifted)
                        : new BinaryExpr(CilOpCodes.And, shifted.Kind == ValueKind.I8 ? new ConvExpr(shifted, _module.CorLibTypeFactory.Int32) : shifted,
                            new ConstExpr(unchecked((int)mask), ValueKind.I4), ValueKind.I4);
                }
            }
            parts.Add((sfr, sft, partExpr, sf.Offset));
        }

        foreach (var (fr, sft, partExpr, offset) in parts)
        {
            var fe = isStructAddr
                ? (StructField(owner, td, offset) as FieldExpr ?? new FieldExpr(owner, fr, sft))
                : new FieldExpr(owner, fr, sft);
            BeforeFieldStored?.Invoke(ctx, partExpr, fe);
            if (isStructAddr) new AddressExpr(fe.Instance).Emit(ctx);
            else owner.Emit(ctx);
            Expr.EmitAs(ctx, partExpr, sft);
            ctx.IL.Add(CilOpCodes.Stfld, fe.Field);
            NotifyStored(partExpr, fe);
        }
        return true;
    }

    private static Expr PackedSliceExpr(ulong slice, TypeSignature targetType, ValueKind k) => k switch
    {
        ValueKind.R4 => new FloatExpr(BitConverter.UInt32BitsToSingle(unchecked((uint)slice)), true),
        ValueKind.R8 => new FloatExpr(BitConverter.UInt64BitsToDouble(slice), false),
        ValueKind.I8 => new ConstExpr(unchecked((long)slice), ValueKind.I8),
        ValueKind.Ref => new ConstExpr(0, ValueKind.Ref),
        _ => new ConstExpr(unchecked((int)slice), ValueKind.I4),
    };

    private static bool TryExtract64BitConstant(Expr value, out ulong bits)
    {
        switch (value)
        {
            case ConstExpr c:
                bits = unchecked((ulong)c.Value);
                return true;
            case FloatExpr { Kind: ValueKind.R8 } fd:
                bits = unchecked((ulong)BitConverter.DoubleToInt64Bits(fd.Value));
                return true;
            default:
                bits = 0;
                return false;
        }
    }

    private void NotifyStored(Expr value, Expr fieldExpr)
    {
        if (value is (BinaryExpr or UnaryExpr or MathCallExpr) && value.Kind == fieldExpr.Kind)
            OnFieldStored?.Invoke(value, fieldExpr);
    }

    /// <summary>
    /// Strength-reduced indexing (Clang): <c>[arr + off]</c> with a byte-offset induction register <c>off = 0x20 + size·k</c>.
    /// The element index is <c>(off + disp - 0x20) / size</c>: exact, if not pretty, instead of a native store.
    /// </summary>
    private Expr? ByteOffsetIndex(SzArrayTypeSignature arr, Expr? index, int scale, long disp)
    {
        if (index is null || scale != 1 || index.Kind is not (ValueKind.I4 or ValueKind.I8) || Expr.KindOf(arr.BaseType) == ValueKind.Struct) return null;
        var size = ValueSize(arr.BaseType);
        if (size <= 1) return null;
        return UnscaleIndex(OffsetIndex(index, disp - ArrayDataOffset), size);
    }

    /// <summary>Generic arithmetic template of an index expression for shape counters; constants are arithmetic only.</summary>
    private string IndexShape(Expr expr, int depth) => expr switch
    {
        ConstExpr c => $"const{(c.Value is >= -64 and <= 65536 ? c.Value.ToString() : "big")}",
        LocalExpr local when depth < 3 && SpillOriginResolver?.Invoke(local.Local) is { } origin
            && !ReferenceEquals(origin, expr) => $"local[{IndexShape(origin, depth + 1)}]",
        LocalExpr => "local",
        ArgExpr => "arg",
        FieldExpr => "field",
        ConvExpr cv when depth < 3 => $"conv({IndexShape(cv.Operand, depth + 1)})",
        BinaryExpr b when depth < 3 => $"{b.Op.Code}({IndexShape(b.Left, depth + 1)},{IndexShape(b.Right, depth + 1)})",
        UnaryExpr u when depth < 3 => $"{u.Op.Code}({IndexShape(u.Operand, depth + 1)})",
        _ => expr.GetType().Name,
    };

    /// <summary>
    /// Affine index constraint meet: the index expression is proven to be
    /// <c>coeff·atom + const</c> (spill origins expanded, widening conversions
    /// transparent), and the consumer layout demands element stride
    /// <paramref name="elemSize"/> at the array data offset. The load/store
    /// resolves only when <c>scale·coeff</c> is exactly the stride and the
    /// remaining constant lands inside one element; any other coefficient,
    /// a second atom, or a narrowing conversion declines. This recovers
    /// strength-reduced struct-array indexing (entry tables) where the
    /// compiler folded the stride into the index arithmetic.
    /// </summary>
    internal bool TryAffineElement(
        Expr? index, int scale, long disp, int elemSize, int size,
        out Expr? elemIndex, out int fieldOffset)
    {
        elemIndex = null;
        fieldOffset = 0;
        if (index is null || scale <= 0 || elemSize <= 0) return false;
        if (AffineOf(index, 0) is not { } affine) return false;
        var totalConst = scale * affine.Const + disp - ArrayDataOffset;
        if (affine.Coeff == 0)
        {
            if (totalConst < 0) return false;
            elemIndex = new ConstExpr(totalConst / elemSize, ValueKind.I4);
            fieldOffset = (int)(totalConst % elemSize);
        }
        else
        {
            if (scale * affine.Coeff != elemSize || affine.Atom is null) return false;
            if (totalConst < 0 || totalConst >= elemSize) return false;
            elemIndex = affine.Atom;
            fieldOffset = (int)totalConst;
        }
        if (size > 0 && fieldOffset + size > elemSize && !(fieldOffset == 0 && size >= elemSize))
            return false;
        Diagnostics.ShapeCounters.Hit(
            $"array-affine:elemsize{elemSize}:scale{scale}:coeff{affine.Coeff}:fieldoff{fieldOffset}:size{size}");
        return true;
    }

    private readonly record struct Affine(long Coeff, Expr? Atom, long Const);

    private Affine? AffineOf(Expr expr, int depth)
    {
        if (depth > 6) return null;
        switch (expr)
        {
            case ConstExpr c:
                return new Affine(0, null, c.Value);
            case LocalExpr local when SpillOriginResolver?.Invoke(local.Local) is { } origin
                && !ReferenceEquals(origin, expr)
                && AffineOf(origin, depth + 1) is { } expanded
                && expanded.Coeff != 0:
                // The local holds a strength-reduced index value; its unique
                // spill origin is the affine form. A plain atom origin keeps
                // the local itself as the atom (handled below).
                return expanded;
            case ConvExpr cv:
                // Only widening int conversions preserve the affine value.
                return cv.Operand.Kind == ValueKind.I4 && cv.Kind == ValueKind.I8
                    ? AffineOf(cv.Operand, depth + 1)
                    : null;
            case UnaryExpr { Op.Code: CilCode.Neg } u:
                return AffineOf(u.Operand, depth + 1) is { } neg
                    ? new Affine(-neg.Coeff, neg.Atom, -neg.Const)
                    : null;
            case BinaryExpr b:
            {
                if (b.Op.Code is CilCode.Add or CilCode.Sub)
                {
                    if (AffineOf(b.Left, depth + 1) is not { } l
                        || AffineOf(b.Right, depth + 1) is not { } r)
                        return null;
                    var sign = b.Op.Code == CilCode.Add ? 1 : -1;
                    if (l.Coeff != 0 && r.Coeff != 0
                        && (l.Atom is null || r.Atom is null || !SameValue(l.Atom, r.Atom)))
                        return null;
                    var coeff = l.Coeff + sign * r.Coeff;
                    if (Math.Abs(coeff) > 1 << 20) return null;
                    return new Affine(coeff, l.Atom ?? r.Atom, l.Const + sign * r.Const);
                }
                if (b.Op.Code == CilCode.Mul)
                {
                    var (inner, factor) = b.Right is ConstExpr rc ? (b.Left, rc.Value)
                        : b.Left is ConstExpr lc ? (b.Right, lc.Value) : (null, 0L);
                    if (inner is null || Math.Abs(factor) > 65536
                        || AffineOf(inner, depth + 1) is not { } m)
                        return null;
                    return new Affine(m.Coeff * factor, m.Atom, m.Const * factor);
                }
                if (b.Op.Code == CilCode.Shl && b.Right is ConstExpr { Value: >= 0 and <= 20 } sh
                    && AffineOf(b.Left, depth + 1) is { } s)
                {
                    var factor = 1L << (int)sh.Value;
                    return new Affine(s.Coeff * factor, s.Atom, s.Const * factor);
                }
                return null;
            }
            default:
                return expr.Kind is ValueKind.I4 or ValueKind.I8
                    && expr is not NativeExpr and not MarkerExpr
                    ? new Affine(1, UnwrapIntConv(expr), 0)
                    : null;
        }
    }

    private static void PeelScale(ref Expr? index, ref int scale)
    {
        for (var step = 0; step < 3 && index is not null; step++)
        {
            var inner = UnwrapIntConv(index);
            if (inner is BinaryExpr { Op.Code: CilCode.Mul, Left: var mulIdx, Right: ConstExpr { Value: > 1 and <= 65536 and var mulScale } }
                && (long)scale * mulScale <= 65536)
            {
                index = UnwrapIntConv(mulIdx);
                scale *= (int)mulScale;
                continue;
            }
            if (inner is BinaryExpr { Op.Code: CilCode.Shl, Left: var shIdx, Right: ConstExpr { Value: >= 1 and <= 5 and var sh } }
                && (long)scale << (int)sh <= 65536)
            {
                index = UnwrapIntConv(shIdx);
                scale <<= (int)sh;
                continue;
            }
            if (inner is BinaryExpr { Op.Code: CilCode.Add, Left: var addL, Right: var addR }
                && SameValue(addL, addR) && (long)scale * 2 <= 65536)
            {
                index = UnwrapIntConv(addL);
                scale *= 2;
                continue;
            }
            break;
        }
    }

    private static Expr UnwrapIntConv(Expr e)
    {
        while (e is ConvExpr c && c.Operand.Kind is ValueKind.I4 or ValueKind.I8 && c.Kind is ValueKind.I4 or ValueKind.I8)
            e = c.Operand;
        return e;
    }

    public Expr? TryOffsetArrayElement(AddressExpr addr, long disp)
    {
        if (addr.Target is ArrayElementExpr ae && ae.Type is { } et && ValueSize(et) is > 0 and var es && disp % es == 0)
            return new AddressExpr(new ArrayElementExpr(ae.Array, OffsetIndex(ae.Index, disp / es), et));
        return null;
    }

    private static Expr OffsetIndex(Expr index, long offset) => offset == 0 ? index
        : index is BinaryExpr { Op.Code: CilCode.Sub, Left: var inner, Right: ConstExpr rc } && rc.Value == offset ? inner
        : index is BinaryExpr { Op.Code: CilCode.Add, Left: var inner2, Right: ConstExpr rc2 } && rc2.Value == -offset ? inner2
        : new BinaryExpr(offset > 0 ? CilOpCodes.Add : CilOpCodes.Sub, index, new ConstExpr(Math.Abs(offset), index.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4), index.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);

    private static Expr UnscaleIndex(Expr index, int ratio)
    {
        if (ratio <= 1) return index;
        if (index is ConvExpr cv) return new ConvExpr(UnscaleIndex(cv.Operand, ratio), cv.Type);
        if (index is BinaryExpr { Op.Code: CilCode.Mul, Left: var l, Right: ConstExpr { Value: var m } } && m == ratio) return l;
        if (index is BinaryExpr { Op.Code: CilCode.Shl, Left: var sl, Right: ConstExpr { Value: >= 1 and <= 30 and var sh } })
        {
            var factor = 1L << (int)sh;
            if (factor == ratio) return sl;
            if (factor > ratio && factor % ratio == 0)
            {
                var remShift = (int)sh - System.Numerics.BitOperations.TrailingZeroCount((uint)ratio);
                var sk = sl.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4;
                return new BinaryExpr(CilOpCodes.Shl, sl, new ConstExpr(remShift, ValueKind.I4), sk);
            }
        }
        if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var a, Right: BinaryExpr { Op.Code: CilCode.Mul, Left: var b, Right: ConstExpr { Value: var k } } }
            && k + 1 == ratio && SameValue(a, b)) return a;
        if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var a2, Right: BinaryExpr { Op.Code: CilCode.Shl, Left: var b2, Right: ConstExpr { Value: var sh2 } } }
            && (1L << (int)sh2) + 1 == ratio && SameValue(a2, b2)) return a2;
        if (index is BinaryExpr { Op.Code: CilCode.Add, Left: var x, Right: ConstExpr { Value: var c } } && c % ratio == 0)
            return OffsetIndex(UnscaleIndex(x, ratio), c / ratio);
        if (index is BinaryExpr { Op.Code: CilCode.Sub, Left: var sx, Right: ConstExpr { Value: var sc } } && sc % ratio == 0)
            return OffsetIndex(UnscaleIndex(sx, ratio), -(sc / ratio));
        var kind = index.Kind == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4;
        return new BinaryExpr(CilOpCodes.Div, index, new ConstExpr(ratio, kind), kind);
    }

    private static bool SameValue(Expr a, Expr b)
    {
        while (a is ConvExpr ca) a = ca.Operand;
        while (b is ConvExpr cb) b = cb.Operand;
        return ReferenceEquals(a, b) || a is LocalExpr la && b is LocalExpr lb && la.Local == lb.Local
               || a is ArgExpr aa && b is ArgExpr ab && aa.Parameter == ab.Parameter;
    }

    private static bool IsZero(Expr e) => e is ConstExpr { Value: 0 } or FloatExpr { Value: 0 };

    private bool StoreZeros(EmitContext ctx, Expr target, int td, long disp, int size)
    {
        var any = false;
        foreach (var f in FieldsOf(td, target.Type).Where(f => !f.IsStatic && f.Offset >= disp && f.Offset < disp + size))
        {
            if (StructField(target, td, f.Offset) is not FieldExpr part || part.Type is not { } pt) continue;
            var k = Expr.KindOf(pt);
            Expr zero = k is ValueKind.R4 or ValueKind.R8 ? new FloatExpr(0, k == ValueKind.R4) : new ConstExpr(0, k == ValueKind.I8 ? ValueKind.I8 : ValueKind.I4);
            new AddressExpr(part.Instance).Emit(ctx);
            Expr.EmitAs(ctx, zero, pt);
            ctx.IL.Add(CilOpCodes.Stfld, part.Field);
            any = true;
        }
        return any;
    }

    /// <summary>
    /// Struct copy through registers: copies the fields tiling [offset, offset+size)
    /// from source to target. Full coverage is required on both sides — a field
    /// straddling either edge, an unresolvable field, or a size mismatch declines
    /// the whole copy to visible residue instead of silently copying part of the
    /// chunk or writing bytes outside it.
    /// </summary>
    private bool CopyChunk(EmitContext ctx, StructChunkExpr chunk, Expr target, int targetTypeDef, int offset, int size)
    {
        var srcTd = TypeDefOf(chunk.Source.Type);
        if (srcTd < 0 || target.Type is not { } targetType || chunk.Source.Type is not { } sourceType)
            return false;
        // Same exact type on both sides: field-wise copy reads source fields directly,
        // so chunk boundaries do not change the resulting struct value. Different
        // layouts must tile exactly or the copy declines.
        var sameType = SignatureComparer.Default.Equals(sourceType, targetType);
        var strict = !sameType
            && Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_STRUCT_FULL_COVERAGE") != "1";
        if (strict && (!FieldsTileExactly(targetTypeDef, targetType, offset, size)
                       || !FieldsTileExactly(srcTd, sourceType, chunk.Offset, size)))
        {
            ShapeCounters.Hit($"struct-copychunk-decline:coverage={chunk.Coverage}:size{size}");
            return false;
        }
        // Resolve every field before emitting any store, so a decline emits nothing.
        var plan = new List<(Expr Src, FieldExpr Dst)>();
        foreach (var f in FieldsOf(targetTypeDef, target.Type).Where(f => !f.IsStatic && f.Offset >= offset && f.Offset < offset + size))
        {
            var srcField = StructField(chunk.Source, srcTd, chunk.Offset + (f.Offset - offset));
            var dstField = StructField(target, targetTypeDef, f.Offset);
            if (srcField is null || dstField is not FieldExpr dfe)
            {
                if (strict)
                {
                    ShapeCounters.Hit($"struct-copychunk-decline:unresolved-field:size{size}");
                    return false;
                }
                continue;
            }
            if (strict && srcField.Type is { } srcType && dfe.Type is { } dstType
                && ValueSize(srcType) != ValueSize(dstType))
            {
                ShapeCounters.Hit($"struct-copychunk-decline:field-size:size{size}");
                return false;
            }
            plan.Add((srcField, dfe));
        }
        if (plan.Count == 0) return false;
        ShapeCounters.Hit($"struct-copychunk:coverage={chunk.Coverage}:size{size}:fields{plan.Count}:sametype{(sameType ? "yes" : "no")}");
        foreach (var (srcField, dfe) in plan)
        {
            new AddressExpr(dfe.Instance).Emit(ctx);
            Expr.EmitAs(ctx, srcField, dfe.Type!);
            ctx.IL.Add(CilOpCodes.Stfld, dfe.Field);
        }
        return true;
    }

    /// <summary>
    /// Whether a value type definition is a strict subclass of, or implements
    /// (directly or through a base class), the target type definition. Used
    /// where a recovered value forwards to a parameter of interface type: the
    /// metadata interface list is the evidence, not the consumer shape.
    /// </summary>
    public bool IsDerivedFromOrImplements(int valueDef, int targetDef)
    {
        if (IsStrictDerivedFrom(valueDef, targetDef)) return true;
        if (_reg is null) return false;
        var seen = new HashSet<int>();
        var current = valueDef;
        while ((uint)current < (uint)_md.TypeDefinitions.Length && seen.Add(current))
        {
            var definition = _md.TypeDefinitions[current];
            for (var i = 0; i < definition.InterfacesCount; i++)
            {
                var typeIndex = _md.Interfaces[definition.InterfacesStart + i];
                if (!_reg.TryGetType(typeIndex, out var iface)) continue;
                if (_names.ResolveTypeDefIndex(iface) == targetDef) return true;
            }
            if (definition.ParentIndex < 0 || !_reg.TryGetType(definition.ParentIndex, out var parent))
                return false;
            current = _names.ResolveTypeDefIndex(parent);
        }
        return false;
    }

    /// <summary>True when <paramref name="derivedTd"/> strictly inherits from <paramref name="baseTd"/>.</summary>
    public bool IsStrictDerivedFrom(int derivedTd, int baseTd)
    {
        if (derivedTd < 0 || baseTd < 0 || derivedTd == baseTd || _reg is null) return false;
        var cur = derivedTd;
        for (var d = 0; d < 32 && (uint)cur < (uint)_md.TypeDefinitions.Length; d++)
        {
            var parentIdx = _md.TypeDefinitions[cur].ParentIndex;
            if (parentIdx < 0 || !_reg.TryGetType(parentIdx, out var pt)) return false;
            var ptd = _names.ResolveTypeDefIndex(pt);
            if (ptd == baseTd) return true;
            if (ptd < 0 || ptd == cur) return false;
            cur = ptd;
        }
        return false;
    }
}

/// <summary>string[index] via String::get_Chars.</summary>
public sealed class StringCharExpr(Expr str, Expr index) : Expr
{
    public Expr String => str;
    public Expr Index => index;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        str.Emit(ctx);
        EmitAs(ctx, index, ctx.Module.CorLibTypeFactory.Int32);
        var f = ctx.Module.CorLibTypeFactory;
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference((IMemberRefParent)f.String.Type, "get_Chars",
            MethodSignature.CreateInstance(f.Char, [f.Int32])));
    }
}

/// <summary>string.Length via String::get_Length.</summary>
public sealed class StringLengthExpr(Expr str) : Expr
{
    public Expr String => str;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        str.Emit(ctx);
        var f = ctx.Module.CorLibTypeFactory;
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference((IMemberRefParent)f.String.Type, "get_Length", MethodSignature.CreateInstance(f.Int32)));
    }
}

public sealed class SystemArrayLengthExpr(Expr array, TypeSignature arrayType) : Expr
{
    public Expr Array => array;
    public override ValueKind Kind => ValueKind.I4;
    public override void Emit(EmitContext ctx)
    {
        array.Emit(ctx);
        var f = ctx.Module.CorLibTypeFactory;
        ctx.IL.Add(CilOpCodes.Callvirt, new MemberReference(arrayType.ToTypeDefOrRef(), "get_Length", MethodSignature.CreateInstance(f.Int32)));
    }
}
