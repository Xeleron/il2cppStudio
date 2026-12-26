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

    /// <summary>
    /// Address of an instance field at <c>baseExpr + disp</c> when <paramref name="baseExpr"/> is an
    /// object reference or the address of a struct lvalue (value-type <c>this</c>, a by-ref struct
    /// argument, a struct local). The struct form is what an add-first field store compiles to:
    /// <c>add rcx, fieldOffset; mov [rcx], value; jmp write-barrier</c> — the adjusted register is
    /// the field address, so resolving it here lets the following store emit the proven field
    /// assignment instead of a native statement marker.
    /// </summary>
    public AddressExpr? ResolveFieldAddress(Expr baseExpr, long disp)
    {
        if (TryRebaseFieldAddress(baseExpr, disp, out var rb, out var rd))
        {
            baseExpr = rb;
            disp = rd;
        }
        var structValue = baseExpr switch
        {
            AddressExpr { Target: { Kind: ValueKind.Struct } target } => target,
            IndirectStructExpr indirect => indirect,
            _ => null,
        };
        if (structValue is not null)
        {
            var std = TypeDefOf(structValue.Type);
            return std >= 0 && StructField(structValue, std, disp) is FieldExpr field
                ? new AddressExpr(field)
                : null;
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
        // An add-adjusted base (`add rcx, fieldOffset` before a store through
        // [rcx]) folds back to the unadjusted base plus the total displacement,
        // including at disp 0 where the whole offset lives in the add. The
        // subtract form (`sub rcx, -fieldOffset`, the encoding compilers pick
        // for some offsets) and a conversion-wrapped base are the same proven
        // address arithmetic. The inner base must be a proven object reference
        // or struct lvalue address; anything else stays an unproven native
        // address.
        if (baseExpr is BinaryExpr binary
            && AdjustedOffset(binary) is { } adjusted)
        {
            var inner = adjusted.Inner is ConvExpr conv ? conv.Operand : adjusted.Inner;
            if (inner.Kind == ValueKind.Ref
                || inner is AddressExpr { Target.Kind: ValueKind.Struct }
                || inner is IndirectStructExpr)
            {
                rebasedBase = inner;
                rebasedDisp = disp + adjusted.Offset;
                return true;
            }
        }
        rebasedBase = baseExpr;
        rebasedDisp = disp;
        return false;

        static (Expr Inner, long Offset)? AdjustedOffset(BinaryExpr binary) => binary switch
        {
            { Op.Code: CilCode.Add, Left: var left, Right: ConstExpr c } => (left, c.Value),
            { Op.Code: CilCode.Add, Left: ConstExpr c, Right: var right } => (right, c.Value),
            { Op.Code: CilCode.Sub, Left: var left, Right: ConstExpr c } => (left, -c.Value),
            _ => null,
        };
    }

}
