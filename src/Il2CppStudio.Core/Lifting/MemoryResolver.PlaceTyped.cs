using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>How a primitive access was resolved against a typed place's field layout.</summary>
internal enum PlaceSelection
{
    /// <summary>No place-typed proof; the caller keeps its existing resolution.</summary>
    None,
    /// <summary>An overlapping field at the access offset uniquely matches the access kind and width.</summary>
    ExactKindMatch,
    /// <summary>Scalar fields tile the access exactly; the value is their packed bits.</summary>
    PackedFields,
    /// <summary>The access lies strictly inside one primitive field; shift/mask (load) or read-modify-write (store).</summary>
    InsidePrimitive,
    /// <summary>Overlapping fields disagree and none uniquely matches the access; decline rather than guess.</summary>
    Ambiguous,
}

/// <summary>One field of a typed place, reduced to the layout facts place selection may use.</summary>
internal readonly record struct PlaceCandidate(int Offset, int Size, ValueKind Kind);

public sealed partial class MemoryResolver
{
    /// <summary>
    /// Pure place-typed selection over a field layout. An access is proven only
    /// when the layout names it uniquely: an exact-offset field matching the
    /// access kind and width (overlapping union fields are separated by the
    /// access itself, never by declaration order), scalar fields tiling the
    /// access with no gap, overlap, straddle or reference lane, or an access
    /// strictly inside one primitive field. Anything else is
    /// <see cref="PlaceSelection.None"/> or <see cref="PlaceSelection.Ambiguous"/>
    /// and the caller must not invent a field.
    /// </summary>
    internal static PlaceSelection SelectPlace(
        IReadOnlyList<PlaceCandidate> fields, long disp, int size, ValueKind? accessKind,
        int pointerSize, out int chosen)
    {
        chosen = -1;
        if (size is not (1 or 2 or 4 or 8) || disp < 0 || disp > int.MaxValue - size)
            return PlaceSelection.None;
        var offset = (int)disp;
        var primitiveAccess = accessKind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8
            || accessKind is null && size < pointerSize;

        // Exact-offset overlapping fields: the access kind/width is the proof
        // that separates a union. Only override the caller's first-field pick
        // when that pick cannot carry the access (reference/struct place for a
        // primitive access, or the reverse for a reference store) and exactly
        // one candidate can.
        var firstExact = -1;
        var exactCount = 0;
        for (var i = 0; i < fields.Count; i++)
            if (fields[i].Offset == offset)
            {
                if (firstExact < 0) firstExact = i;
                exactCount++;
            }
        if (exactCount > 1)
        {
            var match = -1;
            var matches = 0;
            for (var i = 0; i < fields.Count; i++)
            {
                var f = fields[i];
                if (f.Offset != offset || f.Size != size) continue;
                var kindMatches = accessKind is { } kind
                    ? f.Kind == kind
                    : primitiveAccess && f.Kind is ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8;
                if (!kindMatches) continue;
                match = i;
                matches++;
            }
            if (matches == 1 && match != firstExact
                && (primitiveAccess && fields[firstExact].Kind is ValueKind.Ref or ValueKind.Struct
                    || accessKind == ValueKind.Ref && fields[firstExact].Kind != ValueKind.Ref))
            {
                chosen = match;
                return PlaceSelection.ExactKindMatch;
            }
            if (matches != 1 && primitiveAccess
                && fields[firstExact].Kind is ValueKind.Ref or ValueKind.Struct)
                return PlaceSelection.Ambiguous;
        }

        // Packed/inside accesses may also be untyped (a plain register
        // load): the tiling/inside proof names the exact bits either way,
        // and a reference consumer still declines at conversion. The
        // exact-offset override above stays strict, because there the
        // access kind is the only proof separating overlapping fields.
        if (!primitiveAccess && accessKind is not null) return PlaceSelection.None;

        // Packed wide access: scalar fields tile [disp, disp+size) exactly.
        // A single exact field of the access width is the caller's plain case.
        if (size >= 2 && !(firstExact >= 0 && fields[firstExact].Size == size))
        {
            var cursor = offset;
            var lanes = 0;
            var tiled = true;
            foreach (var f in fields.Where(f => f.Offset >= offset && f.Offset < offset + size)
                         .OrderBy(f => f.Offset))
            {
                if (f.Offset != cursor || f.Size <= 0 || f.Offset + f.Size > offset + size
                    || f.Kind is not (ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8))
                {
                    tiled = false;
                    break;
                }
                cursor += f.Size;
                lanes++;
            }
            // A field straddling either edge breaks the tiling proof.
            if (tiled && lanes >= 2 && cursor == offset + size
                && !fields.Any(f => f.Offset < offset && f.Offset + f.Size > offset))
                return PlaceSelection.PackedFields;
        }

        // Access strictly inside one primitive field.
        var inside = -1;
        var insideCount = 0;
        for (var i = 0; i < fields.Count; i++)
        {
            var f = fields[i];
            if (f.Offset < offset && offset + size <= f.Offset + f.Size
                && f.Kind is ValueKind.I4 or ValueKind.I8)
            {
                inside = i;
                insideCount++;
            }
        }
        if (insideCount == 1 && firstExact < 0)
        {
            chosen = inside;
            return PlaceSelection.InsidePrimitive;
        }
        return insideCount > 1 ? PlaceSelection.Ambiguous : PlaceSelection.None;
    }

    private static bool IsPurePlaceBase(Expr e) => e switch
    {
        LocalExpr or ArgExpr or ThisStructExpr or StaticFieldExpr => true,
        FieldExpr f => IsPurePlaceBase(f.Instance),
        ArrayElementExpr ae => IsPurePlaceBase(ae.Array) && IsPurePlaceBase(ae.Index),
        ConvExpr c => IsPurePlaceBase(c.Operand),
        _ => false,
    };

    private List<(ResolvedField Field, TypeSignature Type)> PlaceFields(
        int typeDef, TypeSignature? owner, bool statics)
    {
        var source = statics
            ? FieldsOf(typeDef).Where(f => f.IsStatic && f.DeclaringTypeDef == typeDef)
            : InstanceFields(typeDef, owner).Where(f => !f.IsStatic);
        return source.Select(f => (f, FieldType(f, owner))).ToList();
    }

    private List<PlaceCandidate> Candidates(
        List<(ResolvedField Field, TypeSignature Type)> fields) =>
        fields.Select(x => new PlaceCandidate(x.Field.Offset, ValueSize(x.Type), Expr.KindOf(x.Type))).ToList();

    /// <summary>
    /// Place-typed primitive load from a reference or static place, or null
    /// when the layout does not prove one (the caller then uses its existing
    /// resolution; ambiguity is counted, never guessed).
    /// </summary>
    internal Expr? TryPlaceTypedLoad(
        Expr? instance, int typeDef, TypeSignature? owner, bool statics,
        long disp, int size, ValueKind? desiredKind)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_PLACE_TYPED") == "1") return null;
        if (typeDef < 0 || (uint)typeDef >= (uint)_md.TypeDefinitions.Length
            || _md.TypeDefinitions[typeDef].IsEnum)
            return null;
        var fields = PlaceFields(typeDef, owner, statics);
        var selection = SelectPlace(Candidates(fields), disp, size, desiredKind, _ptr, out var chosen);
        if (selection == PlaceSelection.Ambiguous)
        {
            ShapeCounters.Hit($"place-typed-ambiguous:load:size{size}:static{(statics ? "yes" : "no")}");
            return null;
        }
        if (selection == PlaceSelection.None) return null;

        Expr FieldOf(int i)
        {
            var (field, type) = fields[i];
            var fr = statics ? FieldRef(field, owner) : FieldRefForLoadedBase(field, owner);
            if (fr is null) return null!;
            return statics
                ? new StaticFieldExpr(fr, type)
                : new FieldExpr(instance!, fr, type);
        }

        switch (selection)
        {
            case PlaceSelection.ExactKindMatch:
            {
                var expr = FieldOf(chosen);
                if (expr is null) return null;
                ShapeCounters.Hit($"place-typed:exact-kind:size{size}:static{(statics ? "yes" : "no")}");
                return expr;
            }
            case PlaceSelection.PackedFields:
            {
                if (!statics && !IsPurePlaceBase(instance!)) return null;
                var lanes = new List<PackedLane>();
                foreach (var (field, type) in fields
                             .Where(x => x.Field.Offset >= disp && x.Field.Offset < disp + size)
                             .OrderBy(x => x.Field.Offset))
                {
                    var i = fields.IndexOf((field, type));
                    var expr = FieldOf(i);
                    if (expr is null) return null;
                    lanes.Add(new PackedLane(field.Offset - (int)disp, ValueSize(type), expr));
                }
                ShapeCounters.Hit($"place-typed:packed:size{size}:lanes{lanes.Count}:static{(statics ? "yes" : "no")}");
                return new PackedChunkExpr(lanes, size);
            }
            case PlaceSelection.InsidePrimitive:
            {
                if (!statics && !IsPurePlaceBase(instance!)) return null;
                var expr = FieldOf(chosen);
                if (expr is null) return null;
                var shift = (int)(disp - fields[chosen].Field.Offset) * 8;
                Expr shifted = shift == 0
                    ? expr
                    : new BinaryExpr(CilOpCodes.Shr_Un, expr, new ConstExpr(shift, ValueKind.I4), expr.Kind);
                var mask = size >= 8 ? -1L : (1L << (size * 8)) - 1;
                ShapeCounters.Hit($"place-typed:inside:size{size}:static{(statics ? "yes" : "no")}");
                return new BinaryExpr(CilOpCodes.And, shifted,
                    new ConstExpr(mask, shifted.Kind), shifted.Kind);
            }
            default:
                return null;
        }
    }

    /// <summary>
    /// Overlapping-field override for a store: the field at the access offset
    /// whose kind and width uniquely match the stored value, when the plain
    /// first-field pick cannot carry it. Null keeps the existing resolution.
    /// </summary>
    internal ResolvedField? PlaceTypedStoreField(
        int typeDef, TypeSignature? owner, bool statics, long disp, int size, ValueKind valueKind)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_PLACE_TYPED") == "1") return null;
        if (typeDef < 0 || (uint)typeDef >= (uint)_md.TypeDefinitions.Length
            || _md.TypeDefinitions[typeDef].IsEnum)
            return null;
        var fields = PlaceFields(typeDef, owner, statics);
        var selection = SelectPlace(Candidates(fields), disp, size, valueKind, _ptr, out var chosen);
        if (selection == PlaceSelection.Ambiguous)
            ShapeCounters.Hit($"place-typed-ambiguous:store:size{size}:static{(statics ? "yes" : "no")}");
        if (selection != PlaceSelection.ExactKindMatch) return null;
        ShapeCounters.Hit($"place-typed:exact-kind-store:size{size}:static{(statics ? "yes" : "no")}");
        return fields[chosen].Field;
    }

    /// <summary>
    /// Read-modify-write store strictly inside one primitive instance field:
    /// the untouched bytes are preserved by masking, exactly as the native
    /// narrow store leaves them. Declines (emitting nothing) unless the base
    /// is a pure place that may be read twice.
    /// </summary>
    internal bool TryPlaceTypedInsideStore(
        EmitContext ctx, Expr instance, int typeDef, TypeSignature owner,
        long disp, int size, Expr value)
    {
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_PLACE_TYPED") == "1") return false;
        if (!IsPurePlaceBase(instance) || value.Kind is not (ValueKind.I4 or ValueKind.I8))
            return false;
        var fields = PlaceFields(typeDef, owner, statics: false);
        var selection = SelectPlace(Candidates(fields), disp, size, value.Kind, _ptr, out var chosen);
        if (selection != PlaceSelection.InsidePrimitive) return false;
        var (field, type) = fields[chosen];
        if (FieldRefForLoadedBase(field, owner) is not { } fr) return false;
        var place = new FieldExpr(instance, fr, type);
        var shift = (int)(disp - field.Offset) * 8;
        var fieldMask = ValueSize(type) >= 8 ? -1L : (1L << (ValueSize(type) * 8)) - 1;
        var accessMask = ((size >= 8 ? -1L : (1L << (size * 8)) - 1) << shift) & fieldMask;
        var kept = new BinaryExpr(CilOpCodes.And, place,
            new ConstExpr(~accessMask & fieldMask, place.Kind), place.Kind);
        Expr inserted = value;
        if (shift > 0)
            inserted = new BinaryExpr(CilOpCodes.Shl, inserted, new ConstExpr(shift, ValueKind.I4), place.Kind);
        inserted = new BinaryExpr(CilOpCodes.And, inserted, new ConstExpr(accessMask, place.Kind), place.Kind);
        var composed = new BinaryExpr(CilOpCodes.Or, kept, inserted, place.Kind);
        BeforeFieldStored?.Invoke(ctx, value, place);
        instance.Emit(ctx);
        Expr.EmitAs(ctx, composed, type);
        ctx.IL.Add(CilOpCodes.Stfld, fr);
        NotifyStored(value, place);
        ShapeCounters.Hit($"place-typed:inside-store:size{size}");
        return true;
    }
}
