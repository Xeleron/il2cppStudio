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
