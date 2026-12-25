using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Shared join-block phi reconciliation, compatible-type selection, and branch-fact propagation
/// across x86, x64, ARM64, and ARMv7 lifters.
/// </summary>
internal static class JoinPhiHelpers
{
    public static bool IsObjectNewExpr(Expr e) =>
        e is NewObjExpr
        || (e is MarkerExpr { Marker: MarkerKind.TypeInfo });

    public static bool CanShareObjectNewPhi(IReadOnlyList<Expr> vals) =>
        vals.Any(v => v is NewObjExpr)
        && vals.All(v => v.Kind == ValueKind.Ref || v is ConstExpr { Value: 0 });

    /// <summary>
    /// Chooses a single CIL local type that cleanly represents all predecessor values reaching a join point
    /// (compatible enums/booleans/integers, reference + null, float + constant bit pattern, uniform structs).
    /// </summary>
    public static TypeSignature? ChooseSlotPhiType(IReadOnlyList<Expr> vals, CorLibTypeFactory corlib, MemoryResolver? mem)
    {
        if (vals.Count == 0 || vals.Any(v => v is NativeExpr))
            return null;

        if (vals.Any(v => v is StringExpr || v.Type?.ElementType == ElementType.String)
            && vals.All(v => v is StringExpr or ConstExpr { Value: 0 } || v.Type?.ElementType == ElementType.String))
            return corlib.String;

        if (vals.Any(v => v.Kind == ValueKind.Ref)
            && vals.All(v => v.Kind == ValueKind.Ref || v is ConstExpr { Value: 0 }))
        {
            var refTypes = vals.Select(v => v.Type)
                .Where(t => t is not null && Expr.KindOf(t) == ValueKind.Ref)
                .Cast<TypeSignature>()
                .Distinct(SignatureComparer.Default)
                .ToList();
            // One agreed type (null arms aside) keeps it; differing arm types
            // unify only at object, never at a sibling arm's type.
            return refTypes.Count == 1 ? refTypes[0] : corlib.Object;
        }

        if (vals.Any(v => v.Kind == ValueKind.R4)
            && vals.All(v => v.Kind == ValueKind.R4 || v is ConstExpr { Kind: ValueKind.I4 }))
            return corlib.Single;

        if (vals.Any(v => v.Kind == ValueKind.R8)
            && vals.All(v => v.Kind == ValueKind.R8 || v is ConstExpr { Kind: ValueKind.I8 }))
            return corlib.Double;

        if (vals.All(v => v.Kind == ValueKind.I4))
        {
            var enumTypes = vals.Select(v => v.Type)
                .Where(t => t is not null && mem?.IsEnum(t) == true)
                .Cast<TypeSignature>()
                .Distinct(SignatureComparer.Default)
                .ToList();
            if (enumTypes.Count == 1 && vals.All(v => v is ConstExpr || (v.Type is not null && SignatureComparer.Default.Equals(v.Type, enumTypes[0]))))
                return enumTypes[0]!;

            if (vals.Any(v => v.Type?.ElementType == ElementType.Boolean)
                && vals.All(v => v.Type?.ElementType == ElementType.Boolean
                                 || v is CompareExpr or ConstExpr { Value: 0 or 1 }))
                return corlib.Boolean;

            return corlib.Int32;
        }

        if (vals.Any(v => v.Kind == ValueKind.I8)
            && vals.All(v => v.Kind == ValueKind.I8 || v is ConstExpr { Kind: ValueKind.I4 or ValueKind.I8 }))
            return corlib.Int64;

        if (vals.All(v => v.Kind == ValueKind.Struct && v.Type is not null)
            && vals.Select(v => v.Type!).Distinct(SignatureComparer.Default).Count() == 1)
            return vals[0].Type!;

        return null;
    }

    /// <summary>True when two types (or a type and incoming expression) can share one phi local.</summary>
    public static bool AreCompatiblePhiTypes(TypeSignature a, TypeSignature b, Expr? candidateExpr, MemoryResolver? mem)
    {
        if (SignatureComparer.Default.Equals(a, b))
            return true;
        var ka = Expr.KindOf(a);
        var kb = Expr.KindOf(b);
        if (ka == ValueKind.I4 && kb == ValueKind.I4)
            return true;
        if (ka == ValueKind.Ref && (kb == ValueKind.Ref || candidateExpr is ConstExpr { Value: 0 }))
            return true;
        if (kb == ValueKind.Ref && candidateExpr is ConstExpr { Value: 0 })
            return true;
        if (ka == ValueKind.R4 && (kb == ValueKind.R4 || candidateExpr is ConstExpr { Kind: ValueKind.I4 }))
            return true;
        if (ka == ValueKind.R8 && (kb == ValueKind.R8 || candidateExpr is ConstExpr { Kind: ValueKind.I8 }))
            return true;
        if (ka == ValueKind.I8 && kb is ValueKind.I4 or ValueKind.I8)
            return true;
        if (mem is not null && ka == ValueKind.Struct && kb is ValueKind.I4 or ValueKind.R4)
        {
            var sz = mem.ValueSize(a);
            return sz > 0 && sz <= 4;
        }
        return false;
    }

    public static CilLocalVariable ChooseUnifiedI4Local(
        IReadOnlyList<CilLocalVariable> distinctLocals,
        IEnumerable<(CilLocalVariable Local, Expr Value)> records,
        MemoryResolver? mem)
    {
        var enumLocals = distinctLocals.Where(l => mem?.IsEnum(l.VariableType) == true).ToList();
        if (enumLocals.Count == 1)
            return enumLocals[0];

        var boolLocal = distinctLocals.FirstOrDefault(l => l.VariableType.ElementType == ElementType.Boolean);
        if (boolLocal is not null
            && records.All(rec => rec.Local == boolLocal || rec.Value is ConstExpr { Value: 0 or 1 } or CompareExpr))
            return boolLocal;

        return distinctLocals.FirstOrDefault(l => l.VariableType.ElementType == ElementType.I4) ?? distinctLocals[0];
    }

    public static void EmitPhiValue(EmitContext ctx, Expr val, TypeSignature targetType)
    {
        if (targetType.ElementType == ElementType.R4 && val is ConstExpr c)
        {
            new FloatExpr(BitConverter.Int32BitsToSingle(unchecked((int)c.Value)), single: true).Emit(ctx);
            return;
        }
        if (targetType.ElementType == ElementType.R8 && val is ConstExpr c8)
        {
            new FloatExpr(BitConverter.Int64BitsToDouble(c8.Value), single: false).Emit(ctx);
            return;
        }
        Expr.EmitAs(ctx, val, targetType);
    }

    /// <summary>
    /// Computes a typed zero/null constant expression when taking the zero branch of <c>cbz</c>/<c>cbnz</c>
    /// (or <c>je</c>/<c>jne</c> against 0/null). Returns <c>null</c> when <paramref name="testedExpr"/>
    /// is not safely replaceable by a typed zero/null constant.
    /// </summary>
    public static Expr? ZeroBranchFact(Expr testedExpr, bool isZeroBranch)
    {
        if (!isZeroBranch) return null;
        return testedExpr.Kind switch
        {
            ValueKind.Ref => new ConstExpr(0, ValueKind.Ref),
            ValueKind.R4 => new FloatExpr(0f, single: true),
            ValueKind.R8 => new FloatExpr(0d, single: false),
            ValueKind.I4 => new ConstExpr(0, ValueKind.I4),
            ValueKind.I8 => new ConstExpr(0, ValueKind.I8),
            _ => null,
        };
    }
}
