using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

public sealed partial class MemoryResolver
{
    /// <summary>
    /// Resolves an exact class-descriptor equality compare — the inline form
    /// of a type test against a sealed type: <c>cmp [obj], T_TypeInfo</c>
    /// (or the descriptor loaded from that same type slot). Exact equality
    /// is <c>isinst T</c> only when T is sealed, so no derived instance can
    /// pass <c>is</c> while failing the descriptor compare; a non-sealed,
    /// abstract, interface, or open-generic target declines and the compare
    /// stays visible residue. The object side must be a proven managed
    /// reference carried as the descriptor marker's base; the type side
    /// must carry exact identity (a type slot, a descriptor loaded from
    /// that slot, or a spill local whose provenance proves one of those).
    /// </summary>
    internal bool TryResolveExactKlassCast(CompareExpr cond, Func<Expr, MarkerExpr?> provenance,
        out Expr obj, out TypeSignature target, out bool equal)
    {
        obj = null!;
        target = null!;
        equal = cond.Condition == Condition.Eq;
        if (cond.Condition is not (Condition.Eq or Condition.Ne)) return false;
        if (Environment.GetEnvironmentVariable("IL2CPPSTUDIO_NO_EXACT_KLASS_CAST") == "1") return false;
        var hit = TrySide(cond.Left, cond.Right) ?? TrySide(cond.Right, cond.Left);
        if (hit is null) return false;
        (obj, target) = hit.Value;
        return true;

        (Expr Obj, TypeSignature Target)? TrySide(Expr objectSide, Expr typeSide)
        {
            // Object side: descriptor loaded from the object header.
            if (objectSide is not MarkerExpr { Marker: MarkerKind.Klass, Base: { } candidate }
                || candidate is MarkerExpr or NativeExpr
                || candidate.Kind != ValueKind.Ref)
                return null;
            // Type side: exact descriptor identity for one named type.
            var marker = provenance(typeSide) ?? typeSide as MarkerExpr;
            if (marker is null || marker.Index < 0) return null;
            var exact = marker.Marker == MarkerKind.TypeInfo
                || (marker.Marker == MarkerKind.Klass && HasExactKlassIdentity(marker));
            if (!exact) return null;
            if ((uint)marker.Index >= (uint)_md.TypeDefinitions.Length) return null;
            var def = _md.TypeDefinitions[marker.Index];
            if (!IsExactKlassCastTarget(def.Flags, def.IsInterface))
            {
                ShapeCounters.Hit("exact-klass-cast-decline:not-sealed");
                return null;
            }
            var sig = TypeTestTargetSignature(marker, def);
            if (sig is null) return null;
            if (Expr.KindOf(sig) != ValueKind.Ref && !def.IsValueType) return null;
            ShapeCounters.Hit("exact-klass-cast:resolved");
            return (candidate, sig);
        }
    }

    /// <summary>
    /// Resolves the target of a proven hierarchy type test: the type
    /// side must carry exact descriptor identity for one named class.
    /// An interface target declines — the hierarchy walk does not test
    /// interface implementation — as does a value type, whose boxed
    /// test is the exact descriptor compare, not a hierarchy walk.
    /// </summary>
    internal bool TryResolveHierarchyTypeTestTarget(Expr typeSide,
        Func<Expr, MarkerExpr?> provenance, out TypeSignature target)
    {
        target = null!;
        var marker = provenance(typeSide) ?? typeSide as MarkerExpr;
        if (marker is null || marker.Index < 0) return false;
        var exact = marker.Marker == MarkerKind.TypeInfo
            || (marker.Marker == MarkerKind.Klass && HasExactKlassIdentity(marker));
        if (!exact)
        {
            ShapeCounters.Hit("hierarchy-type-test-decline:target-identity");
            return false;
        }
        if ((uint)marker.Index >= (uint)_md.TypeDefinitions.Length) return false;
        var def = _md.TypeDefinitions[marker.Index];
        if (def.IsInterface || def.IsValueType)
        {
            ShapeCounters.Hit(
                $"hierarchy-type-test-decline:target-{(def.IsInterface ? "interface" : "value-type")}");
            return false;
        }
        var sig = TypeTestTargetSignature(marker, def);
        if (sig is null || Expr.KindOf(sig) != ValueKind.Ref)
        {
            ShapeCounters.Hit("hierarchy-type-test-decline:target-signature");
            return false;
        }
        target = sig;
        return true;
    }

    /// <summary>
    /// Signature naming exactly the descriptor's type, or null. An open
    /// generic definition's descriptor is one specific instantiation;
    /// naming the definition would fabricate the type arguments, so
    /// only a resolved instantiation may proceed.
    /// </summary>
    private TypeSignature? TypeTestTargetSignature(
        MarkerExpr marker, Metadata.Il2CppTypeDefinition def)
    {
        var sig = marker.ResolvedType
            ?? (def.GenericContainerIndex < 0
                ? marker.Usage is { Kind: MetadataUsageKind.TypeInfo } usage
                    ? _stubs.ToSig(_module, usage.Index)
                    : _stubs.TypeRefFor(_module, marker.Index)?.ToTypeSignature(false)
                : null);
        return sig is null or GenericParameterSignature ? null : sig;
    }

    /// <summary>
    /// Exact descriptor equality equals <c>isinst</c> only for a sealed,
    /// non-abstract, non-interface target: no derived instance exists that
    /// would pass <c>is</c> while failing the descriptor compare.
    /// </summary>
    internal static bool IsExactKlassCastTarget(uint typeFlags, bool isInterface)
    {
        const uint abstractFlag = 0x80;   // TypeAttributes.Abstract
        const uint sealedFlag = 0x100;    // TypeAttributes.Sealed
        return (typeFlags & sealedFlag) != 0 && (typeFlags & abstractFlag) == 0 && !isInterface;
    }

    /// <summary>True when two expressions provably denote the same value (same local/argument or identical node).</summary>
    internal static bool SameCastValue(Expr a, Expr b)
    {
        while (a is ConvExpr ca) a = ca.Operand;
        while (b is ConvExpr cb) b = cb.Operand;
        return ReferenceEquals(a, b)
            || (a is LocalExpr la && b is LocalExpr lb && la.Local == lb.Local)
            || (a is ArgExpr aa && b is ArgExpr ab && aa.Parameter == ab.Parameter);
    }
}
