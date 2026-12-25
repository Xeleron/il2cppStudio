using AsmResolver.DotNet.Signatures;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Typed provenance carried by a value through stack slots, phi joins and home
/// slots (the SSA provenance layer): what the value is proven to be, independent
/// of the expression that produced it on any one path. Merge rule at every join
/// is per-arm: agreeing arms collapse to the agreed provenance; disagreeing but
/// individually proven arms are kept as a <see cref="ProvenanceKind.Union"/> so a
/// consumer that can answer for every arm (reference-or-null, common reference
/// type) still succeeds, while a consumer needing one identity (a marker)
/// declines. An unproven arm poisons the join to <see cref="Unknown"/>: the
/// value may be anything on that path, and no per-arm record can change that.
/// A marker provenance keeps the marker expression itself so consumers
/// (type-object recovery, klass/static-fields loads, vtable dispatch) can use
/// the proven identity even when the value travelled through a long-typed
/// spill local.
/// </summary>
internal sealed record ValueProvenance(
    ProvenanceKind Kind,
    MarkerExpr? Marker = null,
    TypeSignature? Type = null,
    ValueKind Scalar = ValueKind.Void,
    IReadOnlyList<ValueProvenance>? Arms = null)
{
    public static readonly ValueProvenance Unknown = new(ProvenanceKind.Unknown);

    public bool IsUnknown => Kind == ProvenanceKind.Unknown;

    /// <summary>The proven arms: this provenance itself, or every union arm.</summary>
    public IReadOnlyList<ValueProvenance> ProvenArms =>
        Kind == ProvenanceKind.Union && Arms is { Count: > 0 } ? Arms : [this];

    /// <summary>Every arm is a proven reference or null (never a scalar/marker/unknown).</summary>
    public bool IsRefLike => !IsUnknown
        && ProvenArms.All(a => a.Kind is ProvenanceKind.RefType or ProvenanceKind.Null);

    /// <summary>
    /// The reference type proven for every arm: the single agreed type, object
    /// when arms disagree, or null when some arm is not reference-like.
    /// </summary>
    public TypeSignature? CommonRefType
    {
        get
        {
            if (!IsRefLike) return null;
            TypeSignature? common = null;
            foreach (var arm in ProvenArms)
            {
                if (arm.Kind == ProvenanceKind.Null) continue;
                if (arm.Type is null) return null;
                if (common is null) common = arm.Type;
                else if (!SignatureComparer.Default.Equals(common, arm.Type))
                    return common.FullName == "System.Object" ? common
                        : arm.Type.FullName == "System.Object" ? arm.Type
                        : null;
            }
            return common;
        }
    }

    /// <summary>Provenance of an expression; locals resolve through the tracker's recorded provenance.</summary>
    public static ValueProvenance Of(Expr? expr, RegisterTracker? tracker = null) => expr switch
    {
        null => Unknown,
        MarkerExpr marker => new(ProvenanceKind.Marker, Marker: marker),
        LocalExpr local => tracker?.GetLocalProvenance(local.Local) is { IsUnknown: false } recorded
            ? recorded
            : local.Type is { } lt && Expr.KindOf(lt) == ValueKind.Ref
                ? new(ProvenanceKind.RefType, Type: lt)
                : new(ProvenanceKind.Scalar, Scalar: local.Kind),
        ConstExpr { Value: 0 } => new(ProvenanceKind.Null),
        { Kind: ValueKind.Ref, Type: { } type } => new(ProvenanceKind.RefType, Type: type),
        { Kind: ValueKind.Ref } => new(ProvenanceKind.RefType),
        { Kind: ValueKind.I4 or ValueKind.I8 or ValueKind.R4 or ValueKind.R8 } e =>
            new(ProvenanceKind.Scalar, Scalar: e.Kind),
        _ => Unknown,
    };

    /// <summary>
    /// Per-arm join merge: agree = keep; disagreeing proven arms = union;
    /// an unproven arm = <see cref="Unknown"/>. Null joins with a reference
    /// type and with a scalar (zero is a proven scalar value); a reference
    /// type joins with <see cref="object"/> to object; scalar kinds must
    /// match exactly to collapse (an I4/I8 mix is a width change, kept as
    /// a union rather than guessed).
    /// </summary>
    public static ValueProvenance Merge(ValueProvenance a, ValueProvenance b)
    {
        var merged = MergeCore(a, b);
        if (merged.IsUnknown && !a.IsUnknown && !b.IsUnknown)
            ShapeCounters.Hit($"phi-merge-decline:{a.Kind}/{b.Kind}"
                + (a.Kind == ProvenanceKind.Marker && b.Kind == ProvenanceKind.Marker
                    ? $":{a.Marker!.Marker}/{b.Marker!.Marker}" : "")
                + (a.Kind == ProvenanceKind.Scalar && b.Kind == ProvenanceKind.Scalar
                    ? $":{a.Scalar}/{b.Scalar}" : ""));
        else if (merged.IsUnknown && (a.IsUnknown ^ b.IsUnknown))
            ShapeCounters.Hit($"phi-merge-poisoned:{a.Kind}/{b.Kind}");
        else if (merged.Kind == ProvenanceKind.Union)
            ShapeCounters.Hit($"phi-merge-union:{a.Kind}/{b.Kind}");
        return merged;
    }

    private const int MaxUnionArms = 8;

    private static ValueProvenance MergeCore(ValueProvenance a, ValueProvenance b)
    {
        if (a.IsUnknown || b.IsUnknown) return Unknown;
        var arms = new List<ValueProvenance>();
        foreach (var arm in a.ProvenArms.Concat(b.ProvenArms))
            if (!arms.Any(existing => SameArm(existing, arm)))
                arms.Add(arm);
        if (arms.Count == 1) return arms[0];
        // Collapse rules that are proven for every arm at once.
        if (arms.All(x => x.Kind is ProvenanceKind.RefType or ProvenanceKind.Null))
        {
            var merged = arms.Where(x => x.Kind == ProvenanceKind.RefType)
                .Aggregate((ValueProvenance?)null,
                    (acc, next) => acc is null ? next : MergeRefTypes(acc, next));
            // Differing reference types keep their per-arm types in a union;
            // only an agreed type (or object) collapses to one provenance.
            if (merged is not null && merged.Type is not null
                    && arms.All(x => x.Kind == ProvenanceKind.Null || x.Type is null
                        || SignatureComparer.Default.Equals(x.Type, merged.Type)
                        || merged.Type.FullName == "System.Object"
                           && arms.Any(y => y.Type?.FullName == "System.Object")))
                return merged;
            return UnionOf(arms);
        }
        if (arms.All(x => x.Kind is ProvenanceKind.Scalar or ProvenanceKind.Null))
        {
            var scalars = arms.Where(x => x.Kind == ProvenanceKind.Scalar).ToList();
            if (scalars.All(x => x.Scalar == scalars[0].Scalar)) return scalars[0];
            return UnionOf(arms);
        }
        if (arms.All(x => x.Kind == ProvenanceKind.Marker)
            && arms.All(x => MarkerIdentityEquals(x.Marker!, arms[0].Marker!)))
            return arms[0];
        return UnionOf(arms);
    }

    private static ValueProvenance UnionOf(List<ValueProvenance> arms) =>
        arms.Count > MaxUnionArms
            ? Unknown
            : new ValueProvenance(ProvenanceKind.Union, Arms: arms);

    private static bool SameArm(ValueProvenance a, ValueProvenance b) =>
        a.Kind == b.Kind && a.Scalar == b.Scalar
        && (a.Type is null && b.Type is null
            || a.Type is not null && b.Type is not null
               && SignatureComparer.Default.Equals(a.Type, b.Type))
        && (a.Marker is null && b.Marker is null
            || a.Marker is not null && b.Marker is not null
               && MarkerIdentityEquals(a.Marker, b.Marker));

    private static ValueProvenance MergeRefTypes(ValueProvenance a, ValueProvenance b)
    {
        if (a.Type is null) return b;
        if (b.Type is null) return a;
        if (SignatureComparer.Default.Equals(a.Type, b.Type)) return a;
        // Differing reference types: only the object top type is proven for both.
        return a.Type.FullName == "System.Object" ? a
            : b.Type.FullName == "System.Object" ? b
            : new ValueProvenance(ProvenanceKind.RefType);
    }

    /// <summary>Same runtime-descriptor identity: kind, index and usage must agree.</summary>
    internal static bool MarkerIdentityEquals(MarkerExpr a, MarkerExpr b) =>
        a.Marker == b.Marker && a.Index == b.Index && a.Usage == b.Usage
        // The base must agree too: a klass marker loaded from two different
        // receivers is two different runtime descriptors, however equal the
        // static type index looks.
        && (a.Base is null && b.Base is null
            || a.Base is not null && b.Base is not null
               && RegisterTracker.AreStructurallyEqual(a.Base, b.Base));
}

internal enum ProvenanceKind
{
    Unknown,
    Marker,
    RefType,
    Scalar,
    Null,
    Union,
}
