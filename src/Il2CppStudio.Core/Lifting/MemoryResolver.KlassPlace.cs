using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting;

/// <summary>A proven field ("place") of a runtime class descriptor.</summary>
internal enum KlassPlace
{
    None,
    InitFlag,
    StaticFields,
    RgctxData,
    ElementClass,
    VTableEntry,
    VTableMethod,
}

/// <summary>Why a descriptor load was not resolved to a place.</summary>
internal enum KlassPlaceDecline
{
    None,
    Indexed,
    RuntimeIdentity,
    TypeTestPlace,
    RelatedKlass,
    NoReceiver,
    WidthMismatch,
    UnknownOffset,
}

public sealed partial class MemoryResolver
{
    /// <summary>
    /// Semantic place resolution for class-descriptor values. Two marker
    /// spellings denote the same runtime value — a metadata type slot
    /// (<see cref="MarkerKind.TypeInfo"/>, exact type identity) and the
    /// descriptor loaded from an object header (<see cref="MarkerKind.Klass"/>,
    /// runtime identity, exact only when its base is the type slot itself) —
    /// so offset meaning is decided in one table instead of per spelling.
    /// Places whose value depends on the exact type (static fields, generic
    /// context) resolve only under exact identity; a runtime descriptor of a
    /// possibly derived type declines rather than naming the declared type's
    /// storage. Hierarchy/depth places are never resolved here: they are
    /// halves of a type test, and only a consumer proving the whole test may
    /// consume them — resolving one half to a marker would let a compare
    /// fold the test branch away. Related-descriptor places (parent, cast
    /// target, declaring type) likewise decline: their identity is not the
    /// marker's type, and a compare against them is a type test, not
    /// runtime-state boilerplate.
    /// </summary>
    internal static KlassPlace ClassifyKlassPlace(
        MarkerKind marker, bool exactIdentity, int pointerSize, int versionMajor,
        int staticFieldsOffset, int rgctxDataOffset, int elementClassOffset, int vtableOffset,
        long disp, int size, bool hasIndex, out KlassPlaceDecline decline)
    {
        decline = KlassPlaceDecline.None;
        if (marker is not (MarkerKind.TypeInfo or MarkerKind.Klass))
        {
            decline = KlassPlaceDecline.UnknownOffset;
            return KlassPlace.None;
        }
        if (hasIndex)
        {
            decline = KlassPlaceDecline.Indexed;
            return KlassPlace.None;
        }

        if (disp == staticFieldsOffset)
        {
            if (exactIdentity || versionMajor < 21) return KlassPlace.StaticFields;
            decline = KlassPlaceDecline.RuntimeIdentity;
            return KlassPlace.None;
        }
        // Class-initialization flag: the 32-bit layout carries the finished
        // flag at 0x74 (started at 0x70); the 64-bit layout at 0xE0, with
        // 0xE4/0xE8/0xEC in layout variants that insert a field before it.
        // The flag's meaning does not depend on exact identity — a guard on
        // the runtime descriptor is the same boilerplate — so both spellings
        // resolve. A byte read of the descriptor is only trusted for the
        // exact spelling, where the historical range applies; on a runtime
        // descriptor a byte at those offsets may be hierarchy depth or flag
        // bits feeding a type test.
        if (size == 4 && (disp is 0x70 or 0x74 or 0xE4 or 0xE8 or 0xEC
                || pointerSize == 8 && disp == 0xE0))
            return KlassPlace.InitFlag;
        if (size == 1 && pointerSize == 8 && disp == 0xE0)
            return KlassPlace.InitFlag;
        if (marker == MarkerKind.TypeInfo && size == 1 && disp >= 0x70 && disp <= 0x180)
            return KlassPlace.InitFlag;

        if (disp == rgctxDataOffset)
        {
            if (size != pointerSize)
            {
                decline = KlassPlaceDecline.WidthMismatch;
                return KlassPlace.None;
            }
            if (exactIdentity || versionMajor < 21) return KlassPlace.RgctxData;
            decline = KlassPlaceDecline.RuntimeIdentity;
            return KlassPlace.None;
        }
        if (disp == elementClassOffset)
        {
            if (size == pointerSize) return KlassPlace.ElementClass;
            decline = KlassPlaceDecline.WidthMismatch;
            return KlassPlace.None;
        }
        if (size == pointerSize && disp >= vtableOffset)
        {
            // A vtable entry is only a dispatch proof together with the
            // receiver object it was loaded through; an exact type slot
            // carries no receiver, so its entry load declines.
            if (marker != MarkerKind.Klass)
            {
                decline = KlassPlaceDecline.NoReceiver;
                return KlassPlace.None;
            }
            var slotOffset = disp - vtableOffset;
            if (slotOffset % (pointerSize * 2) == 0) return KlassPlace.VTableEntry;
            if (slotOffset % (pointerSize * 2) == pointerSize) return KlassPlace.VTableMethod;
        }

        // 64-bit type-test places: hierarchy array and its depth byte.
        if (pointerSize == 8 && ((disp == 0xC8 && size == 8) || (disp == 0x130 && size == 1)))
        {
            decline = KlassPlaceDecline.TypeTestPlace;
            return KlassPlace.None;
        }
        // 64-bit pre-v107 interface places: implemented-interface and
        // interface-offset tables with their counts. Halves of an
        // interface type test or dispatch walk; only a consumer
        // proving the whole walk may consume them.
        if (pointerSize == 8 && versionMajor < 107
            && ((disp is 0xA8 or 0xB0 && size == 8)
                || (disp is 0x12C or 0x12E && size == 2)))
        {
            decline = KlassPlaceDecline.TypeTestPlace;
            return KlassPlace.None;
        }
        // 64-bit related-descriptor places: cast target, declaring type, parent.
        if (pointerSize == 8 && size == 8 && disp is 0x48 or 0x50 or 0x58)
        {
            decline = KlassPlaceDecline.RelatedKlass;
            return KlassPlace.None;
        }
        decline = KlassPlaceDecline.UnknownOffset;
        return KlassPlace.None;
    }

    /// <summary>
    /// True when the marker's descriptor identity is exact: a type slot, or a
    /// descriptor loaded from that same type slot. A descriptor loaded from
    /// an object header names the runtime type, which may be derived from
    /// the marker's declared type index.
    /// </summary>
    internal static bool HasExactKlassIdentity(MarkerExpr marker) => marker.Marker switch
    {
        MarkerKind.TypeInfo => true,
        MarkerKind.Klass => marker.Base is MarkerExpr { Marker: MarkerKind.TypeInfo } slot
            && slot.Index == marker.Index,
        _ => false,
    };

    /// <summary>
    /// Resolves a load through a class-descriptor marker to its proven place,
    /// or null with a counted decline reason. Identity travels with the
    /// marker value itself (copies and provenance-proven joins keep the
    /// marker; a join of disagreeing markers is a union and never reaches
    /// here as one marker), so no separate reaching-definition proof is
    /// needed — and none is invented when the marker is absent.
    /// </summary>
    private Expr? TryLoadKlassPlace(MarkerExpr m, Expr? index, long disp, int size)
    {
        var exact = HasExactKlassIdentity(m);
        var place = ClassifyKlassPlace(m.Marker, exact, _ptr, _md.Version.Major,
            StaticFieldsOffset, RgctxDataOffset, ElementClassOffset, VTableOffset,
            disp, size, index is not null, out var decline);
        if (place == KlassPlace.None)
        {
            ShapeCounters.Hit(
                $"klass-place-decline:{decline}:{m.Marker}:disp{(disp is >= 0 and <= 0x400 ? disp.ToString("X") : "other")}:size{size}"
                + $":exact{(exact ? "yes" : "no")}");
            return null;
        }
        ShapeCounters.Hit($"klass-place:{place}:{m.Marker}:exact{(exact ? "yes" : "no")}");
        var name = _names.TypeDefName(m.Index, true);
        return place switch
        {
            KlassPlace.InitFlag => new MarkerExpr(MarkerKind.InitFlag, m.Index, $"{name}.initialized", m, m.Usage),
            KlassPlace.StaticFields => m.Marker == MarkerKind.TypeInfo
                ? new MarkerExpr(MarkerKind.StaticFields, m.Index,
                    $"{name}.static_fields", usage: m.Usage)
                    { ResolvedType = m.ResolvedType, Origin = m.Origin }
                : new MarkerExpr(MarkerKind.StaticFields, m.Index,
                    $"{name}.static_fields", usage: m.Usage),
            KlassPlace.RgctxData => new MarkerExpr(MarkerKind.RgctxData, m.Index,
                $"{name}.rgctx_data", usage: m.Usage)
                { Origin = m.Origin ?? (m.Marker == MarkerKind.MethodInfo ? m : null) },
            KlassPlace.ElementClass => m.Marker == MarkerKind.TypeInfo
                ? new MarkerExpr(MarkerKind.ElementClass, m.Index, $"{name}.element_class", m, m.Usage)
                : new MarkerExpr(MarkerKind.ElementClass, m.Index, $"{m.Describe()}.element_class", m.Base),
            KlassPlace.VTableEntry => new MarkerExpr(MarkerKind.VTableEntry,
                (int)((disp - VTableOffset) / VTableEntrySize),
                $"vtable[{(disp - VTableOffset) / VTableEntrySize}]",
                m.Base,
                new MetadataUsage(0, MetadataUsageKind.TypeInfo, m.Index)),
            KlassPlace.VTableMethod => new MarkerExpr(MarkerKind.MethodInfo,
                (int)((disp - VTableOffset) / VTableEntrySize),
                $"vtable[{(disp - VTableOffset) / VTableEntrySize}].method",
                m.Base),
            _ => null,
        };
    }
}
