using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic class-descriptor place shapes: exact vs runtime identity,
/// layout-gated init flag, and the places that must decline (type-test
/// halves, related descriptors, receiver-less vtable entries).
/// </summary>
public sealed class KlassPlaceTests
{
    // 64-bit layout offsets used by the classifier's caller.
    private const int Static64 = 0xB8;
    private const int Rgctx64 = 0xC0;
    private const int Element64 = 0x40;
    private const int VTable64 = 0x138;

    private static KlassPlace Classify(
        MarkerKind marker, bool exact, long disp, int size,
        out KlassPlaceDecline decline,
        int pointerSize = 8, int version = 31, bool hasIndex = false) =>
        MemoryResolver.ClassifyKlassPlace(marker, exact, pointerSize, version,
            Static64, Rgctx64, Element64, VTable64, disp, size, hasIndex, out decline);

    [Theory]
    [InlineData(MarkerKind.TypeInfo, true)]
    [InlineData(MarkerKind.Klass, false)]
    [InlineData(MarkerKind.Klass, true)]
    public void InitFlag_ResolvesForBothSpellings_On64BitLayout(MarkerKind marker, bool exact)
    {
        Assert.Equal(KlassPlace.InitFlag, Classify(marker, exact, 0xE0, 4, out var decline));
        Assert.Equal(KlassPlaceDecline.None, decline);
        Assert.Equal(KlassPlace.InitFlag, Classify(marker, exact, 0xE0, 1, out _));
        Assert.Equal(KlassPlace.InitFlag, Classify(marker, exact, 0xE4, 4, out _));
    }

    [Fact]
    public void InitFlag_64BitOffsetDeclinesOn32BitLayout()
    {
        // On the 32-bit layout 0xE0 lands inside the vtable, not on the flag.
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.TypeInfo, true, 0xE0, 4, out _, pointerSize: 4));
        Assert.Equal(KlassPlace.InitFlag, Classify(MarkerKind.Klass, false, 0x74, 4, out _, pointerSize: 4));
    }

    [Fact]
    public void StaticAndRgctx_RequireExactIdentity_OnModernLayout()
    {
        Assert.Equal(KlassPlace.StaticFields, Classify(MarkerKind.TypeInfo, true, Static64, 8, out _));
        Assert.Equal(KlassPlace.RgctxData, Classify(MarkerKind.TypeInfo, true, Rgctx64, 8, out _));
        Assert.Equal(KlassPlace.StaticFields, Classify(MarkerKind.Klass, true, Static64, 8, out _));
        Assert.Equal(KlassPlace.RgctxData, Classify(MarkerKind.Klass, true, Rgctx64, 8, out _));

        // A runtime descriptor may name a derived type: its static storage
        // and generic context are not the declared type's.
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, Static64, 8, out var d1));
        Assert.Equal(KlassPlaceDecline.RuntimeIdentity, d1);
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, Rgctx64, 8, out var d2));
        Assert.Equal(KlassPlaceDecline.RuntimeIdentity, d2);

        // The pre-v21 layout keeps its historical resolution.
        Assert.Equal(KlassPlace.StaticFields, Classify(MarkerKind.Klass, false, Static64, 8, out _, version: 20));
    }

    [Fact]
    public void TypeTestPlaces_DeclineForRuntimeDescriptor()
    {
        // Hierarchy array and depth byte are halves of a type test; only a
        // consumer proving the whole test may consume them.
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, 0xC8, 8, out var d1));
        Assert.Equal(KlassPlaceDecline.TypeTestPlace, d1);
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, 0x130, 1, out var d2));
        Assert.Equal(KlassPlaceDecline.TypeTestPlace, d2);
    }

    [Fact]
    public void InterfacePlaces_DeclineForRuntimeDescriptor()
    {
        // Implemented-interface / interface-offset tables and their
        // counts are halves of an interface walk, not places.
        foreach (var (disp, size) in new[] { (0xA8L, 8), (0xB0L, 8), (0x12CL, 2), (0x12EL, 2) })
        {
            Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, disp, size, out var d));
            Assert.Equal(KlassPlaceDecline.TypeTestPlace, d);
        }
        // The v107+ layout moves these fields; the old offsets are not
        // interface places there and must not be named as such.
        Assert.Equal(KlassPlace.None,
            Classify(MarkerKind.Klass, false, 0x12E, 2, out var d107, version: 107));
        Assert.Equal(KlassPlaceDecline.UnknownOffset, d107);
        // A width mismatch is not the count place either.
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, 0x12E, 4, out var dw));
        Assert.Equal(KlassPlaceDecline.UnknownOffset, dw);
    }

    [Fact]
    public void RelatedKlassAndReceiverlessVTable_Decline()
    {
        foreach (var disp in new[] { 0x48, 0x50, 0x58 })
        {
            Assert.Equal(KlassPlace.None, Classify(MarkerKind.TypeInfo, true, disp, 8, out var d));
            Assert.Equal(KlassPlaceDecline.RelatedKlass, d);
        }
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.TypeInfo, true, VTable64, 8, out var dv));
        Assert.Equal(KlassPlaceDecline.NoReceiver, dv);
        Assert.Equal(KlassPlace.VTableEntry, Classify(MarkerKind.Klass, false, VTable64 + 16, 8, out _));
        Assert.Equal(KlassPlace.VTableMethod, Classify(MarkerKind.Klass, false, VTable64 + 24, 8, out _));
    }

    [Fact]
    public void IndexedAndWidthMismatchedLoads_Decline()
    {
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.Klass, false, VTable64, 8, out var d1, hasIndex: true));
        Assert.Equal(KlassPlaceDecline.Indexed, d1);
        Assert.Equal(KlassPlace.None, Classify(MarkerKind.TypeInfo, true, Element64, 4, out var d2));
        Assert.Equal(KlassPlaceDecline.WidthMismatch, d2);
        Assert.Equal(KlassPlace.ElementClass, Classify(MarkerKind.Klass, false, Element64, 8, out _));
    }

    [Fact]
    public void ExactIdentity_OnlyFromTheSameTypeSlot()
    {
        var slot = new MarkerExpr(MarkerKind.TypeInfo, 7, "slot");
        Assert.True(MemoryResolver.HasExactKlassIdentity(slot));
        Assert.True(MemoryResolver.HasExactKlassIdentity(
            new MarkerExpr(MarkerKind.Klass, 7, "exact", slot)));
        // A descriptor from a different slot, or from an object header,
        // does not prove the declared type.
        Assert.False(MemoryResolver.HasExactKlassIdentity(
            new MarkerExpr(MarkerKind.Klass, 8, "other", slot)));
        Assert.False(MemoryResolver.HasExactKlassIdentity(
            new MarkerExpr(MarkerKind.Klass, 7, "runtime")));
    }
}
