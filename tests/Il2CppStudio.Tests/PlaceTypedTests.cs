using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic place-typed primitive load/store selection: overlapping fields
/// separated by access kind/width, packed scalar tiling, accesses inside a
/// primitive field, and the ambiguous layouts that must decline.
/// </summary>
public sealed class PlaceTypedTests
{
    private static PlaceSelection Select(
        PlaceCandidate[] fields, long disp, int size, ValueKind? kind, out int chosen) =>
        MemoryResolver.SelectPlace(fields, disp, size, kind, pointerSize: 8, out chosen);

    [Fact]
    public void OverlappingReferenceAndPrimitive_PrimitiveAccessChoosesPrimitive()
    {
        // Union place: a reference and an int share offset 0x10.
        PlaceCandidate[] fields = [new(0x10, 8, ValueKind.Ref), new(0x10, 4, ValueKind.I4)];
        Assert.Equal(PlaceSelection.ExactKindMatch, Select(fields, 0x10, 4, null, out var chosen));
        Assert.Equal(1, chosen);
        Assert.Equal(PlaceSelection.ExactKindMatch, Select(fields, 0x10, 4, ValueKind.I4, out chosen));
        Assert.Equal(1, chosen);
    }

    [Fact]
    public void OverlappingPrimitiveAndReference_ReferenceStoreChoosesReference()
    {
        PlaceCandidate[] fields = [new(0x10, 8, ValueKind.I8), new(0x10, 8, ValueKind.Ref)];
        Assert.Equal(PlaceSelection.ExactKindMatch, Select(fields, 0x10, 8, ValueKind.Ref, out var chosen));
        Assert.Equal(1, chosen);
    }

    [Fact]
    public void OverlappingFloatAndInt_FloatAccessChoosesFloat()
    {
        PlaceCandidate[] fields = [new(0x10, 4, ValueKind.I4), new(0x10, 4, ValueKind.R4)];
        // The plain first-field pick is already primitive; a float access
        // against an int-first union is separated by kind alone only when
        // the first pick cannot carry it, so this stays with the caller.
        Assert.Equal(PlaceSelection.None, Select(fields, 0x10, 4, ValueKind.R4, out _));

        PlaceCandidate[] refFirst = [new(0x10, 8, ValueKind.Ref), new(0x10, 4, ValueKind.R4)];
        Assert.Equal(PlaceSelection.ExactKindMatch, Select(refFirst, 0x10, 4, ValueKind.R4, out var chosen));
        Assert.Equal(1, chosen);
    }

    [Fact]
    public void AmbiguousOverlap_Declines()
    {
        // Two primitive fields share the offset and the access cannot
        // separate them; a reference first pick must not be guessed either.
        PlaceCandidate[] fields =
            [new(0x10, 8, ValueKind.Ref), new(0x10, 4, ValueKind.I4), new(0x10, 4, ValueKind.R4)];
        Assert.Equal(PlaceSelection.Ambiguous, Select(fields, 0x10, 4, null, out _));
        // No primitive candidate at all for a primitive access.
        PlaceCandidate[] refOnly = [new(0x10, 8, ValueKind.Ref), new(0x10, 8, ValueKind.Struct)];
        Assert.Equal(PlaceSelection.Ambiguous, Select(refOnly, 0x10, 4, ValueKind.I4, out _));
    }

    [Fact]
    public void PackedScalarFields_TileWideAccess()
    {
        PlaceCandidate[] fields = [new(0x10, 4, ValueKind.I4), new(0x14, 4, ValueKind.R4)];
        Assert.Equal(PlaceSelection.PackedFields, Select(fields, 0x10, 8, null, out _));
        // Enum/bool/char lanes carry I4 kind with their native widths.
        PlaceCandidate[] narrow = [new(0x10, 1, ValueKind.I4), new(0x11, 1, ValueKind.I4),
            new(0x12, 2, ValueKind.I4)];
        Assert.Equal(PlaceSelection.PackedFields, Select(narrow, 0x10, 4, ValueKind.I4, out _));
    }

    [Fact]
    public void PackedTiling_DeclinesGapOverlapStraddleAndReferenceLane()
    {
        PlaceCandidate[] gap = [new(0x10, 4, ValueKind.I4), new(0x18, 4, ValueKind.I4)];
        Assert.Equal(PlaceSelection.None, Select(gap, 0x10, 8, null, out _));
        PlaceCandidate[] overlap = [new(0x10, 4, ValueKind.I4), new(0x12, 2, ValueKind.I4),
            new(0x14, 4, ValueKind.I4)];
        Assert.Equal(PlaceSelection.None, Select(overlap, 0x10, 8, null, out _));
        PlaceCandidate[] straddle = [new(0x0C, 8, ValueKind.I8), new(0x14, 4, ValueKind.I4)];
        Assert.Equal(PlaceSelection.None, Select(straddle, 0x10, 8, null, out _));
        PlaceCandidate[] refLane = [new(0x10, 8, ValueKind.Ref)];
        Assert.Equal(PlaceSelection.None, Select(refLane, 0x10, 8, ValueKind.I8, out _));
        // A single exact field of the access width is the plain case.
        PlaceCandidate[] exact = [new(0x10, 8, ValueKind.I8), new(0x18, 4, ValueKind.I4)];
        Assert.Equal(PlaceSelection.None, Select(exact, 0x10, 8, null, out _));
    }

    [Fact]
    public void InsidePrimitiveField_LoadAndStoreShapes()
    {
        PlaceCandidate[] fields = [new(0x10, 8, ValueKind.I8), new(0x18, 4, ValueKind.I4)];
        Assert.Equal(PlaceSelection.InsidePrimitive, Select(fields, 0x14, 4, null, out var chosen));
        Assert.Equal(0, chosen);
        Assert.Equal(PlaceSelection.InsidePrimitive, Select(fields, 0x11, 1, ValueKind.I4, out chosen));
        Assert.Equal(0, chosen);
        // Crossing the field end is not inside anything.
        Assert.Equal(PlaceSelection.None, Select(fields, 0x16, 4, null, out _));
        // A float field's interior bytes are not an integer place.
        PlaceCandidate[] floatField = [new(0x10, 8, ValueKind.R8)];
        Assert.Equal(PlaceSelection.None, Select(floatField, 0x14, 4, null, out _));
    }

    [Fact]
    public void PlainExactField_KeepsExistingResolution()
    {
        PlaceCandidate[] fields = [new(0x10, 4, ValueKind.I4), new(0x14, 4, ValueKind.R4)];
        Assert.Equal(PlaceSelection.None, Select(fields, 0x10, 4, null, out _));
        Assert.Equal(PlaceSelection.None, Select(fields, 0x14, 4, ValueKind.R4, out _));
        // Reference access to a reference field needs no override.
        PlaceCandidate[] refField = [new(0x10, 8, ValueKind.Ref)];
        Assert.Equal(PlaceSelection.None, Select(refField, 0x10, 8, ValueKind.Ref, out _));
        // Widths outside the primitive set decline.
        Assert.Equal(PlaceSelection.None, Select(fields, 0x10, 16, null, out _));
    }
}
