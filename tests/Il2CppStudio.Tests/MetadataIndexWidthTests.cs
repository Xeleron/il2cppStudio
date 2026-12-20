using System.Buffers.Binary;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

public sealed class MetadataIndexWidthTests
{
    private static MetadataHeader BuildHeader(MetadataVersion version, Action<Dictionary<string, (int Offset, int Size, int Count)>> configure)
    {
        var names = MetadataHeader.SectionNames(version);
        var table = new Dictionary<string, (int Offset, int Size, int Count)>();
        foreach (var (name, _) in names)
            table[name] = (0, 0, 0);
        configure(table);

        var bytes = new byte[MetadataHeader.SizeFor(version)];
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4, 4), version.Major);
        var pos = 8;
        foreach (var (name, _) in names)
        {
            var (offset, size, count) = table[name];
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(pos), offset);
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(pos + 4), size);
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(pos + 8), count);
            pos += 12;
        }
        return MetadataHeader.Read(bytes, version);
    }

    [Theory]
    [InlineData(-1, 4)]
    [InlineData(0, 4)]
    [InlineData(1, 1)]
    [InlineData(255, 1)]
    [InlineData(256, 2)]
    [InlineData(65535, 2)]
    [InlineData(65536, 4)]
    public void GetIndexSize_ReturnsPointerWidthForNonPositiveCounts(int count, int expected) =>
        Assert.Equal(expected, SerializedIndexSizes.GetIndexSize(count));

    [Fact]
    public void DeriveIndexSizes_V108_RecoversMethodPointerThenAdjustorWidthFromStrides()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            // methods count 3 -> method width 1; spec element = method (1) + generic inst (2).
            t["methods"] = (0, 3 * 4, 3);
            t["methodSpecsOnGenericType"] = (0, 2 * 3, 2);
            // Two combined specs -> method-spec width 1.
            t["invokerIndices"] = (0, 2 * 2, 2);
            // Plain row = method spec (1) + method pointer (3) + invoker (2).
            t["genericMethodFunctionsDefinitions"] = (0, 2 * 6, 2);
            // Adjustor row = the plain row plus adjustor thunk (2).
            t["genericMethodFunctionsDefinitionsWithAdjustor"] = (0, 8, 1);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(2, sizes.GenericInstIndex);
        Assert.Equal(1, sizes.GenericMethodIndex);
        Assert.Equal(3, sizes.MethodPointerTableIndex);
        Assert.Equal(2, sizes.InvokerTableIndex);
        Assert.Equal(2, sizes.AdjustorThunkIndex);
    }

    [Fact]
    public void DeriveIndexSizes_V108_RecoversGenericInstFromGenericMethodSpecsOnType()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            t["methods"] = (0, 3 * 4, 3);
            // generic-method spec element = method (1) + one generic inst (2).
            t["genericMethodSpecsOnType"] = (0, 2 * 3, 2);
            t["invokerIndices"] = (0, 4, 2);
            // No plain generic-method table: method-pointer width stays 4; the adjustor row subtracts it.
            t["genericMethodFunctionsDefinitionsWithAdjustor"] = (0, 8, 1);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(2, sizes.GenericInstIndex);
        Assert.Equal(1, sizes.GenericMethodIndex);
        Assert.Equal(4, sizes.MethodPointerTableIndex);
        Assert.Equal(2, sizes.InvokerTableIndex);
        Assert.Equal(1, sizes.AdjustorThunkIndex);
    }

    [Fact]
    public void DeriveIndexSizes_V108_RecoversGenericInstFromFullMethodSpecsTable()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            t["methods"] = (0, 3 * 4, 3);
            // Full spec element = method (1) + class inst (3) + method inst (3).
            t["methodSpecs"] = (0, 3 * 7, 3);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(3, sizes.GenericInstIndex);
        Assert.Equal(1, sizes.GenericMethodIndex);
        Assert.Equal(4, sizes.MethodPointerTableIndex);
        Assert.Equal(4, sizes.InvokerTableIndex);
        Assert.Equal(4, sizes.AdjustorThunkIndex);
    }

    [Fact]
    public void DeriveIndexSizes_V108_AcceptsTheMaximumWidthOfEight()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            t["methods"] = (0, 3 * 4, 3);
            t["methodSpecsOnGenericType"] = (0, 9, 1); // method (1) + generic inst (8)
            t["invokerIndices"] = (0, 8, 1);
            // GenericMethodIndex = 1 (one spec row), invoker = 8, method pointer = 8.
            t["genericMethodFunctionsDefinitions"] = (0, 17, 1);
            // Plain row (1 + 8 + 8) + adjustor thunk (8).
            t["genericMethodFunctionsDefinitionsWithAdjustor"] = (0, 25, 1);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(8, sizes.GenericInstIndex);
        Assert.Equal(1, sizes.GenericMethodIndex);
        Assert.Equal(8, sizes.MethodPointerTableIndex);
        Assert.Equal(8, sizes.InvokerTableIndex);
        Assert.Equal(8, sizes.AdjustorThunkIndex);
    }

    [Fact]
    public void DeriveIndexSizes_V108_RejectsWidthsAboveEight()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            t["methods"] = (0, 3 * 4, 3);
            t["methodSpecsOnGenericType"] = (0, 10, 1); // method (1) + generic inst (9)
            t["invokerIndices"] = (0, 9, 1);
            // GenericMethodIndex = 1, invoker = 9, method pointer = 9.
            t["genericMethodFunctionsDefinitions"] = (0, 19, 1);
            // Plain row (1 + 9 + 9) + adjustor thunk (9).
            t["genericMethodFunctionsDefinitionsWithAdjustor"] = (0, 28, 1);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(4, sizes.GenericInstIndex);
        Assert.Equal(1, sizes.GenericMethodIndex);
        Assert.Equal(4, sizes.MethodPointerTableIndex);
        Assert.Equal(4, sizes.InvokerTableIndex);
        Assert.Equal(4, sizes.AdjustorThunkIndex);
    }

    [Fact]
    public void DeriveIndexSizes_V108_ZeroCountRowsUseFallbackWidths()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            t["methods"] = (0, 3 * 4, 3);
            t["methodSpecsOnGenericType"] = (0, 12, 0);
            t["genericMethodSpecsOnType"] = (0, 12, 0);
            t["methodSpecs"] = (0, 24, 0);
            t["invokerIndices"] = (0, 12, 0);
            t["genericMethodFunctionsDefinitions"] = (0, 12, 0);
            t["genericMethodFunctionsDefinitionsWithAdjustor"] = (0, 16, 0);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(4, sizes.GenericInstIndex);
        Assert.Equal(4, sizes.GenericMethodIndex);
        Assert.Equal(4, sizes.MethodPointerTableIndex);
        Assert.Equal(4, sizes.InvokerTableIndex);
        Assert.Equal(4, sizes.AdjustorThunkIndex);
    }

    [Fact]
    public void DeriveIndexSizes_V108_ClampsInvalidWidthsToPointerWidth()
    {
        var version = new MetadataVersion(108);
        var header = BuildHeader(version, t =>
        {
            t["methods"] = (0, 4, 1);
            t["methodSpecsOnGenericType"] = (0, 0, 1);
            t["invokerIndices"] = (0, 0, 1);
            t["genericMethodFunctionsDefinitions"] = (0, 0, 1);
            t["genericMethodFunctionsDefinitionsWithAdjustor"] = (0, 0, 1);
        });

        var sizes = GlobalMetadata.DeriveIndexSizes(header, version);
        Assert.Equal(4, sizes.GenericInstIndex);
        Assert.Equal(1, sizes.GenericMethodIndex);
        Assert.Equal(4, sizes.MethodPointerTableIndex);
        Assert.Equal(4, sizes.InvokerTableIndex);
        Assert.Equal(4, sizes.AdjustorThunkIndex);
    }
}
