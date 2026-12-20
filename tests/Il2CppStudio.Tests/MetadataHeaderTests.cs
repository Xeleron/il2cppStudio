using System.Buffers.Binary;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

public sealed class MetadataHeaderTests
{
    private static readonly string[] V108Tail =
    [
        "methodSpecsOnGenericType",
        "genericMethodSpecsOnType",
        "methodSpecs",
        "genericMethodFunctionsDefinitions",
        "genericMethodFunctionsDefinitionsWithAdjustor",
        "invokerIndices",
        "rgctxRanges",
        "rgctxValues",
        "staticConstructorTypeIndices",
    ];

    private static readonly string[] V112Tail =
    [
        "generatedMethodTypeInfos",
        "generatedMethodTokens",
    ];

    [Fact]
    public void SectionNames_V108_HasEmbeddedGenericsAndRgctxTail()
    {
        var names = MetadataHeader.SectionNames(new MetadataVersion(108)).Select(s => s.Name).ToList();

        Assert.Equal(V108Tail, names.TakeLast(V108Tail.Length));
        Assert.DoesNotContain("methodSigs", names);
        Assert.DoesNotContain("typeExplicitSizes", names);
        Assert.DoesNotContain("generatedMethodTypeInfos", names);
        Assert.Equal(names.Count, names.Distinct(StringComparer.Ordinal).Count());
    }

    [Fact]
    public void SectionNames_V112_AddsMethodSigsAndGeneratedMethodTail()
    {
        var names = MetadataHeader.SectionNames(new MetadataVersion(112)).Select(s => s.Name).ToList();

        var methods = names.IndexOf("methods");
        Assert.True(methods > 0);
        Assert.Equal("methodSigs", names[methods - 1]);
        var images = names.IndexOf("images");
        Assert.True(images > 0);
        Assert.Equal("typeExplicitSizes", names[images - 1]);

        var expectedTail = V108Tail.Concat(V112Tail).ToArray();
        Assert.Equal(expectedTail, names.TakeLast(expectedTail.Length));
        Assert.Equal(names.Count, names.Distinct(StringComparer.Ordinal).Count());
    }

    [Theory]
    [InlineData(108, 9)]
    [InlineData(112, 11)]
    public void Read_V108AndV112_RoundTripsSectionEntriesAndCounts(int major, int tailLength)
    {
        var version = new MetadataVersion(major);
        var names = MetadataHeader.SectionNames(version).Select(s => s.Name).ToList();
        var sections = new Dictionary<string, (int Offset, int Size, int Count)>(StringComparer.Ordinal);
        foreach (var name in names)
            sections[name] = (0, 0, 0);
        sections["invokerIndices"] = (0x40, 12, 3);
        sections["rgctxRanges"] = (0x100, 0x20, 4);
        sections["rgctxValues"] = (0x120, 0x40, 8);
        if (major >= 112)
            sections["generatedMethodTokens"] = (0x180, 24, 6);

        var bytes = new byte[MetadataHeader.SizeFor(version)];
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4, 4), major);
        var pos = 8;
        foreach (var name in names)
        {
            var (offset, size, count) = sections[name];
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(pos), offset);
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(pos + 4), size);
            BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(pos + 8), count);
            pos += 12;
        }

        var header = MetadataHeader.Read(bytes, version);

        Assert.Equal(MetadataHeader.ExpectedSanity, header.Sanity);
        Assert.Equal(major, header.RawVersion);
        Assert.Equal(version, header.Version);
        Assert.Equal(MetadataHeader.SizeFor(version), header.HeaderSize);
        Assert.Equal(names.Count, header.Sections.Count);
        Assert.Equal(names.TakeLast(tailLength), header.Sections.TakeLast(tailLength).Select(s => s.Name));
        Assert.Equal(names, header.Sections.Select(s => s.Name));
        Assert.True(header.TryGet("rgctxRanges", out var ranges));
        Assert.Equal(0x100, ranges.Offset);
        Assert.Equal(0x20, ranges.Size);
        Assert.Equal(4, ranges.Count);
        Assert.Equal(0x120, ranges.End);
        Assert.Equal(8, header["rgctxValues"].Count);
        Assert.Equal(3, header["invokerIndices"].Count);
        if (major >= 112)
            Assert.Equal(6, header["generatedMethodTokens"].Count);
    }

    [Fact]
    public void Read_TruncatedHeaderThrowsDataBoundsException()
    {
        var version = new MetadataVersion(108);
        var truncated = new byte[MetadataHeader.SizeFor(version) - 4];

        Assert.Throws<DataBoundsException>(() => MetadataHeader.Read(truncated, version));
    }
}
