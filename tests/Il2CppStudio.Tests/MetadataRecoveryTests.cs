using System.Buffers.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class MetadataRecoveryTests
{
    private static byte[] LoadBaselineMetadataBytes(out GlobalMetadata baseline)
    {
        var raw = SyntheticWorkspaceFixture.MetadataBytes(new MetadataVersion(31));
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        baseline = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", raw), sink);
        Assert.Equal(31, baseline.Version.Major);
        Assert.Equal(2, baseline.Images.Length);
        Assert.Equal(2, baseline.TypeDefinitions.Length);
        Assert.Equal(2, baseline.Methods.Length);
        Assert.False(sink.HasErrors);
        return raw;
    }

    private static byte[] XorBytes(byte[] raw, byte[] key)
    {
        var copy = new byte[raw.Length];
        for (var i = 0; i < raw.Length; i++)
            copy[i] = (byte)(raw[i] ^ key[i % key.Length]);
        return copy;
    }

    [Theory]
    [InlineData(new byte[] { 0x5A })]
    [InlineData(new byte[] { 0xA5, 0x3C })]
    [InlineData(new byte[] { 0xDE, 0xAD, 0xBE, 0xEF })]
    [InlineData(new byte[] { 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88 })]
    [InlineData(new byte[] { 0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF, 0x10, 0x32, 0x54, 0x76, 0x98, 0xBA, 0xDC, 0xFE })]
    public void AutoRecovers_RepeatingXorEncryptedMetadata(byte[] key)
    {
        var raw = LoadBaselineMetadataBytes(out var baseline);
        using var _ = baseline;
        var encrypted = XorBytes(raw, key);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());

        using var recovered = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", encrypted), sink);

        Assert.NotNull(recovered.Recovery);
        Assert.False(recovered.Recovery!.CustomMagicAccepted);
        Assert.Equal(key, recovered.Recovery.XorKeyApplied);
        Assert.Equal(baseline.Version, recovered.Version);
        Assert.Equal(baseline.Images.Length, recovered.Images.Length);
        Assert.Equal(baseline.TypeDefinitions.Length, recovered.TypeDefinitions.Length);
        Assert.Equal(baseline.Methods.Length, recovered.Methods.Length);
        Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataDecrypted);
        Assert.False(sink.HasErrors);
    }

    [Fact]
    public void Accepts_CustomShiftedMagic_WhenLayoutValidates()
    {
        var raw = LoadBaselineMetadataBytes(out var baseline);
        using var _ = baseline;
        var altered = (byte[])raw.Clone();
        BinaryPrimitives.WriteUInt32LittleEndian(altered, 0x12345678u);

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var recovered = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", altered), sink);

        Assert.NotNull(recovered.Recovery);
        Assert.True(recovered.Recovery!.CustomMagicAccepted);
        Assert.Equal(0x12345678u, recovered.Recovery.OriginalSanity);
        Assert.Equal(baseline.Version, recovered.Version);
        Assert.Equal(baseline.Methods.Length, recovered.Methods.Length);
        Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataCustomMagic);
        Assert.False(sink.HasErrors);
    }

    [Fact]
    public void ExplicitXorKey_LoadsArbitrary7ByteKey()
    {
        Assert.True(MetadataDecryptor.TryParseHexKey("0x1337-C0FF-EE42-AB", out var parsedKey, out var err));
        Assert.Null(err);
        Assert.Equal(new byte[] { 0x13, 0x37, 0xC0, 0xFF, 0xEE, 0x42, 0xAB }, parsedKey);

        var raw = LoadBaselineMetadataBytes(out var baseline);
        using var _ = baseline;
        var encrypted = XorBytes(raw, parsedKey);

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var recovered = GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", encrypted), sink, parsedKey);

        Assert.NotNull(recovered.Recovery);
        Assert.Equal(parsedKey, recovered.Recovery!.XorKeyApplied);
        Assert.Equal(baseline.TypeDefinitions.Length, recovered.TypeDefinitions.Length);
        Assert.Equal(baseline.Methods.Length, recovered.Methods.Length);
        Assert.Contains(sink.Snapshot(), d => d.Code == DiagnosticCodes.MetadataDecrypted);
        Assert.False(sink.HasErrors);
    }

    [Fact]
    public void ExplicitWrongXorKey_ThrowsMetadataLoadException()
    {
        var raw = LoadBaselineMetadataBytes(out var baseline);
        using var _ = baseline;
        var encrypted = XorBytes(raw, [0x11, 0x22, 0x33, 0x44, 0x55]);
        var wrongKey = new byte[] { 0x99, 0x88, 0x77, 0x66, 0x55 };

        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        Assert.Throws<MetadataLoadException>(() =>
            GlobalMetadata.Load(VirtualFileBuffer.FromArray("global-metadata.dat", encrypted), sink, wrongKey));
    }
}
