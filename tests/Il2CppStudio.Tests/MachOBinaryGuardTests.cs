using System.Buffers.Binary;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class MachOBinaryGuardTests
{
    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    private static byte[] BuildSyntheticMachO64(uint cryptOff, uint cryptSize, uint cryptId)
    {
        const int fileSize = 0x300;
        var data = new byte[fileSize];
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(0x00), 0xFEEDFACF);   // MH_MAGIC_64
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(0x04), 0x0100000C);   // CPU_TYPE_ARM64
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(0x0C), 2);            // MH_EXECUTE
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(0x10), 2);            // ncmds = 2

        var cmdPos = 0x20;
        // 1. LC_SEGMENT_64 __TEXT (72 bytes, 0 sections for minimal valid layout)
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos), 0x19);
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos + 4), 72);
        "__TEXT\0"u8.CopyTo(data.AsSpan(cmdPos + 8));
        BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan(cmdPos + 24), 0x100000000UL);
        BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan(cmdPos + 32), 0x10000UL);
        BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan(cmdPos + 40), 0UL);
        BinaryPrimitives.WriteUInt64LittleEndian(data.AsSpan(cmdPos + 48), 0x300UL);
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos + 60), 5);
        cmdPos += 72;

        // 2. LC_ENCRYPTION_INFO_64 (24 bytes): cmd, cmdsize, cryptoff, cryptsize, cryptid, pad
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos), 0x2C);
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos + 4), 24);
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos + 8), cryptOff);
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos + 12), cryptSize);
        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(cmdPos + 16), cryptId);
        cmdPos += 24;

        BinaryPrimitives.WriteUInt32LittleEndian(data.AsSpan(0x14), (uint)(cmdPos - 0x20)); // sizeofcmds
        return data;
    }

    [Fact]
    public void EncryptedMachO64_RecordsRangeEmitsIS2001AndChecksOffsets()
    {
        var sink = Sink();
        var raw = BuildSyntheticMachO64(cryptOff: 0x4000, cryptSize: 0x8000, cryptId: 1);

        using var img = MachOBinaryImage.Load("encrypted.macho", raw, sink);

        Assert.True(img.IsEncrypted);
        Assert.Equal(0x4000UL, img.EncryptedRangeStart);
        Assert.Equal(0xC000UL, img.EncryptedRangeEnd);

        Assert.False(img.IsOffsetEncrypted(0x3FFF));
        Assert.True(img.IsOffsetEncrypted(0x4000));
        Assert.True(img.IsOffsetEncrypted(0xBFFF));
        Assert.False(img.IsOffsetEncrypted(0xC000));

        var entries = sink.Snapshot();
        Assert.Contains(entries, d =>
            d.Severity == DiagnosticSeverity.Warning
            && d.Code == DiagnosticCodes.BinaryFormatUnsupported
            && d.Message.Contains("0x4000..0xC000", StringComparison.Ordinal));
    }

    [Fact]
    public void DecryptedMachO64_CryptIdZero_IsNotEncrypted()
    {
        var sink = Sink();
        var raw = BuildSyntheticMachO64(cryptOff: 0x4000, cryptSize: 0x8000, cryptId: 0);

        using var img = MachOBinaryImage.Load("decrypted.macho", raw, sink);

        Assert.False(img.IsEncrypted);
        Assert.Equal(0UL, img.EncryptedRangeStart);
        Assert.Equal(0UL, img.EncryptedRangeEnd);
        Assert.False(img.IsOffsetEncrypted(0x4000));
        Assert.DoesNotContain(sink.Snapshot(), d => d.Code == DiagnosticCodes.BinaryFormatUnsupported);
    }

    [Fact]
    public void SyntheticEncryptedIpa_SkipsRegistrationAndFallsBackCleanly()
    {
        using var build = SyntheticWorkspaceFixture.WriteIpa(new MetadataVersion(31), encrypted: true);
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(build.BinaryPath, sink, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.NotNull(ws.Binary);
        var macho = Assert.IsType<MachOBinaryImage>(ws.Binary);
        Assert.True(macho.IsEncrypted);
        Assert.Equal(0x1000UL, macho.EncryptedRangeStart);
        Assert.Equal(0x2000UL, macho.EncryptedRangeEnd);
        Assert.Null(ws.Registration);
        Assert.False(ws.HasNativeCode);

        var entries = sink.Snapshot();
        Assert.Contains(entries, d => d.Severity == DiagnosticSeverity.Warning && d.Code == DiagnosticCodes.BinaryFormatUnsupported);
        Assert.DoesNotContain(entries, d => d.Severity >= DiagnosticSeverity.Error);

        var player = Assert.Single(ws.FindTypes("Game.Player"));
        var csharp = ws.Render(player, null, CodeView.CSharp);
        Assert.Equal(
            "FairPlay-encrypted Mach-O binary (cryptid != 0; encrypted file range 0x1000..0x2000); " +
            "native registration, field offsets, and method-body lifting are skipped — " +
            "provide a decrypted IPA dump for full C# recovery",
            ws.LiftingUnavailableReason);
        Assert.Contains("class Player", csharp, StringComparison.Ordinal);
        Assert.Contains("return null;", csharp, StringComparison.Ordinal);
        Assert.DoesNotContain("ref object", csharp, StringComparison.Ordinal);
    }
}
