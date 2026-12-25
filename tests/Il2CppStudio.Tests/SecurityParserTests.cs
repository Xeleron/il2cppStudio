using System.IO.Compression;
using System.Text;
using System.Text.Json.Nodes;
using System.Xml.Linq;
using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.Services;

namespace Il2CppStudio.Tests;

/// <summary>Hostile-input regression tests using only synthetic names and fixtures.</summary>
public sealed class SecurityParserTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), "synthetic-sec-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(dir);
        return dir;
    }

    // ---- (g) parser bounds ----

    private static string WriteZip(string dir, string entryName, byte[] payload, bool corruptCrc = false)
    {
        var path = Path.Combine(dir, "synthetic.zip");
        using (var fs = File.Create(path))
        using (var zip = new ZipArchive(fs, ZipArchiveMode.Create))
        {
            var entry = zip.CreateEntry(entryName, CompressionLevel.Optimal);
            using var stream = entry.Open();
            stream.Write(payload);
        }
        if (corruptCrc)
        {
            var bytes = File.ReadAllBytes(path);
            // Central directory CRC-32 field is at +16 from the PK\x01\x02 signature.
            for (var i = 0; i + 4 < bytes.Length; i++)
            {
                if (bytes[i] == 0x50 && bytes[i + 1] == 0x4B && bytes[i + 2] == 0x01 && bytes[i + 3] == 0x02)
                {
                    bytes[i + 16] ^= 0xFF;
                    break;
                }
            }
            File.WriteAllBytes(path, bytes);
        }
        return path;
    }

    [Fact]
    public void Zip_CrcMismatch_IsRejected()
    {
        var dir = TempDir();
        try
        {
            var path = WriteZip(dir, "synthetic.bin", Encoding.UTF8.GetBytes("synthetic payload"), corruptCrc: true);
            using var reader = ZipZeroCopyReader.Open(path);
            Assert.Throws<InvalidDataException>(() => reader.OpenBuffer(reader.Entries[0]));
        }
        finally { Directory.Delete(dir, true); }
    }

    [Fact]
    public void Zip_ValidEntry_RoundTrips()
    {
        var dir = TempDir();
        try
        {
            var payload = Encoding.UTF8.GetBytes("synthetic payload");
            var path = WriteZip(dir, "synthetic.bin", payload);
            using var reader = ZipZeroCopyReader.Open(path);
            using var buffer = reader.OpenBuffer(reader.Entries[0]);
            Assert.Equal(payload, buffer.Span.ToArray());
        }
        finally { Directory.Delete(dir, true); }
    }

    [Fact]
    public void Elf_AbsurdProgramHeaderTable_FailsFast()
    {
        var data = new byte[0x100];
        data[0] = 0x7F; data[1] = (byte)'E'; data[2] = (byte)'L'; data[3] = (byte)'F';
        data[4] = 2; data[5] = 1;
        BitConverter.GetBytes((ulong)0xFFFF_FFFF).CopyTo(data, 0x20); // e_phoff far outside
        BitConverter.GetBytes((ushort)56).CopyTo(data, 0x36);          // e_phentsize
        BitConverter.GetBytes((ushort)0xFFFF).CopyTo(data, 0x38);      // e_phnum
        Assert.Throws<InvalidDataException>(() =>
            ElfBinaryImage.Load("synthetic.so", data, NullDiagnosticSink.Instance));
    }

    [Fact]
    public void Elf_SegmentOutsideFile_FailsFast()
    {
        var data = new byte[0x200];
        data[0] = 0x7F; data[1] = (byte)'E'; data[2] = (byte)'L'; data[3] = (byte)'F';
        data[4] = 2; data[5] = 1;
        BitConverter.GetBytes((ulong)0x40).CopyTo(data, 0x20);
        BitConverter.GetBytes((ushort)56).CopyTo(data, 0x36);
        BitConverter.GetBytes((ushort)1).CopyTo(data, 0x38);
        BitConverter.GetBytes(1u).CopyTo(data, 0x40);                    // PT_LOAD
        BitConverter.GetBytes((ulong)0x1000).CopyTo(data, 0x40 + 8);     // p_offset outside
        BitConverter.GetBytes((ulong)0x1000).CopyTo(data, 0x40 + 32);    // p_filesz
        Assert.Throws<InvalidDataException>(() =>
            ElfBinaryImage.Load("synthetic.so", data, NullDiagnosticSink.Instance));
    }

    [Fact]
    public void MachO_AbsurdCommandCount_FailsFast()
    {
        var data = new byte[64];
        BitConverter.GetBytes(0xFEEDFACFu).CopyTo(data, 0);
        BitConverter.GetBytes(0x0100000Cu).CopyTo(data, 4);
        BitConverter.GetBytes(0xFFFF_FFFFu).CopyTo(data, 16); // ncmds
        BitConverter.GetBytes(0xFFFF_FFFFu).CopyTo(data, 20); // sizeofcmds
        Assert.Throws<InvalidDataException>(() =>
            MachOBinaryImage.Load("synthetic.dylib", data, NullDiagnosticSink.Instance));
    }

    [Fact]
    public void Wasm_SectionSizeBeyondFile_FailsFast()
    {
        var dir = TempDir();
        try
        {
            var path = Path.Combine(dir, "synthetic.wasm");
            // magic + version, then a type section claiming a huge size.
            File.WriteAllBytes(path, [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
                                      0x01, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x00]);
            Assert.Throws<InvalidDataException>(() => WasmBinaryImage.Load(path, NullDiagnosticSink.Instance));
        }
        finally { Directory.Delete(dir, true); }
    }

    [Fact]
    public void Wasm_SparseDataSegmentHugeSpan_FailsFastInsteadOfAllocating()
    {
        var dir = TempDir();
        try
        {
            var path = Path.Combine(dir, "synthetic.wasm");
            var bytes = new List<byte> { 0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00 };
            // Data section: 2 active segments, one at offset 0 (1 byte), one at offset ~2 GiB (1 byte).
            var section = new List<byte> { 0x02,                       // count
                0x00, 0x41, 0x00, 0x0B, 0x01, 0xAA,                    // seg0 offset 0
                0x00, 0x41, 0x80, 0x80, 0x80, 0x80, 0x08, 0x0B, 0x01, 0xBB }; // seg1 offset 2^31
            bytes.Add(0x0B);
            bytes.Add((byte)section.Count);
            bytes.AddRange(section);
            File.WriteAllBytes(path, bytes.ToArray());
            Assert.Throws<InvalidDataException>(() => WasmBinaryImage.Load(path, NullDiagnosticSink.Instance));
        }
        finally { Directory.Delete(dir, true); }
    }

    [Fact]
    public void Wasm_AbsurdTypeCount_FailsFast()
    {
        var dir = TempDir();
        try
        {
            var path = Path.Combine(dir, "synthetic.wasm");
            File.WriteAllBytes(path, [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
                                      0x01, 0x06, 0xFF, 0xFF, 0xFF, 0xFF, 0x0F, 0x60]);
            Assert.Throws<InvalidDataException>(() => WasmBinaryImage.Load(path, NullDiagnosticSink.Instance));
        }
        finally { Directory.Delete(dir, true); }
    }
}
