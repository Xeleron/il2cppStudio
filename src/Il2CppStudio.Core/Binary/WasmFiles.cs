using System.IO.Compression;
using Il2CppStudio.Core.IO;

namespace Il2CppStudio.Core.Binary;

/// <summary>LEB128 readers for WebAssembly.</summary>
internal static class Leb
{
    public static uint U32(byte[] d, ref int p)
    {
        uint result = 0;
        var shift = 0;
        byte b;
        do
        {
            if ((uint)p >= (uint)d.Length) throw new InvalidDataException("Truncated LEB128 value.");
            b = d[p++];
            if (shift == 28 && (b & 0x7F) > 0x0F) throw new InvalidDataException("LEB128 value overflows 32 bits.");
            result |= (uint)(b & 0x7F) << shift; shift += 7;
        } while ((b & 0x80) != 0 && shift < 35);
        if ((b & 0x80) != 0) throw new InvalidDataException("LEB128 value is too long.");
        return result;
    }

    public static long S64(byte[] d, ref int p)
    {
        long result = 0;
        var shift = 0;
        byte b;
        do
        {
            if ((uint)p >= (uint)d.Length) throw new InvalidDataException("Truncated LEB128 value.");
            b = d[p++];
            result |= (long)(b & 0x7F) << shift; shift += 7;
        } while ((b & 0x80) != 0 && shift < 70);
        if ((b & 0x80) != 0) throw new InvalidDataException("LEB128 value is too long.");
        if (shift < 64 && (b & 0x40) != 0) result |= -1L << shift;
        return result;
    }

    public static uint U32(ReadOnlySpan<byte> d, ref int p)
    {
        uint result = 0;
        var shift = 0;
        byte b;
        do
        {
            if ((uint)p >= (uint)d.Length) throw new InvalidDataException("Truncated LEB128 value.");
            b = d[p++];
            if (shift == 28 && (b & 0x7F) > 0x0F) throw new InvalidDataException("LEB128 value overflows 32 bits.");
            result |= (uint)(b & 0x7F) << shift; shift += 7;
        } while ((b & 0x80) != 0 && shift < 35);
        if ((b & 0x80) != 0) throw new InvalidDataException("LEB128 value is too long.");
        return result;
    }

    public static long S64(ReadOnlySpan<byte> d, ref int p)
    {
        long result = 0;
        var shift = 0;
        byte b;
        do
        {
            if ((uint)p >= (uint)d.Length) throw new InvalidDataException("Truncated LEB128 value.");
            b = d[p++];
            result |= (long)(b & 0x7F) << shift; shift += 7;
        } while ((b & 0x80) != 0 && shift < 70);
        if ((b & 0x80) != 0) throw new InvalidDataException("LEB128 value is too long.");
        if (shift < 64 && (b & 0x40) != 0) result |= -1L << shift;
        return result;
    }
}

/// <summary>Locating and decompressing the WebGL code module (<c>Build/*.wasm</c>, <c>.wasm.br</c>, <c>.wasm.gz</c>, <c>.wasm.unityweb</c>, <c>.wasm.code.unityweb</c>).</summary>
public static class WasmFiles
{
    public static string? Find(string root) =>
        Workspace.WebDataExtractor.SearchSubdirs.Select(s => Path.Combine(root, s)).Append(root)
            .Where(Directory.Exists)
            .SelectMany(Directory.EnumerateFiles)
            .FirstOrDefault(IsWasmPath);

    public static bool IsWasmPath(string path)
    {
        var name = System.IO.Path.GetFileName(path);
        if (name.Contains(".framework", StringComparison.OrdinalIgnoreCase)) return false;
        return name.EndsWith(".wasm", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.br", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.gz", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.unityweb", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.code", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.code.br", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.code.gz", StringComparison.OrdinalIgnoreCase)
            || name.EndsWith(".wasm.code.unityweb", StringComparison.OrdinalIgnoreCase);
    }

    /// <summary>Raw module bytes: plain, gzip (1F 8B) or Brotli (anything else that is not already <c>\0asm</c>).</summary>
    public static byte[] ReadDecompressed(string path)
    {
        var raw = File.ReadAllBytes(path);
        if (raw.Length >= 4 && BitConverter.ToUInt32(raw) == 0x6D736100) return raw;
        using var input = new MemoryStream(raw);
        using Stream dec = raw.Length > 2 && raw[0] == 0x1F && raw[1] == 0x8B
            ? new GZipStream(input, CompressionMode.Decompress) : new BrotliStream(input, CompressionMode.Decompress);
        return BoundedStream.ReadAllCapped(dec);
    }
}
