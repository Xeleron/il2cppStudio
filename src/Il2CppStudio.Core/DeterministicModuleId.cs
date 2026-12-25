using System.Buffers.Binary;
using System.Security.Cryptography;

namespace Il2CppStudio.Core;

/// <summary>
/// Makes a written PE image byte-deterministic by replacing its module version
/// id (the first entry of the metadata #GUID heap, which the PE writer fills
/// with a fresh random GUID on every write) with a GUID derived from the
/// SHA-256 of the image itself with the MVID zeroed. Identical content then
/// produces identical bytes across runs, cache states and thread counts,
/// while different content still gets a different module identity. Images
/// that do not parse as managed PEs are left untouched.
/// </summary>
internal static class DeterministicModuleId
{
    public static void PatchInPlace(byte[] image)
    {
        if (!TryFindGuidHeap(image, out var guidOffset) || guidOffset + 16 > image.Length)
            return;
        image.AsSpan(guidOffset, 16).Clear();
        Span<byte> hash = stackalloc byte[32];
        SHA256.HashData(image, hash);
        hash[..16].CopyTo(image.AsSpan(guidOffset, 16));
        // Mark as a name-based (version 5) GUID in stored byte order.
        image[guidOffset + 7] = (byte)((image[guidOffset + 7] & 0x0F) | 0x50);
        image[guidOffset + 8] = (byte)((image[guidOffset + 8] & 0x3F) | 0x80);
    }

    private static bool TryFindGuidHeap(byte[] image, out int guidOffset)
    {
        guidOffset = -1;
        try
        {
            if (image.Length < 0x40 || image[0] != (byte)'M' || image[1] != (byte)'Z')
                return false;
            var pe = BinaryPrimitives.ReadInt32LittleEndian(image.AsSpan(0x3C));
            if (pe < 0 || pe + 24 > image.Length
                || BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(pe)) != 0x00004550) // "PE\0\0"
                return false;
            var sectionCount = BinaryPrimitives.ReadUInt16LittleEndian(image.AsSpan(pe + 6));
            var optionalSize = BinaryPrimitives.ReadUInt16LittleEndian(image.AsSpan(pe + 20));
            var optional = pe + 24;
            if (optional + optionalSize > image.Length || optionalSize < 96)
                return false;
            var magic = BinaryPrimitives.ReadUInt16LittleEndian(image.AsSpan(optional));
            var directories = optional + (magic == 0x20B ? 112 : 96);
            // Data directory 14 is the CLI header.
            if (directories + 15 * 8 > optional + optionalSize)
                return false;
            var cliRva = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(directories + 14 * 8));
            if (cliRva == 0) return false;

            var sections = optional + optionalSize;
            int RvaToOffset(uint rva)
            {
                for (var i = 0; i < sectionCount; i++)
                {
                    var s = sections + i * 40;
                    if (s + 40 > image.Length) return -1;
                    var virtualSize = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(s + 8));
                    var virtualAddress = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(s + 12));
                    var rawSize = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(s + 16));
                    var rawPointer = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(s + 20));
                    var span = Math.Max(virtualSize, rawSize);
                    if (rva >= virtualAddress && rva < virtualAddress + span)
                        return (int)(rawPointer + (rva - virtualAddress));
                }
                return -1;
            }

            var cli = RvaToOffset(cliRva);
            if (cli < 0 || cli + 16 > image.Length) return false;
            var metadataRva = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(cli + 8));
            var metadata = RvaToOffset(metadataRva);
            if (metadata < 0 || metadata + 16 > image.Length
                || BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(metadata)) != 0x424A5342) // "BSJB"
                return false;
            var versionLength = BinaryPrimitives.ReadInt32LittleEndian(image.AsSpan(metadata + 12));
            if (versionLength < 0) return false;
            var p = metadata + 16 + versionLength;
            if (p + 4 > image.Length) return false;
            var streamCount = BinaryPrimitives.ReadUInt16LittleEndian(image.AsSpan(p + 2));
            p += 4;
            for (var i = 0; i < streamCount; i++)
            {
                if (p + 8 > image.Length) return false;
                var streamOffset = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(p));
                var streamSize = BinaryPrimitives.ReadUInt32LittleEndian(image.AsSpan(p + 4));
                p += 8;
                var nameStart = p;
                while (p < image.Length && image[p] != 0) p++;
                if (p >= image.Length) return false;
                var nameLength = p - nameStart;
                var isGuid = nameLength == 5
                    && image.AsSpan(nameStart, 5).SequenceEqual("#GUID"u8);
                p = nameStart + ((nameLength + 4) / 4) * 4;
                if (!isGuid) continue;
                if (streamSize < 16) return false;
                guidOffset = metadata + (int)streamOffset;
                return guidOffset >= 0 && guidOffset + 16 <= image.Length;
            }
            return false;
        }
        catch (Exception ex) when (ex is ArgumentOutOfRangeException or OverflowException)
        {
            return false;
        }
    }
}
