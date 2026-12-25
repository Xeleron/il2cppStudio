using System.Buffers.Binary;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic parser fixture generator: minimal valid-shaped metadata and PE
/// headers built in-test from the format definitions. No checked-in binaries
/// and no sample-derived bytes; fuzz seeds and parser tests share these.
/// </summary>
internal static class SyntheticParserFixtures
{
    /// <summary>
    /// A metadata header for <paramref name="majorVersion"/> with every section
    /// empty, followed by zero padding. Parsers must accept the header shape
    /// and then decline or succeed on the empty sections without crashing.
    /// </summary>
    public static byte[] MetadataSeed(int majorVersion = 31, int padding = 4096)
    {
        var version = new MetadataVersion(majorVersion);
        var bytes = new byte[MetadataHeader.SizeFor(version) + padding];
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(0, 4), MetadataHeader.ExpectedSanity);
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(4, 4), majorVersion);
        return bytes;
    }

    /// <summary>
    /// A minimal PE32+ image: DOS stub, one section, no directories. Enough
    /// for the PE parser to walk headers and section table.
    /// </summary>
    public static byte[] PeSeed()
    {
        var bytes = new byte[0x400];
        bytes[0] = (byte)'M';
        bytes[1] = (byte)'Z';
        BinaryPrimitives.WriteInt32LittleEndian(bytes.AsSpan(0x3C), 0x80); // e_lfanew
        bytes[0x80] = (byte)'P';
        bytes[0x81] = (byte)'E';
        var coff = 0x84;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(coff), 0x8664); // machine: x64
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(coff + 2), 1); // sections
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(coff + 16), 240); // optional header size
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(coff + 18), 0x2022); // characteristics
        var opt = coff + 20;
        BinaryPrimitives.WriteUInt16LittleEndian(bytes.AsSpan(opt), 0x20B); // PE32+ magic
        BinaryPrimitives.WriteUInt64LittleEndian(bytes.AsSpan(opt + 24), 0x180000000); // image base
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(opt + 32), 0x1000); // section alignment
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(opt + 36), 0x200); // file alignment
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(opt + 56), 0x2000); // size of image
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(opt + 60), 0x200); // size of headers
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(opt + 108), 16); // directory count
        var section = opt + 240;
        ".text\0\0\0"u8.CopyTo(bytes.AsSpan(section));
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(section + 8), 0x100); // virtual size
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(section + 12), 0x1000); // virtual address
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(section + 16), 0x200); // raw size
        BinaryPrimitives.WriteUInt32LittleEndian(bytes.AsSpan(section + 20), 0x200); // raw pointer
        return bytes;
    }

    /// <summary>
    /// Deterministic bounded mutations of a seed: byte flips, truncations,
    /// and count/offset inflation in the header region. Same seed value
    /// always produces the same corpus, so a failure reproduces exactly.
    /// </summary>
    public static IEnumerable<byte[]> Mutations(byte[] seed, int count, int rngSeed)
    {
        var rng = new Random(rngSeed);
        for (var i = 0; i < count; i++)
        {
            var mutated = (byte[])seed.Clone();
            switch (rng.Next(4))
            {
                case 0: // random byte flips
                    for (var f = 0; f < 1 + rng.Next(16); f++)
                        mutated[rng.Next(mutated.Length)] = (byte)rng.Next(256);
                    yield return mutated;
                    break;
                case 1: // truncation
                    yield return mutated[..rng.Next(mutated.Length)];
                    break;
                case 2: // inflate a header dword (offset/count/size fields live there)
                    var at = rng.Next(Math.Min(512, mutated.Length - 4));
                    BinaryPrimitives.WriteInt32LittleEndian(mutated.AsSpan(at),
                        rng.Next(2) == 0 ? int.MaxValue : -rng.Next(1, 1_000_000));
                    yield return mutated;
                    break;
                default: // splice: repeat a header slice over a later region
                    var from = rng.Next(Math.Min(256, mutated.Length));
                    var to = rng.Next(mutated.Length);
                    var len = Math.Min(rng.Next(1, 128), Math.Min(mutated.Length - from, mutated.Length - to));
                    if (len > 0) Array.Copy(mutated, from, mutated, to, len);
                    yield return mutated;
                    break;
            }
        }
    }
}
