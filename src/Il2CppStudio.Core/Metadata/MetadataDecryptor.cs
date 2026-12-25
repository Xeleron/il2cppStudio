using System.Buffers.Binary;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Metadata;

/// <summary>Result of clean-room decryption or non-standard magic recovery for <c>global-metadata.dat</c>.</summary>
public sealed record MetadataRecoveryResult(
    byte[]? DecryptedBytes,
    bool CustomMagicAccepted,
    byte[]? XorKeyApplied,
    uint OriginalSanity,
    int DetectedVersion,
    string Description);

/// <summary>
/// Clean-room heuristic recovery for obfuscated or XOR-encrypted <c>global-metadata.dat</c> files:
/// supports explicit repeating hex XOR keys, automatic 1/2/4/8/16-byte XOR key inference from the
/// IL2CPP header layout, and validation of shifted/custom magic bytes when table layout is intact.
/// </summary>
public static class MetadataDecryptor
{
    private static readonly byte[] ExpectedMagicBytes = [0xAF, 0x1B, 0xB1, 0xFA];

    private static readonly MetadataVersion[] CandidateVersions =
    [
        new(39), new(38), new(31), new(29), new(27),
        new(24, 2), new(24, 0), new(24, 1),
        new(23), new(22), new(21), new(20), new(19), new(16),
        new(112), new(108), new(107), new(106), new(105), new(104),
    ];

    private static readonly int[] DistinctMajorVersions =
        [.. CandidateVersions.Select(v => v.Major).Distinct()];

    /// <summary>Parses a user-supplied hex XOR key (accepting optional 0x prefix, spaces, hyphens, or colons).</summary>
    public static bool TryParseHexKey(string? hex, out byte[] key, out string? error)
    {
        key = [];
        error = null;
        if (string.IsNullOrWhiteSpace(hex))
        {
            error = "Metadata XOR key cannot be empty.";
            return false;
        }

        if (hex.Length > 4096)
        {
            error = "Metadata XOR key is too long.";
            return false;
        }
        Span<char> clean = stackalloc char[hex.Length];
        var len = 0;
        var span = hex.AsSpan().Trim();
        if (span.StartsWith("0x", StringComparison.OrdinalIgnoreCase))
            span = span[2..];
        foreach (var ch in span)
        {
            if (ch is ' ' or '-' or '_' or ':') continue;
            clean[len++] = ch;
        }
        if (len < 2 || (len & 1) != 0)
        {
            error = "Metadata XOR key must contain an even number of hex digits (at least 2).";
            return false;
        }
        try
        {
            key = Convert.FromHexString(clean[..len]);
            return true;
        }
        catch (FormatException)
        {
            error = "Metadata XOR key contains non-hex characters.";
            return false;
        }
    }

    /// <summary>
    /// Attempts to recover readable metadata bytes when <paramref name="explicitXorKey"/> is provided or when
    /// <paramref name="raw"/> does not begin with <see cref="MetadataHeader.ExpectedSanity"/>.
    /// Returns <c>null</c> when <paramref name="raw"/> is already standard unencrypted metadata.
    /// </summary>
    public static MetadataRecoveryResult? TryRecover(
        ReadOnlySpan<byte> raw,
        byte[]? explicitXorKey,
        IDiagnosticSink sink,
        string sourcePath)
    {
        if (raw.Length < 8) return null;
        var origSanity = BinaryPrimitives.ReadUInt32LittleEndian(raw);
        var loc = new DiagnosticLocation { File = sourcePath };

        if (explicitXorKey is { Length: > 0 })
        {
            var decrypted = XorCopy(raw, explicitXorKey);
            var decSanity = BinaryPrimitives.ReadUInt32LittleEndian(decrypted);
            if (ValidateCandidateHeader(decrypted, decrypted.Length, allowCustomMagic: false, out var ver)
                || ValidateCandidateHeader(decrypted, decrypted.Length, allowCustomMagic: true, out ver))
            {
                var customMagic = decSanity != MetadataHeader.ExpectedSanity;
                // Keys are secrets: diagnostics (persisted/shared in bug reports) get length only.
                var desc = $"Applied explicit {explicitXorKey.Length}-byte metadata XOR key, resolved v{ver}.";
                sink.Info(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataDecrypted, desc, loc);
                if (customMagic)
                {
                    sink.Warn(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataCustomMagic,
                        $"Decrypted metadata has non-standard magic 0x{decSanity:X8}; header layout validated as v{ver}.", loc);
                }
                return new MetadataRecoveryResult(decrypted, customMagic, [.. explicitXorKey], origSanity, ver.Major, desc);
            }

            sink.Error(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataPossiblyEncrypted,
                $"Supplied {explicitXorKey.Length}-byte metadata XOR key did not decrypt a valid IL2CPP metadata header.", loc);
            throw new MetadataLoadException("Supplied metadata XOR key did not produce a valid IL2CPP metadata header.");
        }

        if (origSanity == MetadataHeader.ExpectedSanity)
            return null;

        if (TryDetectRepeatingXorKey(raw, out var detectedKey, out var detectedVersion))
        {
            var decrypted = XorCopy(raw, detectedKey);
            var desc = $"Auto-recovered {detectedKey.Length}-byte XOR-encrypted global-metadata.dat (v{detectedVersion}).";
            sink.Info(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataDecrypted, desc, loc);
            return new MetadataRecoveryResult(decrypted, false, detectedKey, origSanity, detectedVersion.Major, desc);
        }

        if (ValidateCandidateHeader(raw, raw.Length, allowCustomMagic: true, out var customVer))
        {
            var desc = $"Accepted non-standard metadata magic 0x{origSanity:X8} (expected 0x{MetadataHeader.ExpectedSanity:X8}); header layout validated as v{customVer}.";
            sink.Warn(DiagnosticCategory.Metadata, DiagnosticCodes.MetadataCustomMagic, desc, loc);
            return new MetadataRecoveryResult(null, true, null, origSanity, customVer.Major, desc);
        }

        return null;
    }

    private static bool TryDetectRepeatingXorKey(ReadOnlySpan<byte> raw, out byte[] key, out MetadataVersion version)
    {
        key = [];
        version = default;
        if (raw.Length < 64) return false;

        // 1-byte XOR key
        var k1 = (byte)(raw[0] ^ ExpectedMagicBytes[0]);
        if ((byte)(raw[1] ^ k1) == ExpectedMagicBytes[1]
            && (byte)(raw[2] ^ k1) == ExpectedMagicBytes[2]
            && (byte)(raw[3] ^ k1) == ExpectedMagicBytes[3]
            && (byte)(raw[5] ^ k1) == 0 && (byte)(raw[6] ^ k1) == 0 && (byte)(raw[7] ^ k1) == 0
            && ValidateWithKey(raw, [k1], out version))
        {
            key = [k1];
            return true;
        }

        // 2-byte XOR key
        byte[] k2 = [(byte)(raw[0] ^ ExpectedMagicBytes[0]), (byte)(raw[1] ^ ExpectedMagicBytes[1])];
        if ((byte)(raw[2] ^ k2[0]) == ExpectedMagicBytes[2]
            && (byte)(raw[3] ^ k2[1]) == ExpectedMagicBytes[3]
            && (byte)(raw[5] ^ k2[1]) == 0 && (byte)(raw[6] ^ k2[0]) == 0 && (byte)(raw[7] ^ k2[1]) == 0
            && ValidateWithKey(raw, k2, out version))
        {
            key = k2;
            return true;
        }

        // 4-byte XOR key
        byte[] k4 =
        [
            (byte)(raw[0] ^ ExpectedMagicBytes[0]),
            (byte)(raw[1] ^ ExpectedMagicBytes[1]),
            (byte)(raw[2] ^ ExpectedMagicBytes[2]),
            (byte)(raw[3] ^ ExpectedMagicBytes[3]),
        ];
        if ((byte)(raw[5] ^ k4[1]) == 0 && (byte)(raw[6] ^ k4[2]) == 0 && (byte)(raw[7] ^ k4[3]) == 0
            && ValidateWithKey(raw, k4, out version))
        {
            key = k4;
            return true;
        }

        // 8-byte XOR key (magic pins bytes 0..3, high zero bytes of version pin bytes 5..7, candidate major pins byte 4)
        var k8 = new byte[8];
        for (var i = 0; i < 4; i++) k8[i] = k4[i];
        k8[5] = raw[5];
        k8[6] = raw[6];
        k8[7] = raw[7];
        foreach (var major in DistinctMajorVersions)
        {
            k8[4] = (byte)(raw[4] ^ (byte)major);
            if (ValidateWithKey(raw, k8, out version))
            {
                key = [.. k8];
                return true;
            }
        }

        // 16-byte XOR key: bytes 0..7 as above, bytes 8..11 from stringLiteralOffset == HeaderSize,
        // bytes 12..15 from stringLiteralSize == nextSectionOffset - HeaderSize (via known bytes 0..3 or 4..7).
        var k16 = new byte[16];
        for (var i = 0; i < 4; i++) k16[i] = k4[i];
        k16[5] = raw[5];
        k16[6] = raw[6];
        k16[7] = raw[7];
        Span<byte> scratch4 = stackalloc byte[4];
        Span<byte> decodedNext = stackalloc byte[4];
        foreach (var mv in CandidateVersions)
        {
            var hdrSize = MetadataHeader.SizeFor(mv);
            if (raw.Length < hdrSize + 4) continue;
            k16[4] = (byte)(raw[4] ^ (byte)mv.Major);

            BinaryPrimitives.WriteInt32LittleEndian(scratch4, hdrSize);
            for (var i = 0; i < 4; i++) k16[8 + i] = (byte)(raw[8 + i] ^ scratch4[i]);

            var nextOffSlot = mv.HasSectionCounts ? 20 : 16;
            for (var i = 0; i < 4; i++) decodedNext[i] = (byte)(raw[nextOffSlot + i] ^ k16[(nextOffSlot + i) % 8]);
            var nextOff = BinaryPrimitives.ReadInt32LittleEndian(decodedNext);
            if (nextOff < hdrSize || nextOff > raw.Length) continue;

            var strLitSize = nextOff - hdrSize;
            BinaryPrimitives.WriteInt32LittleEndian(scratch4, strLitSize);
            for (var i = 0; i < 4; i++) k16[12 + i] = (byte)(raw[12 + i] ^ scratch4[i]);
            if (ValidateWithKey(raw, k16, out version))
            {
                key = [.. k16];
                return true;
            }
        }

        return false;
    }

    private static bool ValidateWithKey(ReadOnlySpan<byte> raw, byte[] key, out MetadataVersion version)
    {
        var prefixLen = Math.Min(raw.Length, 1024);
        Span<byte> prefix = stackalloc byte[prefixLen];
        for (var i = 0; i < prefixLen; i++)
            prefix[i] = (byte)(raw[i] ^ key[i % key.Length]);
        return ValidateCandidateHeader(prefix, raw.Length, allowCustomMagic: false, out version);
    }

    internal static bool ValidateCandidateHeader(
        ReadOnlySpan<byte> headerBytes,
        int fullFileLength,
        bool allowCustomMagic,
        out MetadataVersion version)
    {
        version = default;
        if (headerBytes.Length < 16) return false;
        var sanity = BinaryPrimitives.ReadUInt32LittleEndian(headerBytes);
        if (!allowCustomMagic && sanity != MetadataHeader.ExpectedSanity)
            return false;

        var rawVersion = BinaryPrimitives.ReadInt32LittleEndian(headerBytes[4..]);
        if (rawVersion is < 16 or > 112)
            return false;

        if (rawVersion == 24)
        {
            ReadOnlySpan<MetadataVersion> v24Candidates = [new(24, 2), new(24, 0), new(24, 1)];
            foreach (var cand in v24Candidates)
            {
                if (ValidateHeaderForVersion(headerBytes, fullFileLength, cand, strictFirstOffset: true))
                {
                    version = cand;
                    return true;
                }
            }
            return false;
        }

        var matched = false;
        MetadataVersion resolved = default;
        foreach (var cand in CandidateVersions)
        {
            if (cand.Major == rawVersion)
            {
                resolved = cand;
                matched = true;
                break;
            }
        }
        if (!matched) return false;

        if (!ValidateHeaderForVersion(headerBytes, fullFileLength, resolved, strictFirstOffset: !allowCustomMagic))
            return false;

        version = resolved;
        return true;
    }

    private static bool ValidateHeaderForVersion(
        ReadOnlySpan<byte> headerBytes,
        int fullFileLength,
        MetadataVersion mv,
        bool strictFirstOffset)
    {
        var hdrSize = MetadataHeader.SizeFor(mv);
        if (hdrSize > fullFileLength || hdrSize > headerBytes.Length)
            return false;

        var header = MetadataHeader.Read(headerBytes, mv);
        var nonEmpty = new List<MetadataSection>(header.Sections.Count);
        foreach (var s in header.Sections)
        {
            if (s.Offset < 0 || s.Size < 0 || s.End > fullFileLength)
                return false;
            if (s.Size == 0) continue;
            if (s.Offset < hdrSize) return false;
            if (mv.HasSectionCounts && s.Count < 0) return false;
            nonEmpty.Add(s);
        }

        if (nonEmpty.Count < 5)
            return false;

        if (!HasNonEmpty(header, "string") || !HasNonEmpty(header, "methods")
            || !HasNonEmpty(header, "typeDefinitions") || !HasNonEmpty(header, "images"))
            return false;

        nonEmpty.Sort((a, b) => a.Offset.CompareTo(b.Offset));
        var firstOff = nonEmpty[0].Offset;
        if (strictFirstOffset ? firstOff != hdrSize : (firstOff < hdrSize || firstOff > hdrSize + 64 || (firstOff & 3) != 0))
            return false;

        for (var i = 1; i < nonEmpty.Count; i++)
        {
            if (nonEmpty[i].Offset < nonEmpty[i - 1].End)
                return false;
        }

        var methods = header["methods"];
        var types = header["typeDefinitions"];
        var images = header["images"];
        if ((methods.Size & 3) != 0 || (types.Size & 3) != 0 || (images.Size & 3) != 0)
            return false;

        if (!mv.HasCompactIndices && mv.Major >= 27)
        {
            if (methods.Size % Il2CppMethodDefinition.SizeOf(mv) != 0) return false;
            if (types.Size % Il2CppTypeDefinition.SizeOf(mv) != 0) return false;
        }
        return true;
    }

    private static bool HasNonEmpty(MetadataHeader header, string name) =>
        header.TryGet(name, out var s) && s.Size > 0;

    private static byte[] XorCopy(ReadOnlySpan<byte> raw, byte[] key)
    {
        var result = new byte[raw.Length];
        if (key.Length == 1)
        {
            var k = key[0];
            for (var i = 0; i < raw.Length; i++) result[i] = (byte)(raw[i] ^ k);
        }
        else
        {
            var kLen = key.Length;
            for (var i = 0; i < raw.Length; i++) result[i] = (byte)(raw[i] ^ key[i % kLen]);
        }
        return result;
    }
}
