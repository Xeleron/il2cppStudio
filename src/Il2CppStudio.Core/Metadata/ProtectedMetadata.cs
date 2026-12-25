using System.Buffers.Binary;

namespace Il2CppStudio.Core.Metadata;

/// <summary>Outcome of the protected/stripped metadata pre-check.</summary>
public enum ProtectedMetadataStatus
{
    /// <summary>Standard magic and a plausible header layout; proceed.</summary>
    Ok,
    /// <summary>File too short to contain a metadata header; stop.</summary>
    Truncated,
    /// <summary>
    /// Magic does not match and the header layout does not validate: the file is
    /// either not IL2CPP metadata or protected/encrypted. Stop with an explanation
    /// instead of fabricating a model from garbage offsets.
    /// </summary>
    PossiblyProtected,
    /// <summary>Magic matches but the version is outside the supported range; stop.</summary>
    UnsupportedVersion,
    /// <summary>Magic/version plausible but section offsets leave the file; stop.</summary>
    SectionOutOfBounds,
}

/// <summary>
/// Detect/explain/stop assessment for protected or stripped metadata. This is a
/// pre-check over the header bytes only: it never decrypts, never guesses a key,
/// and never claims proof of protection — it states what was observed, what it
/// most likely means, and the next step (supply a key, supply the right file,
/// or stop). XOR/custom-magic recovery lives in <see cref="MetadataDecryptor"/>
/// and runs inside the loader; this assessment is for surfaces that must explain
/// a stop before attempting a full load.
/// </summary>
public sealed record ProtectedMetadataAssessment(
    ProtectedMetadataStatus Status,
    uint Magic,
    int RawVersion,
    string Explanation,
    string NextStep)
{
    public bool CanProceed => Status == ProtectedMetadataStatus.Ok;

    public string Describe() =>
        $"metadata pre-check: {Status} (magic 0x{Magic:X8}, raw version {RawVersion})\n" +
        $"  {Explanation}\n  next: {NextStep}";
}

public static class ProtectedMetadata
{
    /// <summary>Assess header bytes (at least the first bytes of the file).</summary>
    public static ProtectedMetadataAssessment Assess(ReadOnlySpan<byte> data, long fileLength = -1)
    {
        var length = fileLength >= 0 ? fileLength : data.Length;
        if (data.Length < 8 || length < 8)
            return new ProtectedMetadataAssessment(
                ProtectedMetadataStatus.Truncated, 0, 0,
                $"File is {length} byte(s); an IL2CPP metadata header alone is larger. " +
                "This is a truncated download/extraction or the wrong file.",
                "re-extract global-metadata.dat from the build and retry; stopping here.");

        var magic = BinaryPrimitives.ReadUInt32LittleEndian(data);
        var rawVersion = BinaryPrimitives.ReadInt32LittleEndian(data[4..]);
        if (magic != MetadataHeader.ExpectedSanity)
            return new ProtectedMetadataAssessment(
                ProtectedMetadataStatus.PossiblyProtected, magic, rawVersion,
                $"Magic 0x{magic:X8} does not match the IL2CPP metadata magic " +
                $"0x{MetadataHeader.ExpectedSanity:X8}, and the header layout does not validate as a " +
                "custom-magic variant. The file is either not IL2CPP metadata or it is " +
                "protected/encrypted by the developer. No model is fabricated from it.",
                "if this build uses a repeating XOR key, pass --metadata-xor-key <hex>; " +
                "otherwise supply the unprotected global-metadata.dat from your own build. Stopping here.");

        if (rawVersion is < 16 or > 112)
            return new ProtectedMetadataAssessment(
                ProtectedMetadataStatus.UnsupportedVersion, magic, rawVersion,
                $"Magic matches but metadata version {rawVersion} is outside the supported " +
                "v16-v112 range (or the version field itself is obfuscated).",
                "check the Unity version of the build; if the header is obfuscated, " +
                "pass --metadata-xor-key <hex>. Stopping here.");

        // Section table (pre-v39): pairs of (offset, size) int32s after
        // magic+version. Every non-empty section must lie inside the file;
        // garbage offsets with a correct magic mean a shifted/protected header,
        // not a loadable model. v39+ stores (offset, size, count) triples and
        // is left to the full header parser rather than guessed at here.
        var headerBytes = rawVersion >= 39 ? 8 : Math.Min(data.Length, 8 + 31 * 8);
        for (var i = 8; i + 8 <= headerBytes; i += 8)
        {
            var offset = BinaryPrimitives.ReadInt32LittleEndian(data[i..]);
            var size = BinaryPrimitives.ReadInt32LittleEndian(data[(i + 4)..]);
            if (offset == 0 && size == 0) continue;
            if (offset < 0 || size < 0 || (long)offset + size > length)
                return new ProtectedMetadataAssessment(
                    ProtectedMetadataStatus.SectionOutOfBounds, magic, rawVersion,
                    $"A header section (offset {offset}, size {size}) leaves the {length}-byte file. " +
                    "The header is shifted, truncated, or protected; offsets cannot be trusted.",
                    "re-extract the file, or pass --metadata-xor-key <hex> if it is XOR-protected. Stopping here.");
        }

        return new ProtectedMetadataAssessment(
            ProtectedMetadataStatus.Ok, magic, rawVersion,
            $"Standard IL2CPP metadata magic, version {rawVersion} in the supported range, " +
            "header sections inside the file.",
            "proceed with load.");
    }
}
