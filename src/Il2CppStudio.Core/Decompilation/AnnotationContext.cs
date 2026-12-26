using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Decompilation;

/// <summary>Native facts used to annotate decompiled output (supplied by the workspace).</summary>
public sealed class AnnotationContext
{
    public required MetadataModel Model { get; init; }
    /// <summary>Method → (RVA, file offset); 0 / -1 when the method has no native code.</summary>
    public required Func<MethodModel, (ulong Rva, long FileOffset)> MethodLocation { get; init; }
    /// <summary>(declaring type, field ordinal) → native field offset, or -1.</summary>
    public required Func<TypeModel, int, int> FieldOffset { get; init; }
    /// <summary>Why a method body is a typed-gap stub (null when it was lifted).</summary>
    public required Func<MethodModel, string?> FallbackReason { get; init; }
    /// <summary>Known-alias canonicalisation notes for a method's emitted calls (empty when none).</summary>
    public Func<MethodModel, IReadOnlyList<string>> AliasNotes { get; init; } = _ => [];
    public bool ShowTokens { get; set; } = true;
    /// <summary>Stable SHA-256 fingerprint of the workspace binary and metadata for on-disk decompilation caching.</summary>
    public string? Fingerprint { get; init; }
}
