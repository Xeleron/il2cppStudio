namespace Il2CppStudio.Core.Analysis;

public enum CrossReferenceStatus
{
    NotBuilt,
    MissingInputs,
    UnsupportedArchitecture,
    NoMethodAddresses,
    NoInstructions,
    Indexed,
}

/// <summary>Counts unique bodies and instruction sites before shared-owner expansion.</summary>
public sealed record CrossReferenceCoverage(CrossReferenceStatus Status, int DecodedBodies = 0,
    int EmptyBodies = 0, int IndirectCalls = 0, int UnresolvedIndirectCalls = 0,
    int IndirectBranches = 0, int UnresolvedIndirectBranches = 0)
{
    public string? Limitation(bool includeCalls = true)
    {
        if (Status != CrossReferenceStatus.Indexed) return Status switch
        {
            CrossReferenceStatus.NotBuilt => "The cross-reference index has not been built.",
            CrossReferenceStatus.UnsupportedArchitecture => "Cross-reference indexing is unavailable for this architecture.",
            CrossReferenceStatus.NoMethodAddresses => "No method addresses were available for cross-reference indexing.",
            CrossReferenceStatus.NoInstructions => "No method bodies could be decoded for cross-reference indexing.",
            _ => "Native inputs required for cross-reference indexing are missing.",
        };
        var gaps = new List<string>();
        if (EmptyBodies > 0) gaps.Add($"{EmptyBodies} undecoded bodies");
        if (includeCalls && UnresolvedIndirectCalls > 0) gaps.Add($"{UnresolvedIndirectCalls} unresolved indirect calls");
        if (includeCalls && UnresolvedIndirectBranches > 0) gaps.Add($"{UnresolvedIndirectBranches} unresolved indirect branches");
        return gaps.Count == 0 ? null : "Partial cross-reference coverage (" + string.Join(", ", gaps) + ").";
    }
}
