using Il2CppStudio.Core.Analysis;

namespace Il2CppStudio.Core.Workspace;

public sealed partial class Il2CppWorkspace
{
    private CrossReferenceIndex? _crossReferences;
    private readonly Lock _xrefGate = new();

    private static readonly CrossReferenceCoverage NotBuilt = new(CrossReferenceStatus.NotBuilt);

    /// <summary>Reading coverage never builds the index.</summary>
    public CrossReferenceCoverage CrossReferenceCoverage => Volatile.Read(ref _crossReferences)?.Coverage ?? NotBuilt;

    /// <summary>True once the lazy <see cref="CrossReferences"/> index has been constructed for this workspace.</summary>
    public bool HasCrossReferenceIndex => Volatile.Read(ref _crossReferences) is not null;

    /// <summary>
    /// Lazy, thread-safe indexed cross-references (callers, field accesses, string literal refs, type usages).
    /// Not computed during initial <see cref="Load"/>; built on first query and cached for the workspace lifetime.
    /// </summary>
    public CrossReferenceIndex CrossReferences
    {
        get
        {
            if (Volatile.Read(ref _crossReferences) is { } ready) return ready;
            lock (_xrefGate)
            {
                if (_crossReferences is not null) return _crossReferences;
                var built = CrossReferenceIndex.Build(this);
                Volatile.Write(ref _crossReferences, built);
                return built;
            }
        }
    }
}
