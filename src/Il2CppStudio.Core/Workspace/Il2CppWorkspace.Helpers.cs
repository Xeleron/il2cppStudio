using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting.Arm64;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Core.Workspace;

public sealed partial class Il2CppWorkspace
{
    private RuntimeHelperMap? _runtimeHelpers;
    private readonly Lock _helperGate = new();

    /// <summary>
    /// Runtime helper classification (write barrier, object_new, casts, raise...) plus inline-copy / PDB aliases
    /// (<c>sub_23E110</c> -> <c>Mathf.RoundToInt</c>). Built once under a lock and published only when complete: the
    /// GUI renders views on background threads, and a half-built map would let a concurrent lift miss the aliases
    /// (and cache that body). <see cref="WorkspaceSetup.Attach"/> builds it at load time.
    /// </summary>
    public RuntimeHelperMap? RuntimeHelpers
    {
        get
        {
            if (Volatile.Read(ref _runtimeHelpers) is { } ready) return ready;
            if (Symbolizer is null || Disassembler is null || Binary is null) return null;
            lock (_helperGate)
            {
                if (_runtimeHelpers is not null) return _runtimeHelpers;
                var exports = Binary.GetSymbols().Select(e => (e.Name, Binary.ImageBase + e.Rva));
                var (sigVersion, sigArch) = SignatureKeying();
                var map = RuntimeHelperMap.Build(Symbolizer, Disassembler, exports, Sink, Abi,
                    Options.HelperSignatures, sigVersion, sigArch);
                var iatNames = Binary is Binary.PeBinaryImage pe ? pe.GetImportSlotNames() : null;
                CrtMathDiscovery.Discover(Symbolizer, Disassembler, map, iatNames);

                // Out-of-line copies of managed methods (_inline functions) become aliases of the original method.
                // The attribution sweep is cached content-addressed (binary +
                // metadata + build + helper classification); a validated hit
                // reproduces the sweep's result without re-disassembling the
                // whole image on every load.
                var unknownTargets = map.Stats.Keys
                    .Where(va => map.KindOf(va) == RuntimeHelperKind.Unknown && !map.ExportNames.ContainsKey(va))
                    .ToList();
                var copyKey = Binary is not null && AddressMap is not null
                    ? InlineCopyCache.ComputeKey(Binary, Metadata, map, Abi)
                    : null;
                if (copyKey is not null && AddressMap is not null
                    && InlineCopyCache.TryRead(copyKey, unknownTargets.ToHashSet(), AddressMap, out var cachedCopies))
                {
                    InlineCopies = cachedCopies;
                    Sink.Info(DiagnosticCategory.Registration, DiagnosticCodes.InlineCopyMatched,
                        $"Matched {cachedCopies.Count} of {unknownTargets.Count} non-metadata call targets to managed method bodies (cached attribution).");
                }
                else
                {
                    InlineCopies = InlineCopyMatcher.Match(Symbolizer, Disassembler, unknownTargets, Sink, map);
                    if (copyKey is not null)
                        InlineCopyCache.TryWrite(copyKey, InlineCopies);
                }
                AddressMap!.AddAliases(InlineCopies.Select(m => (m.Va, m.Original)));
                AddPdbAliases(map);
                Volatile.Write(ref _runtimeHelpers, map);
                return map;
            }
        }
    }

    /// <summary>
    /// Enhanced mode: name the remaining non-metadata call targets from the matching PDB. "X_inline" / "X_gshared_inline"
    /// copies resolve to the method whose generated symbol is X; helper classifications are cross-checked and logged.
    /// </summary>
    private void AddPdbAliases(RuntimeHelperMap helpers)
    {
        if (!IsEnhanced || Backup?.PdbPath is not { } pdb || Backup.PdbMatchesBinary != true) return;
        var names = Backup.PdbPublicSymbols ??= Core.Backup.PdbPublicSymbols.Load(pdb, Binary!.Sections, Sink);
        if (names.Count == 0) return;
        var bySymbol = AddressMap!.Symbols.Values.Where(s => s.CppSymbol is not null && !s.DisplayName.EndsWith("[inline copy]"))
            .GroupBy(s => s.CppSymbol!).ToDictionary(g => g.Key, g => g.First());
        var aliases = new List<(ulong, Analysis.NativeSymbol)>();
        foreach (var va in helpers.Stats.Keys)
        {
            if (!names.TryGetValue(va - Binary!.ImageBase, out var name)) continue;
            var helper = helpers.KindOf(va);
            if (helper != RuntimeHelperKind.Unknown)
            {
                Sink.Debug(Diagnostics.DiagnosticCategory.Pdb, Diagnostics.DiagnosticCodes.RuntimeHelperIdentified, $"PDB cross-check: sub_{va - Binary.ImageBase:X} classified {helper}, PDB name '{name}'.");
                continue;
            }
            if (AddressMap.SymbolAt(va) is not null) continue;
            var core = name.EndsWith("_inline", StringComparison.Ordinal) ? name[..^"_inline".Length] : name;
            if (bySymbol.TryGetValue(core, out var original)) aliases.Add((va, original));
            else helpers.ExportNames.TryAdd(va, name);   // named native function (CRT math, runtime API, ...)
        }
        AddressMap.AddAliases(aliases);
        Sink.Info(Diagnostics.DiagnosticCategory.Pdb, Diagnostics.DiagnosticCodes.InlineCopyMatched, $"PDB names resolved {aliases.Count} additional out-of-line method copies.");
    }

    /// <summary>
    /// ARM64 trait census (census-only, no emission change): AAPCS64 call-site
    /// trait candidates for non-metadata call targets, cross-checked against
    /// body-shape/symbol anchors. Null when this is not an ARM64 binary with
    /// recovered native code.
    /// </summary>
    public Arm64TraitCensusResult? Arm64TraitCensus()
    {
        if (Symbolizer is null || Binary?.Architecture != global::Il2CppStudio.Core.Binary.CpuArchitecture.Arm64) return null;
        var names = new Dictionary<ulong, string>();
        foreach (var (name, rva) in Binary.GetSymbols())
            names.TryAdd(Binary.ImageBase + rva, name);
        return Lifting.Arm64.Arm64TraitCensus.Scan(Symbolizer, names.Count > 0 ? names : null);
    }

    /// <summary>Non-metadata functions proven identical to managed method bodies (see <see cref="InlineCopyMatcher"/>).</summary>
    public IReadOnlyList<InlineCopyMatch> InlineCopies { get; private set; } = [];

    /// <summary>Canonical signature architecture key for this binary ("x64", "arm64", …).</summary>
    public string SignatureArchitecture =>
        Binary?.Architecture.ToString().ToLowerInvariant() ?? "unknown";

    /// <summary>
    /// Signature keying for this workspace: detected Unity version + architecture,
    /// or the closest library version when the user explicitly opted into the
    /// fallback and no exact-version entries exist. The status is always
    /// reportable via <see cref="SignatureLibraryStatus"/>; fallback is never silent.
    /// </summary>
    public (string? UnityVersion, string? Architecture) SignatureKeying()
    {
        var version = Environment.UnityVersion;
        var arch = SignatureArchitecture;
        if (Options.HelperSignatures is { } library
            && Options.HelperSignaturesClosestFallback
            && version is not null)
        {
            var status = library.StatusFor(version, arch);
            if (status.ExactKeyEntries == 0 && status.ClosestUnityVersion is { } closest)
                return (closest, arch);
        }
        return (version, arch);
    }

    /// <summary>Loaded signature library keying status, or null when no library was supplied.</summary>
    public HelperSignatureLibraryStatus? SignatureLibraryStatus =>
        Options.HelperSignatures?.StatusFor(
            Environment.UnityVersion, SignatureArchitecture,
            Options.HelperSignaturesClosestFallback
            && SignatureKeying().UnityVersion != Environment.UnityVersion);
}
