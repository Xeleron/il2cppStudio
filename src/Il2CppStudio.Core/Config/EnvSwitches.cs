using System.Collections;

namespace Il2CppStudio.Core;

/// <summary>What an environment switch is for; drives listing, expiry and documentation.</summary>
public enum EnvSwitchKind
{
    /// <summary>Disables one recovery mechanism for bisection. Scaffolding, expires.</summary>
    KillSwitch,
    /// <summary>Enables diagnostic tracing or counters. Expires with its subsystem.</summary>
    Trace,
    /// <summary>Controls derived-data caching. A genuine user/agent lever, permanent.</summary>
    Cache,
    /// <summary>Operational setting (paths, budgets, modes). Permanent.</summary>
    Operational,
    /// <summary>Security boundary setting. Permanent, never a kill-switch.</summary>
    Security,
}

/// <summary>One registered environment switch. <see cref="Default"/> describes behaviour when
/// unset; <see cref="Expiry"/> is the removal condition, or null for permanent switches;
/// <see cref="Documented"/> marks the user-facing surface (the rest are internal bisection
/// switches, listed by the CLI <c>switches</c> command and the MCP <c>list_switches</c> tool).</summary>
public sealed record EnvSwitch(
    string Name,
    EnvSwitchKind Kind,
    string Purpose,
    string Default,
    string Owner,
    string AddedIn,
    string? Expiry,
    bool Documented);

/// <summary>One registry entry with its current state; see <see cref="EnvSwitches.Describe"/>.</summary>
public sealed record EnvSwitchState(EnvSwitch Switch, string State, bool NonDefault);

/// <summary>
/// The single registry of <c>IL2CPPSTUDIO_*</c> environment switches. Every read in the
/// codebase goes through here (a source-scan test bans direct reads and unregistered or
/// unused switches), so a typo'd switch name is caught by the unknown-name startup warning
/// instead of silently doing nothing, and the full switch surface is listable in one place.
///
/// Boolean semantics are uniform: a switch is on when set to a non-empty value other than
/// <c>0</c>, <c>false</c>, <c>no</c> or <c>off</c> (case-insensitive). This widens the old
/// per-site <c>== "1"</c> checks only for values other than <c>1</c>.
///
/// New switches must add a constant and a registry entry in the same commit, with
/// <see cref="EnvSwitch.AddedIn"/> naming the introducing commit or slice; entries that
/// predate the registry say <c>pre-registry</c>. Kill-switches and trace switches must
/// carry an expiry condition; they are bisection scaffolding, not features.
/// </summary>
public static class EnvSwitches
{
    public const string AllocTrace = "IL2CPPSTUDIO_ALLOC_TRACE";
    public const string BclCacheRoot = "IL2CPPSTUDIO_BCL_CACHE_ROOT";
    public const string BlockTrace = "IL2CPPSTUDIO_BLOCK_TRACE";
    public const string CacheDir = "IL2CPPSTUDIO_CACHE_DIR";
    public const string CacheRoot = "IL2CPPSTUDIO_CACHE_ROOT";
    public const string CaptureFirstChance = "IL2CPPSTUDIO_CAPTURE_FIRST_CHANCE";
    public const string CensusTrace = "IL2CPPSTUDIO_CENSUS_TRACE";
    public const string DaemonIdleSeconds = "IL2CPPSTUDIO_DAEMON_IDLE_SECONDS";
    public const string DecompileFailureTrace = "IL2CPPSTUDIO_DECOMPILE_FAILURE_TRACE";
    public const string DisabledPasses = "IL2CPPSTUDIO_DISABLED_PASSES";
    public const string EvidenceShadow = "IL2CPPSTUDIO_EVIDENCE_SHADOW";
    public const string ExportDegree = "IL2CPPSTUDIO_EXPORT_DEGREE";
    public const string Hxd = "IL2CPPSTUDIO_HXD";
    public const string LiftBudget = "IL2CPPSTUDIO_LIFT_BUDGET";
    public const string LiftBudgetBytes = "IL2CPPSTUDIO_LIFT_BUDGET_BYTES";
    public const string LiftTrace = "IL2CPPSTUDIO_LIFT_TRACE";
    public const string LogDir = "IL2CPPSTUDIO_LOG_DIR";
    public const string McpAllowedRoots = "IL2CPPSTUDIO_MCP_ALLOWED_ROOTS";
    public const string McpMaxResponseChars = "IL2CPPSTUDIO_MCP_MAX_RESPONSE_CHARS";
    public const string McpTimeoutSeconds = "IL2CPPSTUDIO_MCP_TIMEOUT_SECONDS";
    public const string NoArm64CallIdentity = "IL2CPPSTUDIO_NO_ARM64_CALL_IDENTITY";
    public const string NoArm64GuardHelpers = "IL2CPPSTUDIO_NO_ARM64_GUARD_HELPERS";
    public const string NoArm64RgctxGuard = "IL2CPPSTUDIO_NO_ARM64_RGCTX_GUARD";
    public const string NoArm64StructCopy = "IL2CPPSTUDIO_NO_ARM64_STRUCT_COPY";
    public const string NoArm64TypeTest = "IL2CPPSTUDIO_NO_ARM64_TYPE_TEST";
    public const string NoAstTransforms = "IL2CPPSTUDIO_NO_AST_TRANSFORMS";
    public const string NoAsyncReconstruction = "IL2CPPSTUDIO_NO_ASYNC_RECONSTRUCTION";
    public const string NoBarrierGenericAddress = "IL2CPPSTUDIO_NO_BARRIER_GENERIC_ADDRESS";
    public const string NoBoolArgumentRespell = "IL2CPPSTUDIO_NO_BOOL_ARGUMENT_RESPELL";
    public const string NoCache = "IL2CPPSTUDIO_NO_CACHE";
    public const string NoCastDepth = "IL2CPPSTUDIO_NO_CAST_DEPTH";
    public const string NoClassinitReturns = "IL2CPPSTUDIO_NO_CLASSINIT_RETURNS";
    public const string NoDaemon = "IL2CPPSTUDIO_NO_DAEMON";
    public const string NoDelegateCastForward = "IL2CPPSTUDIO_NO_DELEGATE_CAST_FORWARD";
    public const string NoDelegateGenericScope = "IL2CPPSTUDIO_NO_DELEGATE_GENERIC_SCOPE";
    public const string NoDelegateReturnBuffer = "IL2CPPSTUDIO_NO_DELEGATE_RETURN_BUFFER";
    public const string NoDelegateScalarForward = "IL2CPPSTUDIO_NO_DELEGATE_SCALAR_FORWARD";
    public const string NoErasedPlaceholderDrop = "IL2CPPSTUDIO_NO_ERASED_PLACEHOLDER_DROP";
    public const string NoEmptyCtorElide = "IL2CPPSTUDIO_NO_EMPTY_CTOR_ELIDE";
    public const string NoEvidenceShadow = "IL2CPPSTUDIO_NO_EVIDENCE_SHADOW";
    public const string NoExactBox = "IL2CPPSTUDIO_NO_EXACT_BOX";
    public const string NoExactKlassCast = "IL2CPPSTUDIO_NO_EXACT_KLASS_CAST";
    public const string NoFindEntryWrapper = "IL2CPPSTUDIO_NO_FINDENTRY_WRAPPER";
    public const string NoGenericMarkerOnly = "IL2CPPSTUDIO_NO_GENERIC_MARKER_ONLY";
    public const string NoGenericSpecCopy = "IL2CPPSTUDIO_NO_GENERIC_SPEC_COPY";
    public const string NoGenericSpecNorm = "IL2CPPSTUDIO_NO_GENERIC_SPEC_NORM";
    public const string NoGenericSpecRebind = "IL2CPPSTUDIO_NO_GENERIC_SPEC_REBIND";
    public const string NoGenericSpecRgctxChain = "IL2CPPSTUDIO_NO_GENERIC_SPEC_RGCTX_CHAIN";
    public const string NoGenericSpecSelf = "IL2CPPSTUDIO_NO_GENERIC_SPEC_SELF";
    public const string NoGlobalShortening = "IL2CPPSTUDIO_NO_GLOBAL_SHORTENING";
    public const string NoHandlerEmission = "IL2CPPSTUDIO_NO_HANDLER_EMISSION";
    public const string NoIcfArgEvidence = "IL2CPPSTUDIO_NO_ICF_ARG_EVIDENCE";
    public const string NoIfaceTailParam1 = "IL2CPPSTUDIO_NO_IFACE_TAIL_PARAM1";
    public const string NoIfaceTailParam2 = "IL2CPPSTUDIO_NO_IFACE_TAIL_PARAM2";
    public const string NoIteratorExtraction = "IL2CPPSTUDIO_NO_ITERATOR_EXTRACTION";
    public const string NoIteratorLangVersionGate = "IL2CPPSTUDIO_NO_ITERATOR_LANGVERSION_GATE";
    public const string NoLocalDominance = "IL2CPPSTUDIO_NO_LOCAL_DOMINANCE";
    public const string NoMultiClauseViability = "IL2CPPSTUDIO_NO_MULTI_CLAUSE_VIABILITY";
    public const string NoOrphanSlot = "IL2CPPSTUDIO_NO_ORPHAN_SLOT";
    public const string NoOverwrittenBytes = "IL2CPPSTUDIO_NO_OVERWRITTEN_BYTES";
    public const string NoPackedLanesEmit = "IL2CPPSTUDIO_NO_PACKED_LANES_EMIT";
    public const string NoPairedInitGuard = "IL2CPPSTUDIO_NO_PAIRED_INIT_GUARD";
    public const string NoPlaceTyped = "IL2CPPSTUDIO_NO_PLACE_TYPED";
    public const string NoPointerCas = "IL2CPPSTUDIO_NO_POINTER_CAS";
    public const string NoPointerLoad = "IL2CPPSTUDIO_NO_POINTER_LOAD";
    public const string NoPreparedTrees = "IL2CPPSTUDIO_NO_PREPARED_TREES";
    public const string NoPrimaryCtorMerge = "IL2CPPSTUDIO_NO_PRIMARY_CTOR_MERGE";
    public const string NoProvenNullLocal = "IL2CPPSTUDIO_NO_PROVEN_NULL_LOCAL";
    public const string NoRefNullCompare = "IL2CPPSTUDIO_NO_REF_NULL_COMPARE";
    public const string NoRgctxStackMarker = "IL2CPPSTUDIO_NO_RGCTX_STACK_MARKER";
    public const string NoSharedSetter = "IL2CPPSTUDIO_NO_SHARED_SETTER";
    public const string NoSlotWitness = "IL2CPPSTUDIO_NO_SLOT_WITNESS";
    public const string NoStaticClassKlassPlace = "IL2CPPSTUDIO_NO_STATIC_CLASS_KLASS_PLACE";
    public const string NoStackSplitting = "IL2CPPSTUDIO_NO_STACK_SPLITTING";
    public const string NoStructCopy = "IL2CPPSTUDIO_NO_STRUCT_COPY";
    public const string NoStructFullCoverage = "IL2CPPSTUDIO_NO_STRUCT_FULL_COVERAGE";
    public const string NoStructPackedChunk = "IL2CPPSTUDIO_NO_STRUCT_PACKED_CHUNK";
    public const string NoStructPhiCopy = "IL2CPPSTUDIO_NO_STRUCT_PHI_COPY";
    public const string NoTailFrame = "IL2CPPSTUDIO_NO_TAIL_FRAME";
    public const string NoThrowNullRespell = "IL2CPPSTUDIO_NO_THROW_NULL_RESPELL";
    public const string NoTypetestCoreElide = "IL2CPPSTUDIO_NO_TYPETEST_CORE_ELIDE";
    public const string NoTypetestDupTail = "IL2CPPSTUDIO_NO_TYPETEST_DUP_TAIL";
    public const string NoUnsafeAsRetarget = "IL2CPPSTUDIO_NO_UNSAFE_AS_RETARGET";
    public const string Pdbutil = "IL2CPPSTUDIO_PDBUTIL";
    public const string PerfLog = "IL2CPPSTUDIO_PERF_LOG";
    public const string Pkgextract = "IL2CPPSTUDIO_PKGEXTRACT";
    public const string PkgEkpfs = "IL2CPPSTUDIO_PKG_EKPFS";
    public const string ProfileExport = "IL2CPPSTUDIO_PROFILE_EXPORT";
    public const string RegCacheDir = "IL2CPPSTUDIO_REG_CACHE_DIR";
    public const string RequireSdkCompiler = "IL2CPPSTUDIO_REQUIRE_SDK_COMPILER";
    public const string ShapeCounters = "IL2CPPSTUDIO_SHAPE_COUNTERS";
    public const string SwitchKeys = "IL2CPPSTUDIO_SWITCH_KEYS";
    public const string TemplateMode = "IL2CPPSTUDIO_TEMPLATE_MODE";
    /// <summary>Every registered switch, ordered by name.</summary>
    public static IReadOnlyList<EnvSwitch> All { get; } =
    [
        new(AllocTrace, EnvSwitchKind.Trace, "Trace allocation-shape lifting decisions to stderr.", "trace off", "Lifting", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(BclCacheRoot, EnvSwitchKind.Operational, "Root holding exact per-Unity-version BCL assemblies as <root>/<version>/ (searched before closest-editor fallback).", "unset; installed editors only", "BCL references", "bcl-version-fallback", null, true),
        new(BlockTrace, EnvSwitchKind.Trace, "Trace lifted block structure to stderr.", "trace off", "Lifting", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(CacheDir, EnvSwitchKind.Cache, "Override the decompile cache directory.", "platform cache directory", "Decompilation cache", "pre-registry", null, true),
        new(CacheRoot, EnvSwitchKind.Cache, "Override the root directory for all derived-data caches.", "platform cache directory", "Workspace cache", "pre-registry", null, true),
        new(CaptureFirstChance, EnvSwitchKind.Trace, "Capture first-chance exceptions into the diagnostics log.", "trace off", "Diagnostics", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(CensusTrace, EnvSwitchKind.Trace, "Trace census checkpoint decisions to stderr.", "trace off", "Provenance census", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(DaemonIdleSeconds, EnvSwitchKind.Operational, "Default idle auto-shutdown timeout in seconds for the background daemon.", "600", "CLI daemon", "v2.6.0", null, true),
        new(DecompileFailureTrace, EnvSwitchKind.Trace, "Print the full stack of a guarded decompilation failure to stderr.", "trace off", "Decompilation", "declaration-shell fallback", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(DisabledPasses, EnvSwitchKind.Operational, "Comma-separated AST pass keys (Class.Method) to skip, for pass-interaction bisection.", "every pass runs", "Decompilation transforms", "pre-registry", null, true),
        new(EvidenceShadow, EnvSwitchKind.Trace, "Enable shared-evidence shadow fact production and decision differ (batches 0-3, places, calls and helpers by shape; no behaviour change either way).", "shadow off", "Evidence layer", "pr22-fix", "Remove once place binding, call dispatch and helper roles decide from facts and the shadow differ is retired for those families.", false),
        new(ExportDegree, EnvSwitchKind.Operational, "Override export parallelism degree.", "processor count", "Decompilation export", "pre-registry", null, true),
        new(Hxd, EnvSwitchKind.Operational, "Path to the hex editor executable used by the open-hex command.", "well-known install paths", "Workspace tools", "pre-registry", null, true),
        new(LiftBudget, EnvSwitchKind.Operational, "Override the per-method lift instruction budget.", "built-in budget", "Lifting", "pre-registry", null, false),
        new(LiftBudgetBytes, EnvSwitchKind.Operational, "Override the per-method lift byte budget.", "built-in budget", "Lifting", "pre-registry", null, false),
        new(LiftTrace, EnvSwitchKind.Trace, "Trace per-method lift progress to stderr.", "trace off", "Lifting", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(LogDir, EnvSwitchKind.Operational, "Override the diagnostics log directory.", "platform log directory", "Diagnostics", "pre-registry", null, true),
        new(McpAllowedRoots, EnvSwitchKind.Security, "Path-separator-separated roots the MCP server may read and write under.", "process working directory only", "MCP server", "pre-registry", null, true),
        new(McpMaxResponseChars, EnvSwitchKind.Operational, "Override the MCP per-tool response character cap.", "65536", "MCP server", "pre-registry", null, true),
        new(McpTimeoutSeconds, EnvSwitchKind.Operational, "Override the MCP per-tool timeout in seconds.", "300", "MCP server", "pre-registry", null, true),
        new(NoArm64CallIdentity, EnvSwitchKind.KillSwitch, "Disable ARM64 proven runtime-call identity recovery (string, type-object, class-from-type, intern and monitor helpers).", "mechanism enabled", "ARM64 lifting", "producer/call identity", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoArm64GuardHelpers, EnvSwitchKind.KillSwitch, "Disable ARM64 guard-helper body-shape recovery (null check, array store check and store).", "mechanism enabled", "ARM64 lifting", "guard helper body shapes", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoArm64RgctxGuard, EnvSwitchKind.KillSwitch, "Disable ARM64 generic-context initialisation guard elision.", "mechanism enabled", "ARM64 lifting", "rgctx guard", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoArm64StructCopy, EnvSwitchKind.KillSwitch, "Disable ARM64 bounded struct copy/zero recovery.", "mechanism enabled", "ARM64 lifting", "bounded struct copy", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoArm64TypeTest, EnvSwitchKind.KillSwitch, "Disable ARM64 inlined type-test recovery.", "mechanism enabled", "ARM64 lifting", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoAstTransforms, EnvSwitchKind.KillSwitch, "Print the raw syntax tree without AST transforms.", "mechanism enabled", "Decompilation", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoAsyncReconstruction, EnvSwitchKind.KillSwitch, "Disable single-await async method reconstruction.", "mechanism enabled", "Decompilation", "async reconstruction", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoBarrierGenericAddress, EnvSwitchKind.KillSwitch, "Disable generic-address write-barrier elision.", "mechanism enabled", "Lifting write barrier", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoBoolArgumentRespell, EnvSwitchKind.KillSwitch, "Disable respelling integral arguments in proven bool parameter slots.", "mechanism enabled", "Decompilation", "bool argument respell", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoCache, EnvSwitchKind.Cache, "Disable all derived-data caches (cold measurement).", "caches enabled", "Derived-data caches", "pre-registry", null, true),
        new(NoCastDepth, EnvSwitchKind.KillSwitch, "Disable cast-depth recovery in runtime-helper mapping.", "mechanism enabled", "Runtime helper mapping", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoClassinitReturns, EnvSwitchKind.KillSwitch, "Disable class-initializer return recovery.", "mechanism enabled", "Runtime helper mapping", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoDaemon, EnvSwitchKind.Operational, "Bypass any running background daemon and execute CLI commands in-process.", "daemon used when running", "CLI daemon", "v2.6.0", null, true),
        new(NoDelegateCastForward, EnvSwitchKind.KillSwitch, "Disable delegate cast forwarding.", "mechanism enabled", "Delegate dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoDelegateGenericScope, EnvSwitchKind.KillSwitch, "Disable delegate generic-scope recovery.", "mechanism enabled", "Delegate dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoDelegateReturnBuffer, EnvSwitchKind.KillSwitch, "Disable delegate return-buffer recovery.", "mechanism enabled", "Delegate dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoDelegateScalarForward, EnvSwitchKind.KillSwitch, "Disable delegate scalar forwarding.", "mechanism enabled", "Delegate dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoEmptyCtorElide, EnvSwitchKind.KillSwitch, "Disable empty init-constructor call elision.", "mechanism enabled", "Lifting", "empty ctor elide", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoErasedPlaceholderDrop, EnvSwitchKind.KillSwitch, "Disable erased generic placeholder argument dropping.", "mechanism enabled", "Decompilation", "erased placeholder drop", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoEvidenceShadow, EnvSwitchKind.KillSwitch, "Force-disable shared-evidence shadow fact production and decision differ even when IL2CPPSTUDIO_EVIDENCE_SHADOW is set.", "shadow off by default", "Evidence layer", "shared-evidence batches 0-3", "Remove once place binding, call dispatch and helper roles decide from facts and the shadow differ is retired for those families.", false),
        new(NoExactBox, EnvSwitchKind.KillSwitch, "Disable exact-box recovery.", "mechanism enabled", "Lifting expressions", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoExactKlassCast, EnvSwitchKind.KillSwitch, "Disable exact class-cast recovery.", "mechanism enabled", "Memory resolution", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoFindEntryWrapper, EnvSwitchKind.KillSwitch, "Disable dictionary FindEntry-to-ContainsKey wrapper recovery.", "mechanism enabled", "Decompilation", "dictionary wrapper recovery", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGenericMarkerOnly, EnvSwitchKind.KillSwitch, "Disable marker-only generic-spec attribution.", "mechanism enabled", "Generic-spec matching", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGenericSpecCopy, EnvSwitchKind.KillSwitch, "Disable inline generic-spec copy matching.", "mechanism enabled", "Generic-spec matching", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGenericSpecNorm, EnvSwitchKind.KillSwitch, "Disable generic-spec normalization in copy matching.", "mechanism enabled", "Generic-spec matching", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGenericSpecRebind, EnvSwitchKind.KillSwitch, "Disable call-site rebinding in generic-spec copy matching.", "mechanism enabled", "Generic-spec matching", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGenericSpecRgctxChain, EnvSwitchKind.KillSwitch, "Disable rgctx-chain generic-spec attribution.", "mechanism enabled", "Generic-spec matching", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGenericSpecSelf, EnvSwitchKind.KillSwitch, "Disable self-spec generic attribution.", "mechanism enabled", "Generic-spec matching", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoGlobalShortening, EnvSwitchKind.KillSwitch, "Disable dropping redundant global:: qualification.", "mechanism enabled", "Decompilation", "global qualification shortening", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoHandlerEmission, EnvSwitchKind.KillSwitch, "Disable exception-handler region emission recovery.", "mechanism enabled", "Lifting", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoIcfArgEvidence, EnvSwitchKind.KillSwitch, "Disable identical-code-folding argument evidence.", "mechanism enabled", "Call dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoIfaceTailParam1, EnvSwitchKind.KillSwitch, "Disable one-parameter interface tail-call recovery.", "mechanism enabled", "Call dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoIfaceTailParam2, EnvSwitchKind.KillSwitch, "Disable two-parameter interface tail-call recovery.", "mechanism enabled", "Call dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoIteratorExtraction, EnvSwitchKind.KillSwitch, "Disable extracting ref/unsafe iterator segments into a non-iterator helper below C# 13.", "mechanism enabled", "Decompilation", "iterator extraction", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoIteratorLangVersionGate, EnvSwitchKind.KillSwitch, "Disable declining iterator reconstruction whose body needs C# 13 ref/unsafe at a lower resolved language version.", "mechanism enabled", "Decompilation", "iterator langversion gate", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoLocalDominance, EnvSwitchKind.KillSwitch, "Disable local-dominance slot recovery.", "mechanism enabled", "Register tracking", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoMultiClauseViability, EnvSwitchKind.KillSwitch, "Disable multi-clause handler viability assessment.", "mechanism enabled", "Lifting", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoOrphanSlot, EnvSwitchKind.KillSwitch, "Disable orphan-slot recovery.", "mechanism enabled", "Register tracking", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoOverwrittenBytes, EnvSwitchKind.KillSwitch, "Disable overwritten-bytes store slicing.", "mechanism enabled", "Lifting", "overwritten bytes", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPackedLanesEmit, EnvSwitchKind.KillSwitch, "Disable packed-lane emission recovery.", "mechanism enabled", "Lifting expressions", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPairedInitGuard, EnvSwitchKind.KillSwitch, "Disable paired init-flag guard elision.", "mechanism enabled", "Lifting", "paired init guard", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPlaceTyped, EnvSwitchKind.KillSwitch, "Disable place-typed load/store recovery.", "mechanism enabled", "Memory resolution", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPointerCas, EnvSwitchKind.KillSwitch, "Disable pointer compare-and-swap recovery.", "mechanism enabled", "Instruction translation", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPointerLoad, EnvSwitchKind.KillSwitch, "Disable pointer-load recovery.", "mechanism enabled", "Operand reading", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPreparedTrees, EnvSwitchKind.KillSwitch, "Force the lazy syntax-tree path instead of prepared trees.", "mechanism enabled", "Decompilation", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoPrimaryCtorMerge, EnvSwitchKind.KillSwitch, "Disable merging a header primary constructor into a duplicate explicit constructor.", "mechanism enabled", "Decompilation", "primary ctor merge", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoProvenNullLocal, EnvSwitchKind.KillSwitch, "Disable proven-null spill-local recovery on ARM64.", "mechanism enabled", "ARM64 lifting", "proven-null spill locals", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoRefNullCompare, EnvSwitchKind.KillSwitch, "Disable reference null-compare recovery.", "mechanism enabled", "Lifting expressions", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoRgctxStackMarker, EnvSwitchKind.KillSwitch, "Disable rgctx stack-marker recovery.", "mechanism enabled", "Call dispatch", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoSharedSetter, EnvSwitchKind.KillSwitch, "Disable shared field-store recovery for folded setter bodies.", "mechanism enabled", "Call dispatch", "shared setter", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoSlotWitness, EnvSwitchKind.KillSwitch, "Disable slot-witness propagation over proven producers on ARM64.", "mechanism enabled", "ARM64 lifting", "slot witness propagation", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoStackSplitting, EnvSwitchKind.KillSwitch, "Disable stack-slot lifetime-web splitting.", "mechanism enabled", "Lifting", "stack splitting", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoStaticClassKlassPlace, EnvSwitchKind.KillSwitch, "Disable static-class descriptor static-fields place recovery.", "mechanism enabled", "lifting", "static-class klass place", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoStructCopy, EnvSwitchKind.KillSwitch, "Disable struct-copy recovery in runtime-helper mapping.", "mechanism enabled", "Runtime helper mapping", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoStructFullCoverage, EnvSwitchKind.KillSwitch, "Disable full-coverage struct reconstruction.", "mechanism enabled", "Lifting expressions", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoStructPackedChunk, EnvSwitchKind.KillSwitch, "Disable packed-chunk struct reconstruction.", "mechanism enabled", "Memory resolution", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoStructPhiCopy, EnvSwitchKind.KillSwitch, "Disable phi-copy struct-slot binding at joins.", "mechanism enabled", "Register tracking", "phi-copy struct-slot binding", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoTailFrame, EnvSwitchKind.KillSwitch, "Disable tail-frame dispatch recovery.", "mechanism enabled", "Lifting", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoThrowNullRespell, EnvSwitchKind.KillSwitch, "Disable respelling unreachable illegal throw operands to null after a proven native throw.", "mechanism enabled", "Decompilation", "throw null respell", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoTypetestCoreElide, EnvSwitchKind.KillSwitch, "Disable type-test core elision.", "mechanism enabled", "Type-test recovery", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoTypetestDupTail, EnvSwitchKind.KillSwitch, "Disable type-test duplicate-tail recovery.", "mechanism enabled", "Type-test recovery", "pre-registry", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(NoUnsafeAsRetarget, EnvSwitchKind.KillSwitch, "Disable the late sweep retargeting the first type argument of Unsafe.As to the proven storage type.", "mechanism enabled", "Decompilation", "unsafe as retarget", "Remove once the mechanism survives two gated slices with no regression blamed on it and no workflow sets it.", false),
        new(Pdbutil, EnvSwitchKind.Operational, "Path to the PDB utility executable used for public-symbol extraction.", "well-known install paths", "Backup symbols", "pre-registry", null, true),
        new(PerfLog, EnvSwitchKind.Trace, "Enable performance logging.", "trace off", "Diagnostics", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(Pkgextract, EnvSwitchKind.Operational, "Path to the package extractor executable.", "searched on PATH", "Workspace packages", "pre-registry", null, true),
        new(PkgEkpfs, EnvSwitchKind.Operational, "Package key material override for encrypted package extraction.", "none", "Workspace packages", "pre-registry", null, true),
        new(ProfileExport, EnvSwitchKind.Trace, "Profile export stages and report timings.", "trace off", "Decompilation export", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(RegCacheDir, EnvSwitchKind.Cache, "Override the registration cache directory.", "platform cache directory", "Registration cache", "pre-registry", null, true),
        new(RequireSdkCompiler, EnvSwitchKind.Operational, "Fail tests loudly when no SDK compiler is available (CI contract).", "tests skip without a compiler", "Tests", "pre-registry", null, true),
        new(ShapeCounters, EnvSwitchKind.Trace, "Enable residue-shape counters during census.", "trace off", "Diagnostics", "pre-registry", "Remove once the owning subsystem is quiet for two gated slices and no workflow sets it.", false),
        new(SwitchKeys, EnvSwitchKind.Operational, "Path to an external switch-keyset file.", "none", "Workspace", "pre-registry", null, true),
        new(TemplateMode, EnvSwitchKind.Operational, "Template preparation mode override (raw or pre) for measurement.", "full preparation", "Decompilation", "pre-registry", null, true),    ];

    private static readonly Dictionary<string, EnvSwitch> ByName =
        All.ToDictionary(s => s.Name, StringComparer.Ordinal);

    private static int _warnedUnknown;

    /// <summary>The registry entry for <paramref name="name"/>, or null when unregistered.</summary>
    public static EnvSwitch? Find(string name) => ByName.GetValueOrDefault(name);

    private static string Require(string name) =>
        ByName.ContainsKey(name)
            ? name
            : throw new ArgumentException(
                $"Unregistered environment switch '{name}'. Register it in EnvSwitches first.",
                nameof(name));

    /// <summary>Uniform boolean semantics: set, non-empty, and not an explicit off value.</summary>
    public static bool IsTruthy(string? value) =>
        !string.IsNullOrWhiteSpace(value)
        && !value.Trim().Equals("0", StringComparison.Ordinal)
        && !value.Trim().Equals("false", StringComparison.OrdinalIgnoreCase)
        && !value.Trim().Equals("no", StringComparison.OrdinalIgnoreCase)
        && !value.Trim().Equals("off", StringComparison.OrdinalIgnoreCase);

    private sealed class Snapshot
    {
        public readonly Dictionary<string, (string? Raw, bool IsOn)> Values;

        public Snapshot()
        {
            Values = new Dictionary<string, (string? Raw, bool IsOn)>(All.Count, StringComparer.Ordinal);
            for (var i = 0; i < All.Count; i++)
            {
                var name = All[i].Name;
                var raw = Environment.GetEnvironmentVariable(name);
                Values[name] = (raw, IsTruthy(raw));
            }
        }
    }

    private sealed class ScopeHandle : IDisposable
    {
        public void Dispose() => ActiveSnapshot.Value = null;
    }

    private sealed class NoOpScope : IDisposable
    {
        public static readonly NoOpScope Instance = new();
        public void Dispose() { }
    }

    private static readonly AsyncLocal<Snapshot?> ActiveSnapshot = new();
    private static readonly ScopeHandle ActiveScopeHandle = new();

    /// <summary>
    /// Captures all registered environment switches into an <see cref="AsyncLocal{T}"/> snapshot
    /// for the duration of the returned scope so hot lifting and transform loops avoid calling
    /// <see cref="Environment.GetEnvironmentVariable(string)"/> repeatedly. Nested scopes reuse
    /// the outer snapshot with zero allocation; disposing restores live environment reads.
    /// </summary>
    public static IDisposable BeginScope()
    {
        if (ActiveSnapshot.Value is not null)
            return NoOpScope.Instance;
        ActiveSnapshot.Value = new Snapshot();
        return ActiveScopeHandle;
    }

    /// <summary>Whether the registered boolean switch <paramref name="name"/> is on.</summary>
    public static bool IsOn(string name)
    {
        var snap = ActiveSnapshot.Value;
        if (snap is not null)
            return snap.Values.TryGetValue(name, out var entry)
                ? entry.IsOn
                : throw new ArgumentException(
                    $"Unregistered environment switch '{name}'. Register it in EnvSwitches first.",
                    nameof(name));
        return IsTruthy(Environment.GetEnvironmentVariable(Require(name)));
    }

    /// <summary>Raw value of the registered switch <paramref name="name"/>, or null when unset.</summary>
    public static string? GetValue(string name)
    {
        var snap = ActiveSnapshot.Value;
        if (snap is not null)
            return snap.Values.TryGetValue(name, out var entry)
                ? entry.Raw
                : throw new ArgumentException(
                    $"Unregistered environment switch '{name}'. Register it in EnvSwitches first.",
                    nameof(name));
        return Environment.GetEnvironmentVariable(Require(name));
    }

    /// <summary>Integer value of the registered switch, or <paramref name="fallback"/> when
    /// unset or unparseable. With <paramref name="requirePositive"/>, non-positive values also
    /// fall back.</summary>
    public static int GetInt(string name, int fallback, bool requirePositive = false) =>
        int.TryParse(GetValue(name), out var value) && (!requirePositive || value > 0)
            ? value
            : fallback;

    /// <summary>Long value of the registered switch, or <paramref name="fallback"/> when unset
    /// or unparseable.</summary>
    public static long GetLong(string name, long fallback) =>
        long.TryParse(GetValue(name), out var value) ? value : fallback;

    /// <summary>Names of <c>IL2CPPSTUDIO_*</c> variables present in the environment, sorted.
    /// Names only, never values, so provenance can record them safely.</summary>
    public static IReadOnlyList<string> PresentNames() =>
        Environment.GetEnvironmentVariables()
            .Cast<DictionaryEntry>()
            .Select(e => e.Key.ToString() ?? "")
            .Where(k => k.StartsWith("IL2CPPSTUDIO_", StringComparison.Ordinal))
            .OrderBy(k => k, StringComparer.Ordinal)
            .ToList();

    /// <summary>Present <c>IL2CPPSTUDIO_*</c> names with no registry entry: almost always a
    /// typo, since an unregistered name changes nothing.</summary>
    public static IReadOnlyList<string> UnknownNames() =>
        PresentNames().Where(k => !ByName.ContainsKey(k)).ToList();

    /// <summary>Registered switches whose current value differs from their default: boolean
    /// switches that are on, and value switches set to a non-empty value. Names only.</summary>
    public static IReadOnlyList<string> NonDefaultNames() =>
        All.Where(s => IsNonDefault(s, Environment.GetEnvironmentVariable(s.Name)))
            .Select(s => s.Name)
            .ToList();

    internal static bool IsBoolean(EnvSwitch entry) =>
        entry.Kind is EnvSwitchKind.KillSwitch or EnvSwitchKind.Trace
        || entry.Name == NoCache || entry.Name == NoDaemon || entry.Name == RequireSdkCompiler;

    internal static bool IsNonDefault(EnvSwitch entry, string? value) =>
        IsBoolean(entry) ? IsTruthy(value) : !string.IsNullOrWhiteSpace(value);

    /// <summary>Every registered switch with its current state (<c>on</c>/<c>off</c> for
    /// boolean switches, <c>set</c>/<c>unset</c> for value switches; values are never
    /// reported) and whether that state differs from the default.</summary>
    public static IReadOnlyList<EnvSwitchState> Describe() =>
        All.Select(entry =>
        {
            var value = Environment.GetEnvironmentVariable(entry.Name);
            var state = IsBoolean(entry)
                ? IsTruthy(value) ? "on" : "off"
                : string.IsNullOrWhiteSpace(value) ? "unset" : "set";
            return new EnvSwitchState(entry, state, IsNonDefault(entry, value));
        }).ToList();

    /// <summary>Warns once per process, to <paramref name="writer"/> (stderr by default),
    /// listing unknown <c>IL2CPPSTUDIO_*</c> names present in the environment. Names only;
    /// never fails. Returns the unknown names.</summary>
    public static IReadOnlyList<string> WarnUnknownOnce(TextWriter? writer = null)
    {
        var unknown = UnknownNames();
        if (unknown.Count > 0 && Interlocked.Exchange(ref _warnedUnknown, 1) == 0)
        {
            (writer ?? Console.Error).WriteLine(
                $"warning: unknown environment switch(es) ignored: {string.Join(", ", unknown)}. " +
                "Run the switches command for the registered list.");
        }
        return unknown;
    }
}
