using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.Json.Serialization;
using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Config;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Fingerprinting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Cli;

internal sealed record CliGameFiles(
    string Root,
    string? BinaryPath,
    string? MetadataPath,
    string? DataFolder,
    string? BackupFolder,
    string? LegacyAsmJsPath)
{
    public static CliGameFiles From(GameFiles f) =>
        new(f.Root, f.BinaryPath, f.MetadataPath, f.DataFolder, f.BackupFolder, f.LegacyAsmJsPath);
}

internal sealed record CliLoadOutput(
    string ModeLabel,
    CliGameFiles Files,
    MetadataStatistics s,
    GameEnvironment Environment,
    ToolchainInfo Toolchain);

internal sealed record CliInspectEntry(
    string Type,
    string? Method,
    ulong Rva,
    string View,
    string Text);

internal sealed record CliMetadataAssembly(
    string Name,
    string Version,
    int TypeCount,
    IReadOnlyList<string> References);

internal sealed record CliMetadataOutput(
    CliGameFiles Files,
    MetadataStatistics Statistics,
    IReadOnlyList<MetadataSectionReport> Sections,
    IReadOnlyList<CliMetadataAssembly> Assemblies);

internal sealed record CliPeOutput(
    PeHeaderInfo Headers,
    CpuArchitecture Architecture,
    IReadOnlyList<BinarySection> Sections,
    PeCodeViewInfo? CodeView,
    RichHeader? Rich,
    IReadOnlyList<PeImportModule> Imports,
    int Il2CppExports,
    int ExportCount,
    int RuntimeFunctions);

internal sealed record CliHelperEntry(
    string Rva,
    RuntimeHelperKind Kind,
    int CallSites,
    string Evidence);

internal sealed record CliEnableDebugOutput(
    string Path,
    IReadOnlyList<BootConfigChange> Changes,
    bool DryRun,
    IReadOnlyDictionary<string, string> Values);

internal sealed record CliHexHit(
    string Type,
    string Method,
    ulong Rva,
    long FileOffset,
    string File);

internal sealed record McpWorkspaceOutput(
    string path,
    string mode,
    string? unityVersion,
    string metadataVersion,
    string? architecture,
    string? format,
    string toolchain,
    bool substituteBcl,
    int assemblies,
    int types,
    int methods,
    int stringLiterals,
    int resolvedMethods,
    int genericInstances);

internal sealed record McpAssemblyItem(
    string name,
    string imageName,
    string version,
    int typeCount,
    IReadOnlyList<string> references);

internal sealed record McpTypeItem(
    string fullName,
    string displayName,
    string kind,
    string imageName,
    string token,
    int methodCount,
    int fieldCount);

internal sealed record McpMethodItem(
    string type,
    string imageName,
    string method,
    string signature,
    string access,
    bool isStatic,
    bool isVirtual,
    string token,
    string? rva);

internal sealed record McpStringItem(
    int index,
    string value);

internal sealed record McpFieldInspectItem(
    int ordinal,
    string name,
    string type,
    string token,
    string? offset);

internal sealed record McpPropertyInspectItem(
    string name,
    string? getter,
    string? setter,
    string token);

internal sealed record McpMethodInspectItem(
    string name,
    string signature,
    string access,
    bool isStatic,
    bool isVirtual,
    string returnType,
    string token,
    string? rva);

internal sealed record McpTypeInspectOutput(
    string fullName,
    string displayName,
    string @namespace,
    string kind,
    string imageName,
    string token,
    IReadOnlyList<string> genericParameters,
    IReadOnlyList<McpFieldInspectItem> fields,
    IReadOnlyList<McpPropertyInspectItem> properties,
    IReadOnlyList<McpMethodInspectItem> methods);

internal sealed record McpCallerItem(
    string callerType,
    string callerMethod,
    string callerSignature,
    string callerAssembly,
    string? callerRva,
    string callSiteRva,
    string kind,
    string? targetName);

internal sealed record McpFieldRefItem(
    string type,
    string method,
    string signature,
    string assembly,
    string? methodRva,
    string siteRva,
    string fieldOwner,
    string fieldName,
    bool isStatic,
    string kind);

internal sealed record McpStringRefItem(
    int stringIndex,
    string value,
    string type,
    string method,
    string signature,
    string assembly,
    string? methodRva,
    string siteRva);

[JsonSourceGenerationOptions(
    WriteIndented = true,
    IncludeFields = true,
    DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull,
    UseStringEnumConverter = true)]
[JsonSerializable(typeof(ExportSummary))]
[JsonSerializable(typeof(ExportCleanlinessReport))]
[JsonSerializable(typeof(DirtyFileEntry))]
[JsonSerializable(typeof(IReadOnlyList<DirtyFileEntry>))]
[JsonSerializable(typeof(ScriptExportSummary))]
[JsonSerializable(typeof(SerializationSummary))]
[JsonSerializable(typeof(AccuracyReport))]
[JsonSerializable(typeof(CensusReport))]
[JsonSerializable(typeof(CliLoadOutput))]
[JsonSerializable(typeof(List<CliInspectEntry>))]
[JsonSerializable(typeof(CliMetadataOutput))]
[JsonSerializable(typeof(CliPeOutput))]
[JsonSerializable(typeof(List<CliHelperEntry>))]
[JsonSerializable(typeof(CliEnableDebugOutput))]
[JsonSerializable(typeof(List<CliHexHit>))]
[JsonSerializable(typeof(List<McpCallerItem>))]
[JsonSerializable(typeof(List<McpFieldRefItem>))]
[JsonSerializable(typeof(List<McpStringRefItem>))]
internal sealed partial class CliJsonContext : JsonSerializerContext
{
    public static CliJsonContext Create() => new(new JsonSerializerOptions
    {
        WriteIndented = true,
        IncludeFields = true,
        Encoder = JavaScriptEncoder.UnsafeRelaxedJsonEscaping,
        DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull,
        Converters =
        {
            new JsonStringEnumConverter<DiagnosticSeverity>(),
            new JsonStringEnumConverter<DiagnosticCategory>(),
            new JsonStringEnumConverter<NativeCompiler>(),
            new JsonStringEnumConverter<CpuArchitecture>(),
            new JsonStringEnumConverter<RuntimeHelperKind>(),
        },
    });
}

internal sealed record McpCensusEvidenceItem(
    string assembly,
    string type,
    string signature,
    string? rva,
    string category,
    IReadOnlyList<string> reasonCodes,
    string? evidenceTarget,
    string? evidenceSiteRva,
    string? missingProof);

internal sealed record McpCensusOutput(
    int emptySilent,
    int methods,
    IReadOnlyDictionary<string, int> categoryCounts,
    IReadOnlyDictionary<string, int> intrinsicCounts,
    IReadOnlyDictionary<string, int> reasonCounts,
    LedgerTotals ledger,
    IReadOnlyList<McpCensusEvidenceItem> unresolved);

[JsonSourceGenerationOptions(
    WriteIndented = true,
    UseStringEnumConverter = true)]
[JsonSerializable(typeof(McpWorkspaceOutput))]
[JsonSerializable(typeof(List<McpAssemblyItem>))]
[JsonSerializable(typeof(List<McpTypeItem>))]
[JsonSerializable(typeof(List<McpMethodItem>))]
[JsonSerializable(typeof(List<McpStringItem>))]
[JsonSerializable(typeof(McpTypeInspectOutput))]
[JsonSerializable(typeof(List<McpCallerItem>))]
[JsonSerializable(typeof(List<McpFieldRefItem>))]
[JsonSerializable(typeof(List<McpStringRefItem>))]
[JsonSerializable(typeof(ExportSummary))]
[JsonSerializable(typeof(ExportCleanlinessReport))]
[JsonSerializable(typeof(DirtyFileEntry))]
[JsonSerializable(typeof(IReadOnlyList<DirtyFileEntry>))]
[JsonSerializable(typeof(ScriptExportSummary))]
[JsonSerializable(typeof(CensusReport))]
[JsonSerializable(typeof(McpCensusOutput))]
internal sealed partial class McpJsonContext : JsonSerializerContext;
