using System.Text.Json.Serialization;
using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Plugins;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Core.Workspace;

[JsonSourceGenerationOptions(
    WriteIndented = true,
    IncludeFields = true,
    DefaultIgnoreCondition = JsonIgnoreCondition.WhenWritingNull,
    UseStringEnumConverter = true)]
[JsonSerializable(typeof(SerializationSummary))]
[JsonSerializable(typeof(List<ExportedResource>))]
[JsonSerializable(typeof(IReadOnlyList<ExportedResource>))]
[JsonSerializable(typeof(Dictionary<string, string>))]
[JsonSerializable(typeof(List<ExportedStringLiteral>))]
[JsonSerializable(typeof(MetadataReport))]
[JsonSerializable(typeof(ExportSummary))]
[JsonSerializable(typeof(ExportCleanlinessReport))]
[JsonSerializable(typeof(DirtyFileEntry))]
[JsonSerializable(typeof(IReadOnlyList<DirtyFileEntry>))]
[JsonSerializable(typeof(IReadOnlyList<Diagnostic>))]
[JsonSerializable(typeof(List<Diagnostic>))]
[JsonSerializable(typeof(AccuracyReport))]
[JsonSerializable(typeof(ScriptExportSummary))]
[JsonSerializable(typeof(Il2CppScriptJson))]
[JsonSerializable(typeof(ScriptMethodEntry))]
[JsonSerializable(typeof(ScriptStringEntry))]
[JsonSerializable(typeof(ScriptMetadataEntry))]
[JsonSerializable(typeof(ScriptMetadataMethodEntry))]
[JsonSerializable(typeof(IReadOnlyList<ScriptMethodEntry>))]
[JsonSerializable(typeof(IReadOnlyList<ScriptStringEntry>))]
[JsonSerializable(typeof(IReadOnlyList<ScriptMetadataEntry>))]
[JsonSerializable(typeof(IReadOnlyList<ScriptMetadataMethodEntry>))]
[JsonSerializable(typeof(IReadOnlyList<ulong>))]
[JsonSerializable(typeof(StringLiteralJsonEntry))]
[JsonSerializable(typeof(List<StringLiteralJsonEntry>))]
[JsonSerializable(typeof(CensusReport))]
[JsonSerializable(typeof(CensusBaseline))]
[JsonSerializable(typeof(List<EvidenceCard>))]
[JsonSerializable(typeof(ValidateResult))]
[JsonSerializable(typeof(DeclsSummary))]
[JsonSerializable(typeof(InteropSummary))]
[JsonSerializable(typeof(ControlledWriteResult))]
[JsonSerializable(typeof(List<NameMapEntry>))]
[JsonSerializable(typeof(List<OutputFormat>))]
[JsonSerializable(typeof(List<Processor>))]
public sealed partial class CoreJsonContext : JsonSerializerContext;
