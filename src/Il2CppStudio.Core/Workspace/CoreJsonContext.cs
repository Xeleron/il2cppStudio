using System.Text.Json.Serialization;
using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Diagnostics;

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
public sealed partial class CoreJsonContext : JsonSerializerContext;
