namespace Il2CppStudio.Core.Workspace;

/// <summary>One user-facing feature and the exact CLI invocation that performs it.</summary>
public sealed record CliCommandEntry(
    string Id,
    string Title,
    bool AvailableInGui,
    string Template);

/// <summary>
/// Catalogue mapping features to their exact CLI command. The GUI uses it for features it does
/// not implement itself: instead of a dead end, it shows the precise command (with the current
/// game folder / output paths substituted and quoted) so the user can run it in a terminal.
/// Templates use <c>{game}</c>, <c>{out}</c>, <c>{assembly}</c>, <c>{type}</c> and
/// <c>{export}</c>, <c>{census}</c> and <c>{method}</c> placeholders; unknown placeholders are left visible rather than guessed.
/// </summary>
public static class CliCommandCatalog
{
    public static IReadOnlyList<CliCommandEntry> Entries { get; } =
    [
        new("export-all", "Export all assemblies (C#, IL, headers, census)", true,
            "il2cppstudio load {game} --export-all {out}"),
        new("export-assembly", "Export one assembly", true,
            "il2cppstudio load {game} --export-all {out} --assembly {assembly}"),
        new("export-checkpoint-resume", "Resumable whole-game export (checkpoint/resume)", false,
            "il2cppstudio load {game} --export-all {out} --checkpoint --resume"),
        new("census", "Reconstruction census with reason codes and ledger", false,
            "il2cppstudio census {game} --out {out}"),
        new("validate", "Validate an export tree (syntax vs binding, strict mode)", false,
            "il2cppstudio validate {export} --strict"),
        new("decls", "Fast declaration dump (signatures, offsets, RVAs)", false,
            "il2cppstudio decls {game} --out {out}"),
        new("interop", "RE interop export (script.json, static fields, headers)", false,
            "il2cppstudio interop {game} --out {out}"),
        new("diff-split", "Diff-friendly per-type split of an export", false,
            "il2cppstudio diff-split {export} --out {out}"),
        new("dll-census", "Census rebuilt/stub DLL bodies", false,
            "il2cppstudio dll-census {export}"),
        new("evidence-cards", "Bounded evidence cards for residue-bearing methods", false,
            "il2cppstudio evidence-cards {census}"),
        new("inspect", "Inspect one type/method (cpp|il|csharp)", true,
            "il2cppstudio inspect {game} --type {type} --view csharp"),
        new("helpers", "Runtime-helper identification with evidence", false,
            "il2cppstudio helpers {game}"),
        new("xrefs", "Cross-references (callers, fields, string literals)", false,
            "il2cppstudio xrefs {game} --type {type} --method {method}"),
        new("export-scripts", "IDA Pro / Ghidra annotation scripts", true,
            "il2cppstudio export-scripts {game} --out {out}"),
        new("mcp", "MCP server (stdio)", false,
            "il2cppstudio mcp"),
    ];

    public static CliCommandEntry? Find(string id) =>
        Entries.FirstOrDefault(e => string.Equals(e.Id, id, StringComparison.Ordinal));

    /// <summary>Features the GUI does not implement; each must be shown with its CLI command.</summary>
    public static IReadOnlyList<CliCommandEntry> MissingFromGui =>
        Entries.Where(e => !e.AvailableInGui).ToList();

    /// <summary>
    /// Substitutes placeholders with quoted values. A value is quoted when it contains
    /// whitespace or quote characters; embedded quotes are backslash-escaped and the
    /// result is meant to be reviewed before running, like any shown command.
    /// </summary>
    public static string Format(CliCommandEntry entry, IReadOnlyDictionary<string, string> values)
    {
        var result = entry.Template;
        foreach (var (key, value) in values)
            result = result.Replace("{" + key + "}", Quote(value), StringComparison.Ordinal);
        return result;
    }

    public static string Quote(string value)
    {
        if (value.Length > 0 && value.All(c => !char.IsWhiteSpace(c) && c is not ('"' or '\'' or ';' or '&' or '|' or '$' or '`')))
            return value;
        return "\"" + value.Replace("\"", "\\\"", StringComparison.Ordinal) + "\"";
    }
}
