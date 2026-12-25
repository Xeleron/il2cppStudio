using System.Text;
using System.Text.RegularExpressions;

namespace Il2CppStudio.Core.Decompilation;

/// <summary>
/// Removes decompiler diagnostics from C# output (stack type warnings such as <c>//IL_007e: Expected I, but got I8</c>,
/// <c>/*Error near IL_…*/</c>) and reports each one to the error log with the member it belongs to.
/// </summary>
public static partial class OutputScrubber
{
    [GeneratedRegex(@"^\s*//\s*IL_[0-9A-Fa-f]{4}:.*$")]
    private static partial Regex IlWarningLine();

    [GeneratedRegex(@"/\*\s*(?:Error|Warning)[^*]*\*/")]
    private static partial Regex InlineError();

    [GeneratedRegex(@"^\s*// Token: 0x[0-9A-F]{8} RID: \d+(?: RVA: (?<rva>0x[0-9A-F]+))?")]
    private static partial Regex TokenLine();

    [GeneratedRegex(@"\[Obsolete\([^\]]*,\s*true\)\]")]
    private static partial Regex ObsoleteErrorAttribute();

    [GeneratedRegex(@"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:;|=|\(|\{)")]
    private static partial Regex DeclaredName();

    /// <summary>
    /// A member declared obsolete-as-error in metadata can still be used by
    /// reconstructed code in the same file (the native body does use it).
    /// Suppress only that diagnostic, only in that file, with the reason
    /// stated — the declaration and the use both stay visible. Uses in other
    /// files are not covered and remain binding errors rather than being
    /// silently rewritten.
    /// </summary>
    internal static string SuppressObsoleteErrorUses(string code)
    {
        if (!code.Contains("Obsolete(", StringComparison.Ordinal)) return code;
        var lines = code.Split('\n');
        for (var i = 0; i < lines.Length; i++)
        {
            if (!ObsoleteErrorAttribute().IsMatch(lines[i])) continue;
            // The declaration follows the attribute (possibly after more attributes).
            for (var j = i + 1; j < Math.Min(i + 4, lines.Length); j++)
            {
                var decl = lines[j].Trim();
                if (decl.Length == 0 || decl.StartsWith('[') || decl.StartsWith("//", StringComparison.Ordinal)) continue;
                var name = DeclaredName().Matches(decl).FirstOrDefault()?.Groups[1].Value;
                if (name is null) break;
                var uses = Regex.Matches(code, $@"\b{Regex.Escape(name)}\b").Count;
                if (uses > 1)
                {
                    // A pragma cannot suppress obsolete-as-error, so downgrade
                    // this declaration to warning-only and say so in place;
                    // the attribute and every use stay visible.
                    var downgraded = ObsoleteErrorAttribute().Replace(lines[i],
                        m => m.Value.Replace(", true)", ")").Replace(",true)", ")"), 1);
                    var indent = lines[i][..(lines[i].Length - lines[i].TrimStart().Length)];
                    lines[i] = indent
                        + "// Metadata marks this member obsolete-as-error; reconstructed code in this file uses it,\n"
                        + indent + "// so the attribute is printed warning-only to keep the use binding.\n"
                        + downgraded;
                    return string.Join("\n", lines);
                }
                break;
            }
        }
        return code;
    }

    public static string Scrub(string code, string assembly, DecompilationErrorLog? log)
    {
        code = SuppressObsoleteErrorUses(code);
        if (!code.Contains("IL_", StringComparison.Ordinal) && !code.Contains("/*", StringComparison.Ordinal))
            return code;
        // Span line walk with substring prefilters: the regexes only run on
        // lines that can match them, and untouched lines are appended without
        // allocating a string per line. Output is identical to the naive walk.
        var sb = new StringBuilder(code.Length);
        string member = "<type>";
        string? rva = null;
        var awaitingDeclaration = false;
        var rest = code.AsSpan();
        while (true)
        {
            var newline = rest.IndexOf('\n');
            var raw = newline < 0 ? rest : rest[..newline];
            var line = raw.TrimEnd('\r');
            if (line.Contains("// Token:", StringComparison.Ordinal)
                && TokenLine().Match(line.ToString()) is { Success: true } tm)
            {
                rva = tm.Groups["rva"].Success ? tm.Groups["rva"].Value : null;
                awaitingDeclaration = true;
            }
            else if (awaitingDeclaration)
            {
                var trimmed = line.Trim();
                if (trimmed.Length > 0 && !trimmed.StartsWith("//") && !trimmed.StartsWith("["))
                {
                    member = trimmed.ToString();
                    awaitingDeclaration = false;
                }
            }

            if (line.Contains("IL_", StringComparison.Ordinal) && IlWarningLine().IsMatch(line.ToString()))
            {
                log?.Add(assembly, "DecompilerWarning", member, rva,
                    line.Trim().TrimStart('/').Trim().ToString(),
                    "Removed from C# output; the decompiler inserted an implicit conversion to continue.");
            }
            else if (line.Contains("/*", StringComparison.Ordinal))
            {
                var cleaned = InlineError().Replace(line.ToString(), m =>
                {
                    log?.Add(assembly, "DecompilerError", member, rva, m.Value, "Comment removed from C# output.");
                    return "";
                });
                sb.Append(cleaned).Append('\n');
            }
            else
            {
                sb.Append(line).Append('\n');
            }
            if (newline < 0) break;
            rest = rest[(newline + 1)..];
        }
        return sb.ToString();
    }
}
