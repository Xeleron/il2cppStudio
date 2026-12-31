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

    [GeneratedRegex(@"(?<=\.)<>(?=[A-Za-z_])")]
    private static partial Regex GeneratedNestedTypeName();

    public static string Scrub(string code, string assembly, DecompilationErrorLog? log)
    {
        // Compiler-generated nested types print sanitized at declaration (__c);
        // a late-minted reference can still carry the raw <>c spelling.
        if (code.Contains(".<>", StringComparison.Ordinal))
            code = GeneratedNestedTypeName().Replace(code, "__");
        code = SuppressObsoleteErrorUses(code);
        if (!code.Contains("IL_", StringComparison.Ordinal) && !code.Contains("/*", StringComparison.Ordinal))
            return CompactPrintedOutput(code);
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
        return CompactPrintedOutput(sb.ToString());
    }

    [GeneratedRegex(@"^\s*// (?<annotation>Token: 0x[0-9A-F]{8} RID: \d+(?: RVA: 0x[0-9A-F]+(?: File Offset: 0x[0-9A-F]+)?| Offset: 0x[0-9A-F]+)?)\s*$")]
    private static partial Regex TokenAnnotationLine();

    /// <summary>
    /// Presentation compaction of printed C#: token/RVA/offset annotations move from
    /// their own line to a trailing comment on the declaration line they annotate
    /// (same information, no extra line), and blank lines collapse to at most one,
    /// with none directly after an opening brace or before a closing brace.
    /// Residue/provenance comments keep their own lines — they are the honesty
    /// surface. Lines inside a multiline literal or block comment are never
    /// moved, dropped, or appended to, so literal contents cannot change.
    /// </summary>
    internal static string CompactPrintedOutput(string code)
    {
        if (code.Length == 0) return code;
        var newline = code.Contains("\r\n", StringComparison.Ordinal) ? "\r\n" : "\n";
        var hadFinalNewline = code.EndsWith('\n');
        var lines = code.Replace("\r\n", "\n").Split('\n');
        var count = hadFinalNewline ? lines.Length - 1 : lines.Length;
        var scan = ScanLines(lines, count);

        var output = new List<string>(count);
        var pending = new List<string>();
        var attributeDepth = 0;
        for (var i = 0; i < count; i++)
        {
            var line = lines[i];
            if (!scan.ProtectedStart[i]
                && TokenAnnotationLine().Match(line) is { Success: true } annotation)
            {
                pending.Add(annotation.Groups["annotation"].Value);
                continue;
            }
            if (pending.Count > 0 && attributeDepth == 0 && IsDeclarationTarget(lines, scan, i))
            {
                line = AppendAnnotation(line, scan.LineCommentStart[i], pending);
                pending.Clear();
            }
            else if (pending.Count > 0 && attributeDepth == 0 && !IsSkippableBeforeDeclaration(lines, scan, i))
            {
                // No declaration line to carry the annotation (end of a block or
                // file): keep it on its own line rather than dropping evidence.
                foreach (var kept in pending) output.Add("// " + kept);
                pending.Clear();
            }
            if (pending.Count > 0 && !scan.ProtectedStart[i])
            {
                var codePart = scan.LineCommentStart[i] >= 0 ? line[..scan.LineCommentStart[i]] : line;
                if (attributeDepth > 0 || codePart.TrimStart().StartsWith('['))
                    attributeDepth = Math.Max(0, attributeDepth + BracketDelta(codePart));
            }
            output.Add(line);
        }
        foreach (var kept in pending) output.Add("// " + kept);

        var compacted = CollapseBlankLines(output);
        var result = string.Join(newline, compacted);
        if (hadFinalNewline && result.Length > 0) result += newline;
        return result;
    }

    private static bool IsSkippableBeforeDeclaration(string[] lines, LineScan scan, int i)
    {
        if (scan.ProtectedStart[i]) return false;
        var trimmed = lines[i].Trim();
        // Blank lines, residue comments and attribute lines may sit between an
        // annotation and its declaration; the annotation trails the declaration.
        return trimmed.Length == 0
            || trimmed.StartsWith("//", StringComparison.Ordinal)
            || trimmed.StartsWith("/*", StringComparison.Ordinal)
            || trimmed.StartsWith('[');
    }

    private static bool IsDeclarationTarget(string[] lines, LineScan scan, int i)
    {
        if (scan.ProtectedStart[i] || scan.ProtectedEnd[i]) return false;
        var trimmed = lines[i].Trim();
        if (trimmed.StartsWith('['))
        {
            // An attribute sharing its line with the declaration still carries it.
            var close = AttributeCloseIndex(trimmed);
            var rest = close >= 0 ? trimmed[(close + 1)..].TrimStart() : "";
            return rest.Length > 0 && !rest.StartsWith('[');
        }
        return trimmed.Length > 0
            && trimmed is not ("{" or "}")
            && !trimmed.StartsWith("//", StringComparison.Ordinal)
            && !trimmed.StartsWith("/*", StringComparison.Ordinal);
    }

    // Net '[' minus ']' on one line, ignoring brackets inside string/char
    // literals so an attribute argument like "[" cannot strand an annotation.
    private static int BracketDelta(string code)
    {
        var delta = 0;
        for (var i = 0; i < code.Length; i++)
        {
            var c = code[i];
            if (c == '[') delta++;
            else if (c == ']') delta--;
            else if (c is '"' or '\'') i = SkipLiteral(code, i);
        }
        return delta;
    }

    // Index of the ']' closing the attribute that starts the line, or -1.
    private static int AttributeCloseIndex(string trimmed)
    {
        var depth = 0;
        for (var i = 0; i < trimmed.Length; i++)
        {
            var c = trimmed[i];
            if (c == '[') depth++;
            else if (c == ']' && --depth == 0) return i;
            else if (c is '"' or '\'') i = SkipLiteral(trimmed, i);
        }
        return -1;
    }

    // Index of the closing quote of the literal starting at start (or the last
    // index when unterminated on this line); verbatim strings double quotes.
    private static int SkipLiteral(string code, int start)
    {
        var quote = code[start];
        var verbatim = quote == '"' && start > 0 && code[start - 1] == '@';
        for (var i = start + 1; i < code.Length; i++)
        {
            if (!verbatim && code[i] == '\\') i++;
            else if (code[i] == quote)
            {
                if (verbatim && i + 1 < code.Length && code[i + 1] == '"') i++;
                else return i;
            }
        }
        return code.Length - 1;
    }

    private static string AppendAnnotation(string line, int lineCommentStart, List<string> pending)
    {
        var annotation = string.Join(" | ", pending);
        var trimmedEnd = line.TrimEnd();
        // An existing line comment already owns the tail; join inside it so the
        // annotation stays visible and searchable instead of nesting a marker.
        return lineCommentStart >= 0
            ? trimmedEnd + " | " + annotation
            : trimmedEnd + " // " + annotation;
    }

    private static List<string> CollapseBlankLines(List<string> lines)
    {
        var scan = ScanLines(lines.ToArray(), lines.Count);
        var result = new List<string>(lines.Count);
        for (var i = 0; i < lines.Count; i++)
        {
            var line = lines[i];
            if (line.Trim().Length == 0 && !scan.ProtectedStart[i])
            {
                if (result.Count == 0) continue;
                if (result[^1].Trim().Length == 0) continue;
                var previous = CodePart(result[^1]).TrimEnd();
                if (previous.EndsWith('{')) continue;
                var next = NextNonBlank(lines, i + 1);
                if (next is null) continue;
                if (lines[next.Value].TrimStart().StartsWith('}')) continue;
            }
            result.Add(line);
        }
        if (result.Count > 0)
        {
            var resultScan = ScanLines(result.ToArray(), result.Count);
            while (result.Count > 0 && result[^1].Trim().Length == 0
                   && !resultScan.ProtectedStart[result.Count - 1])
                result.RemoveAt(result.Count - 1);
        }
        return result;
    }

    // The code before any trailing line comment, for brace checks on lines that
    // now carry a trailing annotation. Falls back to the whole line when the
    // comment position is not known for this (already rewritten) line list.
    private static string CodePart(string line)
    {
        var comment = line.IndexOf(" // Token:", StringComparison.Ordinal);
        return comment >= 0 ? line[..comment] : line;
    }

    private static int? NextNonBlank(List<string> lines, int start)
    {
        for (var i = start; i < lines.Count; i++)
            if (lines[i].Trim().Length > 0) return i;
        return null;
    }

    private sealed record LineScan(bool[] ProtectedStart, bool[] ProtectedEnd, int[] LineCommentStart);

    /// <summary>
    /// Marks lines that start or end inside a multiline literal (verbatim or raw
    /// string) or block comment, and records where each line's line comment
    /// starts. Only normal-state text is code; everything else is content.
    /// </summary>
    private static LineScan ScanLines(string[] lines, int count)
    {
        var protectedStart = new bool[count];
        var protectedEnd = new bool[count];
        var lineCommentStart = new int[count];
        Array.Fill(lineCommentStart, -1);
        var state = ScanState.Normal;
        var rawQuotes = 0;
        for (var i = 0; i < count; i++)
        {
            protectedStart[i] = state is ScanState.BlockComment or ScanState.VerbatimString or ScanState.RawString;
            var line = lines[i];
            for (var j = 0; j < line.Length; j++)
            {
                var c = line[j];
                switch (state)
                {
                    case ScanState.Normal:
                        if (c == '/' && j + 1 < line.Length && line[j + 1] == '/')
                        {
                            lineCommentStart[i] = j;
                            j = line.Length;
                        }
                        else if (c == '/' && j + 1 < line.Length && line[j + 1] == '*')
                        {
                            state = ScanState.BlockComment;
                            j++;
                        }
                        else if (c == '@' && j + 1 < line.Length && line[j + 1] == '"')
                        {
                            state = ScanState.VerbatimString;
                            j++;
                        }
                        else if (c == '"' )
                        {
                            var quotes = 0;
                            while (j + quotes < line.Length && line[j + quotes] == '"') quotes++;
                            if (quotes >= 3)
                            {
                                state = ScanState.RawString;
                                rawQuotes = quotes;
                                j += quotes - 1;
                            }
                            else
                            {
                                state = ScanState.String;
                                j += quotes - 1;
                                if (quotes == 2) state = ScanState.Normal; // empty string
                            }
                        }
                        else if (c == '\'')
                        {
                            state = ScanState.Char;
                        }
                        break;
                    case ScanState.BlockComment:
                        if (c == '*' && j + 1 < line.Length && line[j + 1] == '/')
                        {
                            state = ScanState.Normal;
                            j++;
                        }
                        break;
                    case ScanState.String:
                    case ScanState.Char:
                        if (c == '\\') j++;
                        else if (c == (state == ScanState.String ? '"' : '\'')) state = ScanState.Normal;
                        break;
                    case ScanState.VerbatimString:
                        if (c == '"')
                        {
                            if (j + 1 < line.Length && line[j + 1] == '"') j++;
                            else state = ScanState.Normal;
                        }
                        break;
                    case ScanState.RawString:
                        if (c == '"')
                        {
                            var quotes = 0;
                            while (j + quotes < line.Length && line[j + quotes] == '"') quotes++;
                            if (quotes >= rawQuotes)
                            {
                                state = ScanState.Normal;
                                j += quotes - 1;
                            }
                            else j += quotes - 1;
                        }
                        break;
                }
            }
            if (state is ScanState.String or ScanState.Char) state = ScanState.Normal;
            protectedEnd[i] = state is ScanState.BlockComment or ScanState.VerbatimString or ScanState.RawString;
        }
        return new LineScan(protectedStart, protectedEnd, lineCommentStart);
    }

    private enum ScanState { Normal, BlockComment, String, Char, VerbatimString, RawString }
}
