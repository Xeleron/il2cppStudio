using System.Collections.Concurrent;
using System.Globalization;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Workspace;

/// <summary>Summary of a single exported file that still contains one or more blocking native escapes.</summary>
public sealed record DirtyFileEntry(
    string RelativePath,
    int BlockingEscapes,
    int DirtyMethods,
    int TotalMethods,
    bool IsUnityScript);

/// <summary>
/// AOT-safe cleanliness and Unity-readiness summary computed during export.
/// <para>
/// Denominator definitions:
/// <list type="bullet">
/// <item><c>TotalMethods</c>: concrete methods, constructors, static constructors, finalizers, operators,
/// conversion operators, and property/indexer/event accessors (<c>get</c>, <c>set</c>, <c>init</c>, <c>add</c>,
/// <c>remove</c>) that have a body (<c>{ ... }</c> or expression-bodied <c>=&gt; ...;</c>). Excludes abstract,
/// extern, and interface declarations without bodies, auto-accessors (<c>get;</c>/<c>set;</c>/<c>init;</c>),
/// fields, delegates, and field-like events.</item>
/// <item><c>TotalFiles</c>: exported non-substituted C# type files (excluding generated infrastructure such as
/// <c>Il2CppStudio.Native.cs</c> and <c>AssemblyInfo.cs</c>).</item>
/// <item><c>TotalUnityScripts</c>: subset of <c>TotalFiles</c> whose top-level type derives from
/// <c>UnityEngine.MonoBehaviour</c> or <c>UnityEngine.ScriptableObject</c> according to the metadata/registration model.</item>
/// </list>
/// Blocking escapes are <c>NativeIntrinsics.Asm</c>, <c>NativeIntrinsics.CallNative</c>, <c>NativeIntrinsics.Stmt</c>,
/// <c>[CoroutineNotReconstructed]</c> (or an unreconstructed <c>*d__N : IEnumerator</c> <c>MoveNext</c>), and
/// placeholder <c>throw null;</c> (excluding valid <c>throw;</c>, <c>throw ex;</c>, and <c>throw new ...;</c>).
/// Pure methods/files are clean and also contain zero <c>NativeIntrinsics.</c> references.
/// </para>
/// </summary>
public sealed record ExportCleanlinessReport(
    int CleanMethods,
    int PureMethods,
    int TotalMethods,
    int CleanFiles,
    int PureFiles,
    int TotalFiles,
    int CleanUnityScripts,
    int PureUnityScripts,
    int TotalUnityScripts,
    IReadOnlyList<DirtyFileEntry> TopDirtyFiles)
{
    public double CleanMethodsPercent => Percent(CleanMethods, TotalMethods);
    public double PureMethodsPercent => Percent(PureMethods, TotalMethods);
    public double CleanFilesPercent => Percent(CleanFiles, TotalFiles);
    public double PureFilesPercent => Percent(PureFiles, TotalFiles);
    public double CleanUnityScriptsPercent => Percent(CleanUnityScripts, TotalUnityScripts);
    public double PureUnityScriptsPercent => Percent(PureUnityScripts, TotalUnityScripts);

    public static double Percent(int numerator, int denominator) =>
        denominator <= 0 ? 100.0 : (numerator * 100.0) / denominator;

    public IReadOnlyList<string> FormatSummaryLines()
    {
        var lines = new List<string>(7);
        var unityPart = TotalUnityScripts > 0
            ? string.Create(CultureInfo.InvariantCulture,
                $"Unity Scripts {CleanUnityScripts}/{TotalUnityScripts} ({CleanUnityScriptsPercent:F1}%), Pure {PureUnityScripts}/{TotalUnityScripts} ({PureUnityScriptsPercent:F1}%)")
            : "Unity Scripts 0/0";
        lines.Add(string.Create(CultureInfo.InvariantCulture,
            $"Cleanliness: Methods {CleanMethods}/{TotalMethods} ({CleanMethodsPercent:F1}%), Pure {PureMethods}/{TotalMethods} ({PureMethodsPercent:F1}%) | Files {CleanFiles}/{TotalFiles} ({CleanFilesPercent:F1}%), Pure {PureFiles}/{TotalFiles} ({PureFilesPercent:F1}%) | {unityPart}"));
        if (TotalFiles > CleanFiles && TopDirtyFiles.Count > 0)
        {
            lines.Add("Top files needing cleanup:");
            for (var i = 0; i < TopDirtyFiles.Count; i++)
            {
                var f = TopDirtyFiles[i];
                var tag = f.IsUnityScript ? " [UnityScript]" : "";
                lines.Add(string.Create(CultureInfo.InvariantCulture,
                    $"  {i + 1}. {f.RelativePath} ({f.BlockingEscapes} {(f.BlockingEscapes == 1 ? "escape" : "escapes")}, {f.DirtyMethods}/{f.TotalMethods} dirty methods){tag}"));
            }
        }
        return lines;
    }
}

/// <summary>Per-file cleanliness result produced by <see cref="ExportCleanlinessAnalyzer.AnalyzeSource"/>.</summary>
public readonly record struct FileCleanliness(
    int CleanMethods,
    int PureMethods,
    int TotalMethods,
    int BlockingEscapes,
    bool IsClean,
    bool IsPure);

/// <summary>Thread-safe accumulator populated while exported C# text is already in memory.</summary>
public sealed class ExportCleanlinessAccumulator
{
    private readonly ConcurrentDictionary<string, (FileCleanliness Result, bool IsUnityScript)> _entries =
        new(OperatingSystem.IsLinux() ? StringComparer.Ordinal : StringComparer.OrdinalIgnoreCase);

    public void Record(string relativePath, string csharpSource, bool isUnityScript)
    {
        var fileName = Path.GetFileName(relativePath);
        if (fileName.Equals("Il2CppStudio.Native.cs", StringComparison.OrdinalIgnoreCase)
            || fileName.Equals("AssemblyInfo.cs", StringComparison.OrdinalIgnoreCase))
            return;

        var normalized = relativePath.Replace('\\', '/');
        var result = ExportCleanlinessAnalyzer.AnalyzeSource(csharpSource);
        _entries[normalized] = (result, isUnityScript);
    }

    public ExportCleanlinessReport Build(int topCount = 5)
    {
        var cleanMethods = 0;
        var pureMethods = 0;
        var totalMethods = 0;
        var cleanFiles = 0;
        var pureFiles = 0;
        var totalFiles = 0;
        var cleanUnityScripts = 0;
        var pureUnityScripts = 0;
        var totalUnityScripts = 0;
        List<DirtyFileEntry>? dirty = null;

        foreach (var (relativePath, (result, isUnityScript)) in _entries)
        {
            cleanMethods += result.CleanMethods;
            pureMethods += result.PureMethods;
            totalMethods += result.TotalMethods;
            totalFiles++;
            if (result.IsClean) cleanFiles++;
            if (result.IsPure) pureFiles++;
            if (isUnityScript)
            {
                totalUnityScripts++;
                if (result.IsClean) cleanUnityScripts++;
                if (result.IsPure) pureUnityScripts++;
            }
            if (!result.IsClean && topCount > 0)
            {
                (dirty ??= []).Add(new DirtyFileEntry(
                    relativePath,
                    result.BlockingEscapes,
                    result.TotalMethods - result.CleanMethods,
                    result.TotalMethods,
                    isUnityScript));
            }
        }

        IReadOnlyList<DirtyFileEntry> dirtyList = dirty is { Count: > 0 }
            ? dirty
                .OrderByDescending(f => f.BlockingEscapes)
                .ThenBy(f => f.RelativePath, StringComparer.Ordinal)
                .Take(topCount)
                .ToList()
            : [];
        return new ExportCleanlinessReport(
            cleanMethods, pureMethods, totalMethods,
            cleanFiles, pureFiles, totalFiles,
            cleanUnityScripts, pureUnityScripts, totalUnityScripts,
            dirtyList);
    }
}

/// <summary>
/// Allocation-light, AOT-safe C# scanner and metadata inheritance classifier for export cleanliness metrics.
/// </summary>
public static class ExportCleanlinessAnalyzer
{
    private const string NativeIntrinsicsPrefix = "NativeIntrinsics";
    private const string CoroutineMarker = "CoroutineNotReconstructed";

    private enum ScopeKind
    {
        Root,
        Namespace,
        Type,
        StateMachineType,
        PropertyOrEvent,
        MethodBody,
        OtherBlock,
    }

    private readonly struct StringFrame(bool verbatim, int rawQuoteCount, int braceDepth)
    {
        public readonly bool Verbatim = verbatim;
        public readonly int RawQuoteCount = rawQuoteCount;
        public int BraceDepth { get; init; } = braceDepth;
    }

    /// <summary>
    /// Builds a lookup table indexed by <see cref="TypeModel.Index"/> indicating whether each type strictly derives
    /// from <c>UnityEngine.MonoBehaviour</c> or <c>UnityEngine.ScriptableObject</c>.
    /// </summary>
    public static bool[] BuildUnityScriptLookup(Il2CppWorkspace ws)
    {
        var types = ws.Model.Types;
        var result = new bool[types.Count];
        if (ws.Registration is null || types.Count == 0) return result;

        var state = new byte[types.Count]; // 0 = unvisited, 1 = false, 2 = true, 3 = visiting
        var reg = ws.Registration;
        var names = ws.Names;
        var defs = ws.Metadata.TypeDefinitions;

        bool IsUnityScript(int idx)
        {
            if ((uint)idx >= (uint)types.Count || (uint)idx >= (uint)defs.Length) return false;
            var cached = state[idx];
            if (cached == 2) return true;
            if (cached is 1 or 3) return false;

            state[idx] = 3;
            var answer = false;
            var parentIdx = defs[idx].ParentIndex;
            if (parentIdx >= 0 && reg.TryGetType(parentIdx, out var parentType))
            {
                var parentDef = names.ResolveTypeDefIndex(parentType);
                if ((uint)parentDef < (uint)types.Count)
                {
                    var parentFull = types[parentDef].FullName;
                    answer = parentFull is "UnityEngine.MonoBehaviour" or "UnityEngine.ScriptableObject"
                        || IsUnityScript(parentDef);
                }
            }
            state[idx] = answer ? (byte)2 : (byte)1;
            result[idx] = answer;
            return answer;
        }

        for (var i = 0; i < types.Count; i++)
        {
            if (state[i] == 0) IsUnityScript(i);
        }
        return result;
    }

    /// <summary>
    /// Scans decompiled C# source text in a single pass, skipping comments/strings for code tokens while still
    /// detecting <c>[CoroutineNotReconstructed]</c> in comments or attributes and unreconstructed coroutine state machines.
    /// </summary>
    public static FileCleanliness AnalyzeSource(string source)
    {
        if (string.IsNullOrEmpty(source))
            return new FileCleanliness(0, 0, 0, 0, IsClean: true, IsPure: true);

        var span = source.AsSpan();
        var n = span.Length;

        var scopes = new List<ScopeKind>(16) { ScopeKind.Root };
        var interpStack = new List<StringFrame>(4);

        var totalMethods = 0;
        var cleanMethods = 0;
        var pureMethods = 0;
        var fileBlocking = 0;
        var fileHasNative = false;

        var inMethod = false;
        var methodExprBodied = false;
        var methodExprParenDepth = 0;
        var methodExprBracketDepth = 0;
        var methodBlocking = 0;
        var methodHasNative = false;
        var pendingBlockingAttr = false;

        // Lightweight declaration-header tracking since the last ';', '{', or '}'.
        var headerHasNamespace = false;
        var headerHasTypeDecl = false;
        var headerHasParen = false;
        var headerHasAssign = false;
        var headerHasColon = false;
        var headerAfterWhere = false;
        var headerHasIEnumerator = false;
        var headerTypeNameStart = -1;
        var headerTypeNameLen = 0;
        var headerExpectTypeName = false;
        var headerLastIdentStart = -1;
        var headerLastIdentLen = 0;
        var headerParenDepth = 0;
        var headerBracketDepth = 0;
        var headerAngleDepth = 0;

        void ResetHeader()
        {
            headerHasNamespace = false;
            headerHasTypeDecl = false;
            headerHasParen = false;
            headerHasAssign = false;
            headerHasColon = false;
            headerAfterWhere = false;
            headerHasIEnumerator = false;
            headerTypeNameStart = -1;
            headerTypeNameLen = 0;
            headerExpectTypeName = false;
            headerLastIdentStart = -1;
            headerLastIdentLen = 0;
            headerParenDepth = 0;
            headerBracketDepth = 0;
            headerAngleDepth = 0;
        }

        void RecordBlocking()
        {
            fileBlocking++;
            if (inMethod) methodBlocking++;
            else pendingBlockingAttr = true;
        }

        void RecordNative(bool isBlocking)
        {
            fileHasNative = true;
            if (inMethod) methodHasNative = true;
            if (isBlocking) RecordBlocking();
        }

        void BeginMethod(bool isExprBodied, ScopeKind enclosingScope, ReadOnlySpan<char> src)
        {
            totalMethods++;
            inMethod = true;
            methodExprBodied = isExprBodied;
            methodExprParenDepth = 0;
            methodExprBracketDepth = 0;
            methodBlocking = 0;
            methodHasNative = false;

            if (pendingBlockingAttr)
            {
                methodBlocking++;
                pendingBlockingAttr = false;
            }

            if (enclosingScope == ScopeKind.StateMachineType
                && headerLastIdentStart >= 0
                && src.Slice(headerLastIdentStart, headerLastIdentLen).SequenceEqual("MoveNext"))
            {
                fileBlocking++;
                methodBlocking++;
            }
        }

        void EndMethod()
        {
            if (methodBlocking == 0)
            {
                cleanMethods++;
                if (!methodHasNative) pureMethods++;
            }
            inMethod = false;
            methodExprBodied = false;
            methodBlocking = 0;
            methodHasNative = false;
        }

        var i = 0;
        while (i < n)
        {
            var c = span[i];

            // Preprocessor directive at line start.
            if (c == '#' && IsStartOfLine(span, i))
            {
                while (i < n && span[i] != '\n') i++;
                continue;
            }

            // Single-line comment.
            if (c == '/' && i + 1 < n && span[i + 1] == '/')
            {
                var start = i + 2;
                i += 2;
                while (i < n && span[i] != '\n') i++;
                if (span.Slice(start, i - start).Contains(CoroutineMarker, StringComparison.Ordinal))
                    RecordBlocking();
                continue;
            }

            // Block comment.
            if (c == '/' && i + 1 < n && span[i + 1] == '*')
            {
                var start = i + 2;
                i += 2;
                while (i + 1 < n && !(span[i] == '*' && span[i + 1] == '/')) i++;
                var end = i < n ? i : n;
                if (span.Slice(start, end - start).Contains(CoroutineMarker, StringComparison.Ordinal))
                    RecordBlocking();
                i = i + 1 < n ? i + 2 : n;
                continue;
            }

            // Char literal.
            if (c == '\'')
            {
                i++;
                while (i < n)
                {
                    if (span[i] == '\\') { i += 2; continue; }
                    if (span[i] == '\'') { i++; break; }
                    i++;
                }
                continue;
            }

            // String literals (regular, verbatim, interpolated, raw).
            if (c == '"' || c == '$' || (c == '@' && i + 1 < n && (span[i + 1] == '"' || span[i + 1] == '$')))
            {
                var interpolated = false;
                var verbatim = false;
                var p = i;
                while (p < n && (span[p] == '$' || span[p] == '@'))
                {
                    if (span[p] == '$') interpolated = true;
                    if (span[p] == '@') verbatim = true;
                    p++;
                }
                if (p < n && span[p] == '"')
                {
                    var quotes = 0;
                    while (p + quotes < n && span[p + quotes] == '"') quotes++;
                    i = p + quotes;

                    if (quotes >= 3)
                    {
                        // Raw string literal (""" ... """).
                        i = SkipRawString(span, i, quotes, interpolated, out var hitInterp);
                        if (hitInterp) interpStack.Add(new StringFrame(verbatim: true, rawQuoteCount: quotes, braceDepth: 0));
                    }
                    else if (quotes == 2)
                    {
                        // Empty string literal "".
                    }
                    else if (interpolated)
                    {
                        i = SkipQuotedString(span, i, verbatim, interpolated: true, out var hitInterp);
                        if (hitInterp) interpStack.Add(new StringFrame(verbatim, rawQuoteCount: 0, braceDepth: 0));
                    }
                    else
                    {
                        i = SkipQuotedString(span, i, verbatim, interpolated: false, out _);
                    }
                    continue;
                }
            }

            // Braces inside an active interpolated string expression.
            if (interpStack.Count > 0)
            {
                var topIdx = interpStack.Count - 1;
                var frame = interpStack[topIdx];
                if (c == '{')
                {
                    interpStack[topIdx] = frame with { BraceDepth = frame.BraceDepth + 1 };
                    i++;
                    continue;
                }
                if (c == '}')
                {
                    if (frame.BraceDepth > 0)
                    {
                        interpStack[topIdx] = frame with { BraceDepth = frame.BraceDepth - 1 };
                        i++;
                        continue;
                    }
                    // Resume the enclosing interpolated string literal.
                    interpStack.RemoveAt(topIdx);
                    i++;
                    if (frame.RawQuoteCount >= 3)
                    {
                        i = SkipRawString(span, i, frame.RawQuoteCount, interpolated: true, out var hitInterp);
                        if (hitInterp) interpStack.Add(frame with { BraceDepth = 0 });
                    }
                    else
                    {
                        i = SkipQuotedString(span, i, frame.Verbatim, interpolated: true, out var hitInterp);
                        if (hitInterp) interpStack.Add(frame with { BraceDepth = 0 });
                    }
                    continue;
                }
            }

            var currentScope = scopes[^1];

            // Track delimiters for header / expression-bodied method parsing.
            if (c == '(')
            {
                if (inMethod && methodExprBodied) methodExprParenDepth++;
                else if (currentScope is ScopeKind.Root or ScopeKind.Namespace or ScopeKind.Type or ScopeKind.StateMachineType or ScopeKind.PropertyOrEvent)
                {
                    if (headerParenDepth == 0 && !headerHasAssign && !headerHasColon && !headerAfterWhere)
                        headerHasParen = true;
                    headerParenDepth++;
                }
                i++;
                continue;
            }
            if (c == ')')
            {
                if (inMethod && methodExprBodied && methodExprParenDepth > 0) methodExprParenDepth--;
                else if (headerParenDepth > 0) headerParenDepth--;
                i++;
                continue;
            }
            if (c == '[')
            {
                if (inMethod && methodExprBodied) methodExprBracketDepth++;
                else headerBracketDepth++;
                i++;
                continue;
            }
            if (c == ']')
            {
                if (inMethod && methodExprBodied && methodExprBracketDepth > 0) methodExprBracketDepth--;
                else if (headerBracketDepth > 0) headerBracketDepth--;
                i++;
                continue;
            }

            // Expression-bodied arrow `=>`.
            if (c == '=' && i + 1 < n && span[i + 1] == '>')
            {
                if (!inMethod && headerParenDepth == 0 && headerBracketDepth == 0 && !headerHasAssign)
                {
                    if (currentScope is ScopeKind.Type or ScopeKind.StateMachineType)
                    {
                        BeginMethod(isExprBodied: true, currentScope, span);
                        ResetHeader();
                    }
                    else if (currentScope == ScopeKind.PropertyOrEvent
                        && headerLastIdentStart >= 0
                        && IsAccessorKeyword(span.Slice(headerLastIdentStart, headerLastIdentLen)))
                    {
                        BeginMethod(isExprBodied: true, currentScope, span);
                        ResetHeader();
                    }
                }
                i += 2;
                continue;
            }

            if (c == '=' && !inMethod && headerParenDepth == 0 && headerBracketDepth == 0)
            {
                var prev = i > 0 ? span[i - 1] : '\0';
                var next = i + 1 < n ? span[i + 1] : '\0';
                if (next != '=' && prev is not ('!' or '<' or '>' or '='))
                    headerHasAssign = true;
                i++;
                continue;
            }

            if (c == ':' && !inMethod && headerParenDepth == 0 && headerBracketDepth == 0)
            {
                if (i + 1 < n && span[i + 1] == ':')
                {
                    i += 2;
                    continue;
                }
                headerHasColon = true;
                i++;
                continue;
            }

            if (c == '<' && !inMethod && currentScope is ScopeKind.Root or ScopeKind.Namespace or ScopeKind.Type or ScopeKind.StateMachineType && headerParenDepth == 0 && headerBracketDepth == 0)
            {
                headerAngleDepth++;
                i++;
                continue;
            }
            if (c == '>' && !inMethod && headerAngleDepth > 0 && headerParenDepth == 0 && headerBracketDepth == 0)
            {
                headerAngleDepth--;
                i++;
                continue;
            }

            if (c == '{')
            {
                ScopeKind nextScope;
                if (inMethod)
                {
                    nextScope = ScopeKind.OtherBlock;
                }
                else if (headerHasNamespace && !headerHasAssign)
                {
                    nextScope = ScopeKind.Namespace;
                }
                else if (headerHasTypeDecl && !headerHasAssign && !headerHasParen)
                {
                    var isStateMachine = headerHasIEnumerator
                        && headerTypeNameStart >= 0
                        && IsStateMachineTypeName(span.Slice(headerTypeNameStart, headerTypeNameLen));
                    nextScope = isStateMachine ? ScopeKind.StateMachineType : ScopeKind.Type;
                    pendingBlockingAttr = false;
                }
                else if (currentScope is ScopeKind.Type or ScopeKind.StateMachineType)
                {
                    if (!headerHasAssign && headerHasParen)
                    {
                        BeginMethod(isExprBodied: false, currentScope, span);
                        nextScope = ScopeKind.MethodBody;
                    }
                    else if (!headerHasAssign && !headerHasParen && headerLastIdentStart >= 0)
                    {
                        nextScope = ScopeKind.PropertyOrEvent;
                        pendingBlockingAttr = false;
                    }
                    else
                    {
                        nextScope = ScopeKind.OtherBlock;
                    }
                }
                else if (currentScope == ScopeKind.PropertyOrEvent)
                {
                    if (!headerHasAssign && headerLastIdentStart >= 0
                        && IsAccessorKeyword(span.Slice(headerLastIdentStart, headerLastIdentLen)))
                    {
                        BeginMethod(isExprBodied: false, currentScope, span);
                        nextScope = ScopeKind.MethodBody;
                    }
                    else
                    {
                        nextScope = ScopeKind.OtherBlock;
                    }
                }
                else
                {
                    nextScope = ScopeKind.OtherBlock;
                }

                scopes.Add(nextScope);
                ResetHeader();
                i++;
                continue;
            }

            if (c == '}')
            {
                if (scopes.Count > 1)
                {
                    var popped = scopes[^1];
                    scopes.RemoveAt(scopes.Count - 1);
                    if (popped == ScopeKind.MethodBody)
                        EndMethod();
                }
                ResetHeader();
                i++;
                continue;
            }

            if (c == ';')
            {
                if (inMethod && methodExprBodied && methodExprParenDepth == 0 && methodExprBracketDepth == 0)
                {
                    EndMethod();
                }
                else if (!inMethod && currentScope is ScopeKind.Type or ScopeKind.StateMachineType or ScopeKind.PropertyOrEvent or ScopeKind.Namespace or ScopeKind.Root)
                {
                    // File-scoped namespace, field, abstract/extern declaration, or auto-accessor.
                    pendingBlockingAttr = false;
                }
                ResetHeader();
                i++;
                continue;
            }

            // Identifiers & keywords.
            if (IsIdentStart(c))
            {
                var start = i;
                i++;
                while (i < n && IsIdentPart(span[i])) i++;
                var ident = span.Slice(start, i - start);

                if (ident.SequenceEqual(NativeIntrinsicsPrefix) && i < n && span[i] == '.')
                {
                    var mStart = i + 1;
                    var mEnd = mStart;
                    while (mEnd < n && IsIdentPart(span[mEnd])) mEnd++;
                    var member = span.Slice(mStart, mEnd - mStart);
                    var isBlocking = member.SequenceEqual("Asm")
                        || member.SequenceEqual("CallNative")
                        || member.SequenceEqual("Stmt");
                    RecordNative(isBlocking);
                    i = mEnd;
                    continue;
                }

                if (ident.SequenceEqual(CoroutineMarker))
                {
                    RecordBlocking();
                    continue;
                }

                if (ident.SequenceEqual("throw") && IsThrowNullSemicolon(span, i))
                {
                    RecordBlocking();
                    continue;
                }

                if (!inMethod && headerParenDepth == 0 && headerBracketDepth == 0)
                {
                    if (currentScope is ScopeKind.Root or ScopeKind.Namespace or ScopeKind.Type or ScopeKind.StateMachineType)
                    {
                        if (ident.SequenceEqual("namespace"))
                        {
                            headerHasNamespace = true;
                        }
                        else if (!headerHasAssign && !headerAfterWhere && !headerHasColon && !headerHasParen
                            && ident is "class" or "struct" or "interface" or "enum" or "record")
                        {
                            headerHasTypeDecl = true;
                            headerExpectTypeName = true;
                        }
                        else if (headerExpectTypeName)
                        {
                            headerTypeNameStart = start;
                            headerTypeNameLen = i - start;
                            headerExpectTypeName = false;
                        }
                        else if (ident.SequenceEqual("where"))
                        {
                            headerAfterWhere = true;
                        }
                        else if (headerHasColon && !headerAfterWhere && ident.SequenceEqual("IEnumerator"))
                        {
                            headerHasIEnumerator = true;
                        }
                    }

                    if (!headerHasColon && !headerAfterWhere && headerAngleDepth == 0)
                    {
                        headerLastIdentStart = start;
                        headerLastIdentLen = i - start;
                    }
                }
                continue;
            }

            i++;
        }

        if (inMethod)
            EndMethod();

        var isClean = fileBlocking == 0;
        var isPure = isClean && !fileHasNative;
        return new FileCleanliness(cleanMethods, pureMethods, totalMethods, fileBlocking, isClean, isPure);
    }

    private static bool IsStartOfLine(ReadOnlySpan<char> s, int index)
    {
        for (var j = index - 1; j >= 0; j--)
        {
            var ch = s[j];
            if (ch == '\n' || ch == '\r') return true;
            if (!char.IsWhiteSpace(ch)) return false;
        }
        return true;
    }

    private static int SkipQuotedString(ReadOnlySpan<char> s, int i, bool verbatim, bool interpolated, out bool hitInterpolation)
    {
        hitInterpolation = false;
        var n = s.Length;
        while (i < n)
        {
            var ch = s[i];
            if (verbatim)
            {
                if (ch == '"')
                {
                    if (i + 1 < n && s[i + 1] == '"') { i += 2; continue; }
                    return i + 1;
                }
            }
            else
            {
                if (ch == '\\') { i += 2; continue; }
                if (ch == '"') return i + 1;
            }
            if (interpolated && ch == '{')
            {
                if (i + 1 < n && s[i + 1] == '{') { i += 2; continue; }
                hitInterpolation = true;
                return i + 1;
            }
            i++;
        }
        return n;
    }

    private static int SkipRawString(ReadOnlySpan<char> s, int i, int quotes, bool interpolated, out bool hitInterpolation)
    {
        hitInterpolation = false;
        var n = s.Length;
        while (i < n)
        {
            var ch = s[i];
            if (ch == '"')
            {
                var run = 0;
                while (i + run < n && s[i + run] == '"') run++;
                if (run >= quotes) return i + run;
                i += run;
                continue;
            }
            if (interpolated && ch == '{')
            {
                if (i + 1 < n && s[i + 1] == '{') { i += 2; continue; }
                hitInterpolation = true;
                return i + 1;
            }
            i++;
        }
        return n;
    }

    private static bool IsThrowNullSemicolon(ReadOnlySpan<char> s, int i)
    {
        i = SkipTrivia(s, i);
        if (i + 4 > s.Length || !s.Slice(i, 4).SequenceEqual("null")) return false;
        var afterNull = i + 4;
        if (afterNull < s.Length && IsIdentPart(s[afterNull])) return false;
        afterNull = SkipTrivia(s, afterNull);
        return afterNull < s.Length && s[afterNull] == ';';
    }

    private static int SkipTrivia(ReadOnlySpan<char> s, int i)
    {
        var n = s.Length;
        while (i < n)
        {
            var ch = s[i];
            if (char.IsWhiteSpace(ch)) { i++; continue; }
            if (ch == '/' && i + 1 < n && s[i + 1] == '/')
            {
                i += 2;
                while (i < n && s[i] != '\n') i++;
                continue;
            }
            if (ch == '/' && i + 1 < n && s[i + 1] == '*')
            {
                i += 2;
                while (i + 1 < n && !(s[i] == '*' && s[i + 1] == '/')) i++;
                i = i + 1 < n ? i + 2 : n;
                continue;
            }
            break;
        }
        return i;
    }

    private static bool IsAccessorKeyword(ReadOnlySpan<char> ident) =>
        ident is "get" or "set" or "init" or "add" or "remove";

    private static bool IsStateMachineTypeName(ReadOnlySpan<char> name)
    {
        // Matches compiler-generated `<Method>d__N` or escaped `_Method_d__N`.
        var idx = name.LastIndexOf("d__", StringComparison.Ordinal);
        if (idx <= 1 || idx + 3 >= name.Length) return false;
        for (var j = idx + 3; j < name.Length; j++)
            if (!char.IsAsciiDigit(name[j])) return false;
        return (name[0] == '<' && name[idx - 1] == '>')
            || (name[0] == '_' && name[idx - 1] == '_');
    }

    private static bool IsIdentStart(char c) => c == '_' || c == '@' || char.IsLetter(c);
    private static bool IsIdentPart(char c) => c == '_' || char.IsLetterOrDigit(c);
}
