using System.Text;

namespace Il2CppStudio.Core.Provenance;

/// <summary>One original → sanitized identifier mapping. <see cref="Scope"/> is the
/// declaring scope (assembly, namespace or type full name) collisions were resolved in.</summary>
public sealed record NameMapEntry(string Scope, string Original, string Sanitized, bool Changed);

/// <summary>
/// Deterministic C# identifier sanitisation for names that come from metadata and may be
/// hostile: reserved keywords, leading digits, control/unicode punctuation, generic arity
/// suffixes (<c>Foo`1</c>), empty names. The same input always produces the same output on
/// every OS and run; collisions inside one scope get stable numeric suffixes assigned in
/// ordinal order of the original names, and every mapping is recorded in a name map so the
/// original identity is never lost. This covers the surfaces Il2CppStudio prints itself
/// (declaration dump, interop exports, diff split); decompiled bodies already escape
/// identifiers through the printer and are syntax-checked by the compile gate.
/// </summary>
public static class NameSanitizer
{
    private static readonly HashSet<string> Keywords = new(StringComparer.Ordinal)
    {
        "abstract", "as", "base", "bool", "break", "byte", "case", "catch", "char",
        "checked", "class", "const", "continue", "decimal", "default", "delegate", "do",
        "double", "else", "enum", "event", "explicit", "extern", "false", "finally",
        "fixed", "float", "for", "foreach", "goto", "if", "implicit", "in", "int",
        "interface", "internal", "is", "lock", "long", "namespace", "new", "null",
        "object", "operator", "out", "override", "params", "private", "protected",
        "public", "readonly", "ref", "return", "sbyte", "sealed", "short", "sizeof",
        "stackalloc", "static", "string", "struct", "switch", "this", "throw", "true",
        "try", "typeof", "uint", "ulong", "unchecked", "unsafe", "ushort", "using",
        "virtual", "void", "volatile", "while",
    };

    /// <summary>True when <paramref name="name"/> is already a legal, non-keyword C# identifier.</summary>
    public static bool IsLegalIdentifier(string? name)
    {
        if (string.IsNullOrEmpty(name) || Keywords.Contains(name)) return false;
        if (!IsStart(name[0])) return false;
        for (var i = 1; i < name.Length; i++)
            if (!IsPart(name[i])) return false;
        return true;
    }

    /// <summary>
    /// Sanitizes one identifier. Invalid characters become <c>_</c> (arity backtick becomes
    /// <c>_</c> too, so <c>Foo`1</c> → <c>Foo_1</c>), a leading digit gains a <c>_</c> prefix,
    /// an empty/all-invalid name becomes <c>_</c>, and a reserved keyword is escaped with
    /// <c>@</c> exactly as the C# printer does. Unicode letters are kept (legal in C#).
    /// </summary>
    public static string SanitizeIdentifier(string? name)
    {
        if (string.IsNullOrEmpty(name)) return "_";
        var sb = new StringBuilder(name.Length + 1);
        foreach (var c in name)
            sb.Append(IsPart(c) ? c : '_');
        var s = sb.ToString();
        if (!IsStart(s[0])) s = "_" + s;
        if (Keywords.Contains(s)) s = "@" + s;
        return s;
    }

    /// <summary>Sanitizes each dotted segment of a namespace (empty stays empty).</summary>
    public static string SanitizeNamespace(string? ns)
    {
        if (string.IsNullOrEmpty(ns)) return "";
        return string.Join(".", ns.Split('.').Select(SanitizeIdentifier));
    }

    private static bool IsStart(char c) => c == '_' || char.IsLetter(c);
    private static bool IsPart(char c) => c == '_' || char.IsLetterOrDigit(c);
}

/// <summary>
/// Builds a deterministic name map: entries are resolved in ordinal (scope, original)
/// order, so the map depends only on the set of names, never on discovery order.
/// </summary>
public sealed class NameMapBuilder
{
    private readonly List<(string Scope, string Original)> _pending = [];
    private readonly HashSet<(string, string)> _pendingSet = [];
    private readonly Dictionary<(string, string), string> _resolved = [];
    private readonly Lock _gate = new();

    public void Add(string scope, string original)
    {
        lock (_gate)
        {
            if (!_resolved.ContainsKey((scope, original)) && _pendingSet.Add((scope, original)))
                _pending.Add((scope, original));
        }
    }

    /// <summary>Resolves all pending names and returns the sanitized form of one of them.</summary>
    public string Resolve(string scope, string original)
    {
        lock (_gate)
        {
            if (_resolved.TryGetValue((scope, original), out var existing))
                return existing;
        }
        Add(scope, original);
        Flush();
        lock (_gate) return _resolved[(scope, original)];
    }

    public IReadOnlyList<NameMapEntry> Entries
    {
        get
        {
            Flush();
            lock (_gate) return _resolved
                .Select(kv => new NameMapEntry(kv.Key.Item1, kv.Key.Item2, kv.Value,
                    !string.Equals(kv.Key.Item2, kv.Value, StringComparison.Ordinal)))
                .OrderBy(e => e.Scope, StringComparer.Ordinal)
                .ThenBy(e => e.Original, StringComparer.Ordinal)
                .ToList();
        }
    }

    private void Flush()
    {
        lock (_gate)
        {
        if (_pending.Count == 0) return;
        var usedByScope = new Dictionary<string, HashSet<string>>(StringComparer.Ordinal);
        foreach (var (scope, sanitized) in _resolved.Select(kv => (kv.Key.Item1, kv.Value)))
        {
            if (!usedByScope.TryGetValue(scope, out var set))
                usedByScope[scope] = set = new HashSet<string>(StringComparer.Ordinal);
            set.Add(sanitized);
        }
        foreach (var (scope, original) in _pending
                     .OrderBy(p => p.Scope, StringComparer.Ordinal)
                     .ThenBy(p => p.Original, StringComparer.Ordinal))
        {
            if (!usedByScope.TryGetValue(scope, out var used))
                usedByScope[scope] = used = new HashSet<string>(StringComparer.Ordinal);
            var baseName = NameSanitizer.SanitizeIdentifier(original);
            var candidate = baseName;
            for (var n = 2; !used.Add(candidate); n++)
                candidate = $"{baseName}_{n}";
            _resolved[(scope, original)] = candidate;
        }
        _pending.Clear();
        _pendingSet.Clear();
        }
    }
}
