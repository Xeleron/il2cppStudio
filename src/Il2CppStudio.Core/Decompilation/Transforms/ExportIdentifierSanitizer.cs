using System.Collections.Concurrent;
using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;
using System.Text;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Resolver;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public enum SanitizedKind
{
    Namespace,
    Type,
    TypeParameter,
    Method,
    Property,
    Event,
    Field,
    Parameter,
    Local,
}

public readonly record struct SanitizedNameEntry(
    SanitizedKind Kind,
    string Original,
    string Sanitized,
    string Scope);

/// <summary>
/// Deterministic, export-only identifier sanitization state shared across every type in an export.
/// Never mutates metadata or stub assemblies; only exported <c>.cs</c> ASTs and file paths are rewritten.
/// Identical original identifiers map identically across files, runs, overrides, and interface implementations.
/// </summary>
public sealed class ExportSanitizationContext
{
    private readonly HashSet<string> _exportedAssemblies = new(StringComparer.OrdinalIgnoreCase);
    private readonly Dictionary<(SanitizedKind Kind, string Original), string> _precomputed = new();
    private readonly Dictionary<SanitizedKind, HashSet<string>> _reservedLegal = new();
    private readonly Dictionary<SanitizedKind, HashSet<string>> _usedSanitized = new();
    private readonly HashSet<string> _knownNamespaces = new(StringComparer.Ordinal);
    private readonly HashSet<string> _externalMemberNames = new(StringComparer.Ordinal);
    private readonly HashSet<string> _exportedDirtyMemberNames = new(StringComparer.Ordinal);
    private readonly ConcurrentDictionary<SanitizedNameEntry, byte> _recorded = new();
    private readonly ConcurrentDictionary<(Guid Module, int Token, SanitizedKind Kind), string> _metadataNames = new();
    private readonly ConcurrentDictionary<(SanitizedKind Kind, string Original), string> _dynamicCache = new();

    private ExportSanitizationContext() { }

    /// <summary>Builds a deterministic context over the exported assemblies of a workspace.</summary>
    public static ExportSanitizationContext Build(Il2CppWorkspace ws, IReadOnlyList<AssemblyModel> exportedAssemblies)
    {
        var ctx = new ExportSanitizationContext();
        var pending = new Dictionary<SanitizedKind, HashSet<string>>();
        foreach (SanitizedKind kind in Enum.GetValues<SanitizedKind>())
        {
            ctx._reservedLegal[kind] = new HashSet<string>(StringComparer.Ordinal);
            ctx._usedSanitized[kind] = new HashSet<string>(StringComparer.Ordinal);
            pending[kind] = new HashSet<string>(StringComparer.Ordinal);
        }

        void AddName(SanitizedKind kind, string? raw, bool stripArity = false)
        {
            if (string.IsNullOrEmpty(raw)) return;
            var name = stripArity ? StripGenericArity(raw) : raw;
            if (string.IsNullOrEmpty(name)) return;
            if (ExportIdentifierSanitizer.IsSpecialPreservedName(name)) return;
            if (ExportIdentifierSanitizer.NeedsSanitization(name))
            {
                pending[kind].Add(name);
                if (kind is SanitizedKind.Method or SanitizedKind.Property or SanitizedKind.Event or SanitizedKind.Field)
                    ctx._exportedDirtyMemberNames.Add(name);
            }
            else
            {
                ctx._reservedLegal[kind].Add(name);
                ctx._usedSanitized[kind].Add(name);
            }
        }

        void VisitType(TypeModel type)
        {
            AddName(SanitizedKind.Type, type.Name, stripArity: true);
            foreach (var gp in type.GenericParameters)
                AddName(SanitizedKind.TypeParameter, gp);
            foreach (var f in type.Fields)
                AddName(SanitizedKind.Field, f.Name);
            foreach (var p in type.Properties)
                AddName(SanitizedKind.Property, p.Name);
            foreach (var e in type.Events)
                AddName(SanitizedKind.Event, e.Name);
            foreach (var m in type.Methods)
            {
                AddName(SanitizedKind.Method, m.Name);
                foreach (var gp in m.GenericParameters)
                    AddName(SanitizedKind.TypeParameter, gp);
                foreach (var pn in m.ParameterNames)
                    AddName(SanitizedKind.Parameter, pn);
            }
            foreach (var nested in type.NestedTypes)
                VisitType(nested);
        }

        foreach (var asm in exportedAssemblies)
        {
            if (ws.SubstituteBcl && BclReferenceProvider.IsBclAssembly(asm.Name))
                continue;
            ctx._exportedAssemblies.Add(asm.Name);
            var imageStem = Path.GetFileNameWithoutExtension(asm.ImageName);
            if (!string.IsNullOrEmpty(imageStem))
                ctx._exportedAssemblies.Add(imageStem);
            ctx._exportedAssemblies.Add(asm.ImageName);

            foreach (var ns in asm.Namespaces)
            {
                if (!string.IsNullOrEmpty(ns.Name))
                {
                    ctx._knownNamespaces.Add(ns.Name);
                    foreach (var seg in ns.Name.Split('.'))
                        AddName(SanitizedKind.Namespace, seg);
                }
                foreach (var type in ns.Types)
                    VisitType(type);
            }
        }

        // Collect names from non-exported assemblies so external member contracts are preserved.
        foreach (var asm in ws.Model.Assemblies)
        {
            if (ctx._exportedAssemblies.Contains(asm.Name)) continue;
            void VisitExternal(TypeModel t)
            {
                foreach (var m in t.Methods)
                    if (!string.IsNullOrEmpty(m.Name)) ctx._externalMemberNames.Add(m.Name);
                foreach (var p in t.Properties)
                    if (!string.IsNullOrEmpty(p.Name)) ctx._externalMemberNames.Add(p.Name);
                foreach (var e in t.Events)
                    if (!string.IsNullOrEmpty(e.Name)) ctx._externalMemberNames.Add(e.Name);
                foreach (var nested in t.NestedTypes)
                    VisitExternal(nested);
            }
            foreach (var ns in asm.Namespaces)
                foreach (var t in ns.Types)
                    VisitExternal(t);
        }

        // Resolve all pending dirty identifiers in deterministic ordinal order.
        foreach (SanitizedKind kind in Enum.GetValues<SanitizedKind>())
        {
            var rawList = pending[kind].OrderBy(static s => s, StringComparer.Ordinal).ToList();
            if (rawList.Count == 0) continue;

            // First pass: detect base-candidate collisions among distinct originals.
            var candidateCounts = new Dictionary<string, int>(StringComparer.Ordinal);
            var candidates = new string[rawList.Count];
            for (var i = 0; i < rawList.Count; i++)
            {
                var c = ExportIdentifierSanitizer.ComputeBaseCandidate(kind, rawList[i]);
                candidates[i] = c;
                candidateCounts[c] = candidateCounts.GetValueOrDefault(c) + 1;
            }

            var reserved = ctx._reservedLegal[kind];
            var used = ctx._usedSanitized[kind];
            for (var i = 0; i < rawList.Count; i++)
            {
                var orig = rawList[i];
                var candidate = candidates[i];
                if (candidateCounts[candidate] > 1 || reserved.Contains(candidate) || !used.Add(candidate))
                {
                    var hash = ExportIdentifierSanitizer.ShortHash(orig);
                    var disambiguated = $"{candidate}_{hash}";
                    if (!used.Add(disambiguated))
                    {
                        var n = 2;
                        while (!used.Add($"{disambiguated}_{n}")) n++;
                        disambiguated = $"{disambiguated}_{n}";
                    }
                    candidate = disambiguated;
                }
                ctx._precomputed[(kind, orig)] = candidate;
            }
        }

        return ctx;
    }

    public static ExportSanitizationContext Empty()
    {
        var ctx = new ExportSanitizationContext();
        foreach (SanitizedKind kind in Enum.GetValues<SanitizedKind>())
        {
            ctx._reservedLegal[kind] = new HashSet<string>(StringComparer.Ordinal);
            ctx._usedSanitized[kind] = new HashSet<string>(StringComparer.Ordinal);
        }
        return ctx;
    }

    public bool IsExportedAssembly(string? assemblyName)
    {
        if (string.IsNullOrEmpty(assemblyName)) return true;
        if (_exportedAssemblies.Count == 0) return true;
        return _exportedAssemblies.Contains(assemblyName);
    }

    public bool IsKnownNamespace(string? ns) => !string.IsNullOrEmpty(ns) && _knownNamespaces.Contains(ns);

    public bool IsExportedDirtyMember(string name) => _exportedDirtyMemberNames.Contains(name);

    public bool IsExternalMemberName(string name) => _externalMemberNames.Contains(name);

    public string GetOrCreate(SanitizedKind kind, string original, string scope)
    {
        if (!ExportIdentifierSanitizer.NeedsSanitization(original))
            return original;

        if (!_precomputed.TryGetValue((kind, original), out var sanitized))
        {
            sanitized = _dynamicCache.GetOrAdd((kind, original), key =>
            {
                var candidate = ExportIdentifierSanitizer.ComputeBaseCandidate(key.Kind, key.Original);
                if (_reservedLegal[key.Kind].Contains(candidate) || _usedSanitized[key.Kind].Contains(candidate))
                    candidate = $"{candidate}_{ExportIdentifierSanitizer.ShortHash(key.Original)}";
                return candidate;
            });
        }

        _recorded.TryAdd(new SanitizedNameEntry(kind, original, sanitized, scope), 0);
        return sanitized;
    }

    internal string? MetadataName(IEntity entity, SanitizedKind kind, string original)
    {
        if (entity.MetadataToken.IsNil || entity.ParentModule?.MetadataFile is not { } file
            || !IsExportedAssembly(entity.ParentModule.AssemblyName) || entity.Name != original)
            return null;
        var reader = file.Metadata;
        var module = reader.GetGuid(reader.GetModuleDefinition().Mvid);
        if (module == Guid.Empty) return null;
        var token = MetadataTokens.GetToken(entity.MetadataToken);
        // Keep the export-wide spelling for overrides and paths, but bind
        // declarations and references by their defining module and token.
        return _metadataNames.GetOrAdd((module, token, kind), static (id, state) =>
            state.Context.GetOrCreate(id.Kind, state.Original, $"{id.Module:N}/{id.Token:X8}"),
            (Context: this, Original: original));
    }

    public string SanitizeRelativePath(TypeModel type)
    {
        var nsPart = type.Namespace.Length == 0
            ? "-"
            : string.Join(".", type.Namespace.Split('.').Select(seg =>
                ExportIdentifierSanitizer.NeedsSanitization(seg)
                    ? GetOrCreate(SanitizedKind.Namespace, seg, type.Namespace)
                    : seg));
        var cleanNs = WorkspaceSerializer.Sanitize(nsPart);

        var rawTypeName = StripGenericArity(type.Name);
        var typePart = ExportIdentifierSanitizer.NeedsSanitization(rawTypeName)
            ? GetOrCreate(SanitizedKind.Type, rawTypeName, type.FullName)
            : type.Name;
        var cleanType = WorkspaceSerializer.Sanitize(typePart);
        return Path.Combine(cleanNs, cleanType);
    }

    public IReadOnlyList<SanitizedNameEntry> GetEntries() =>
        _recorded.Keys
            .OrderBy(e => e.Kind.ToString(), StringComparer.Ordinal)
            .ThenBy(e => e.Scope, StringComparer.Ordinal)
            .ThenBy(e => e.Original, StringComparer.Ordinal)
            .ThenBy(e => e.Sanitized, StringComparer.Ordinal)
            .ToList();

    public string WriteTsv(string outDir)
    {
        Directory.CreateDirectory(outDir);
        var path = Path.Combine(outDir, "name-map.tsv");
        var sb = new StringBuilder();
        sb.Append("Kind\tOriginal\tSanitized\tScope\n");
        foreach (var entry in GetEntries())
        {
            sb.Append(entry.Kind)
              .Append('\t')
              .Append(EscapeTsv(entry.Original))
              .Append('\t')
              .Append(EscapeTsv(entry.Sanitized))
              .Append('\t')
              .Append(EscapeTsv(entry.Scope))
              .Append('\n');
        }
        File.WriteAllText(path, sb.ToString(), new UTF8Encoding(encoderShouldEmitUTF8Identifier: false));
        return path;
    }

    internal static string StripGenericArity(string name)
    {
        var tick = name.IndexOf('`');
        return tick > 0 ? name[..tick] : name;
    }

    private static string EscapeTsv(string value)
    {
        if (string.IsNullOrEmpty(value)) return "";
        var needsEscape = false;
        foreach (var c in value)
        {
            if (c is '\t' or '\r' or '\n' or '\\' || c < 0x20 || c == 0x7F)
            {
                needsEscape = true;
                break;
            }
        }
        if (!needsEscape) return value;

        var sb = new StringBuilder(value.Length + 8);
        foreach (var c in value)
        {
            switch (c)
            {
                case '\\': sb.Append("\\\\"); break;
                case '\t': sb.Append("\\t"); break;
                case '\r': sb.Append("\\r"); break;
                case '\n': sb.Append("\\n"); break;
                default:
                    if (c < 0x20 || c == 0x7F) sb.Append($"\\u{(int)c:X4}");
                    else sb.Append(c);
                    break;
            }
        }
        return sb.ToString();
    }
}

/// <summary>
/// AST-only identifier sanitizer invoked when <c>--sanitize-names</c> is enabled.
/// Rewrites compiler-generated angle-bracket names into readable identifiers and
/// non-ASCII / control-char / obfuscated / keyword names into deterministic hash-based identifiers.
/// </summary>
public static class ExportIdentifierSanitizer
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

    public static bool IsSpecialPreservedName(string? name)
    {
        if (string.IsNullOrEmpty(name)) return false;
        return name is ".ctor" or ".cctor" or "Finalize" or "Invoke" or "BeginInvoke" or "EndInvoke"
            or "get_Item" or "set_Item" or "this" or "base"
            || name.StartsWith("op_", StringComparison.Ordinal);
    }

    public static bool NeedsSanitization(string? name)
    {
        if (string.IsNullOrWhiteSpace(name)) return true;
        if (IsSpecialPreservedName(name)) return false;
        if (Keywords.Contains(name)) return true;

        var c0 = name[0];
        if (!IsAsciiIdentStart(c0)) return true;
        for (var i = 1; i < name.Length; i++)
        {
            if (!IsAsciiIdentPart(name[i])) return true;
        }
        return false;
    }

    /// <summary>Computes the deterministic base identifier before collision disambiguation.</summary>
    public static string ComputeBaseCandidate(SanitizedKind kind, string original)
    {
        if (string.IsNullOrWhiteSpace(original))
            return $"{HashPrefix(kind)}_{ShortHash(original ?? "")}";

        if (IsPrintableAscii(original) && (original.Contains('<') || original.Contains('>')))
            return SanitizeCompilerGeneratedAscii(original);

        return $"{HashPrefix(kind)}_{ShortHash(original)}";
    }

    public static string ShortHash(string value)
    {
        Span<byte> hash = stackalloc byte[32];
        SHA256.HashData(Encoding.UTF8.GetBytes(value), hash);
        return Convert.ToHexString(hash[..4]);
    }

    private static string SanitizeCompilerGeneratedAscii(string original)
    {
        string raw;
        if (original.StartsWith("<>", StringComparison.Ordinal))
        {
            raw = "__" + original[2..];
        }
        else if (original.StartsWith('<'))
        {
            var close = original.IndexOf('>');
            if (close > 1)
            {
                var inner = original[1..close];
                var rest = original[(close + 1)..];
                raw = rest.Length > 0 ? $"{inner}__{rest}" : inner;
            }
            else
            {
                raw = original;
            }
        }
        else
        {
            raw = original;
        }

        var sb = new StringBuilder(raw.Length + 2);
        foreach (var c in raw)
            sb.Append(IsAsciiIdentPart(c) ? c : '_');

        var result = sb.ToString();
        if (result.Length == 0) result = "_";
        if (result[0] is >= '0' and <= '9') result = "_" + result;
        if (Keywords.Contains(result)) result += "_";
        return result;
    }

    private static string HashPrefix(SanitizedKind kind) => kind switch
    {
        SanitizedKind.Namespace => "Ns",
        SanitizedKind.Type => "Type",
        SanitizedKind.TypeParameter => "T",
        SanitizedKind.Method => "Method",
        SanitizedKind.Property => "Prop",
        SanitizedKind.Event => "Event",
        SanitizedKind.Field => "field",
        SanitizedKind.Parameter => "param",
        SanitizedKind.Local => "local",
        _ => "id",
    };

    private static bool IsPrintableAscii(string s)
    {
        for (var i = 0; i < s.Length; i++)
        {
            var c = s[i];
            if (c < 0x20 || c >= 0x7F) return false;
        }
        return true;
    }

    private static bool IsAsciiIdentStart(char c) =>
        (c is >= 'A' and <= 'Z') || (c is >= 'a' and <= 'z') || c == '_';

    private static bool IsAsciiIdentPart(char c) =>
        IsAsciiIdentStart(c) || (c is >= '0' and <= '9');

    /// <summary>Rewrites all illegal/obfuscated identifiers in <paramref name="tree"/> consistently.</summary>
    public static void Apply(SyntaxTree tree, ExportSanitizationContext context, string declaringTypeScope) =>
        Apply(tree, context, declaringTypeScope, shell: false);

    internal static void ApplyShell(SyntaxTree tree, ExportSanitizationContext context, string declaringTypeScope) =>
        Apply(tree, context, declaringTypeScope, shell: true);

    private static void Apply(SyntaxTree tree, ExportSanitizationContext context, string declaringTypeScope, bool shell)
    {
        // Two-pass so declaration names stay intact while classifying body references
        // (otherwise mutating a ParameterDeclaration/VariableInitializer first breaks
        // IsEnclosingParameter / IsEnclosingLocal / IsEnclosingTypeOrMember lookups).
        var renames = new List<(Identifier Node, string Replacement)>();
        AstWalk.Visit<Identifier>(tree, id =>
        {
            var name = id.Name;
            if (string.IsNullOrEmpty(name)) return;
            if (name == "?" && id.Parent is SimpleType st && st.Slot?.Kind == Slots.TypeArgument) return;
            if (IsSpecialPreservedName(name)) return;

            // Dotted / global:: explicit SimpleType identifiers (e.g. from ExplicitImplementationFixer).
            if (!shell && id.Parent is SimpleType && (name.Contains('.') || name.Contains("::", StringComparison.Ordinal)))
            {
                var updated = SanitizeExplicitTypeName(name, context, declaringTypeScope);
                if (!string.Equals(updated, name, StringComparison.Ordinal))
                    renames.Add((id, updated));
                return;
            }

            if (!NeedsSanitization(name)) return;

            if (!TryClassify(id, context, out var classifiedKind, out var scope))
            {
                // Illegal type identifiers must never print, even unclassified.
                if (id.Parent is SimpleType or MemberType)
                    renames.Add((id, ComputeBaseCandidate(SanitizedKind.Type, name)));
                return;
            }

            string? sanitized = null;
            if (classifiedKind is SanitizedKind.Type or SanitizedKind.Method or SanitizedKind.Field
                or SanitizedKind.Property or SanitizedKind.Event)
            {
                var symbol = id.Parent switch
                {
                    ConstructorDeclaration or DestructorDeclaration => id.GetParent<TypeDeclaration>()?.GetSymbol(),
                    VariableInitializer { Parent: FieldDeclaration { Variables.Count: 1 } field } variable =>
                        variable.GetSymbol() ?? field.GetSymbol(),
                    _ => id.Parent?.GetSymbol(),
                };
                IEntity? entity = symbol switch
                {
                    IType type => type.GetDefinition(),
                    IMember member => member.MemberDefinition,
                    _ => null,
                };
                // A bound member reference may point outside the shell. A
                // declaration must belong to its enclosing metadata type.
                if (shell && entity is IMember declared && id.Parent is EntityDeclaration or VariableInitializer
                    && (id.GetParent<TypeDeclaration>()?.GetSymbol() is not ITypeDefinition owner
                        || !owner.Equals(declared.DeclaringTypeDefinition)))
                    entity = null;
                if (entity is not null)
                    sanitized = context.MetadataName(entity, classifiedKind, name);
                if (shell && sanitized is null)
                {
                    Diagnostics.ShapeCounters.Hit("declaration-shell:decline=unbound-name");
                    return;
                }
            }
            sanitized ??= context.GetOrCreate(classifiedKind, name,
                string.IsNullOrEmpty(scope) ? declaringTypeScope : scope);
            if (!string.Equals(sanitized, name, StringComparison.Ordinal))
                renames.Add((id, sanitized));
        });

        for (var i = 0; i < renames.Count; i++)
            renames[i].Node.Name = renames[i].Replacement;

        // MemberType.MemberName is a plain string, not an Identifier node, so
        // the walk above never sees compiler-generated nested type names there.
        AstWalk.Visit<MemberType>(tree, mt =>
        {
            if (NeedsSanitization(mt.MemberName) && !IsSpecialPreservedName(mt.MemberName))
                mt.MemberName = context.GetOrCreate(SanitizedKind.Type, mt.MemberName, declaringTypeScope);
        });
    }

    private static bool TryClassify(
        Identifier id,
        ExportSanitizationContext context,
        out SanitizedKind kind,
        out string scope)
    {
        kind = SanitizedKind.Local;
        scope = "";

        var parent = id.Parent;
        if (parent is null or PrimitiveType or ThisReferenceExpression or BaseReferenceExpression)
            return false;

        // Constructors and destructors carry an IMethod symbol annotation (.ctor / Finalize),
        // but their printed identifier must match the enclosing TypeDeclaration name.
        if (parent is ConstructorDeclaration or DestructorDeclaration)
        {
            kind = SanitizedKind.Type;
            scope = parent.GetParent<TypeDeclaration>()?.Name ?? "";
            return true;
        }

        // 1. Prefer ILSpy semantic annotations when available.
        var symbol = parent.Annotation<ISymbol>()
            ?? (parent.Annotation<ResolveResult>() switch
            {
                TypeResolveResult trr => (ISymbol)trr.Type,
                MemberResolveResult mrr => mrr.Member,
                LocalResolveResult lrr => lrr.Variable,
                NamespaceResolveResult nrr => nrr.Namespace,
                _ => null,
            });

        if (symbol is not null)
        {
            switch (symbol)
            {
                case ITypeParameter tp:
                    kind = SanitizedKind.TypeParameter;
                    scope = tp.Owner?.FullName ?? "";
                    return true;
                case IType type:
                    // An illegal identifier can never print as-is, even when the
                    // owning assembly check cannot prove it is exported.
                    if (!NeedsSanitization(id.Name)
                        && !context.IsExportedAssembly(type.GetDefinition()?.ParentModule?.AssemblyName))
                        return false;
                    kind = SanitizedKind.Type;
                    scope = type.Namespace;
                    return true;
                case INamespace ns:
                    kind = SanitizedKind.Namespace;
                    scope = ns.FullName;
                    return true;
                case IMethod method:
                    if (ShouldSkipMember(method, context)) return false;
                    kind = SanitizedKind.Method;
                    scope = method.DeclaringType?.FullName ?? "";
                    return true;
                case IProperty prop:
                    if (ShouldSkipMember(prop, context)) return false;
                    kind = SanitizedKind.Property;
                    scope = prop.DeclaringType?.FullName ?? "";
                    return true;
                case IEvent ev:
                    if (ShouldSkipMember(ev, context)) return false;
                    kind = SanitizedKind.Event;
                    scope = ev.DeclaringType?.FullName ?? "";
                    return true;
                case IField field:
                    if (!context.IsExportedAssembly(field.ParentModule?.AssemblyName))
                        return false;
                    kind = SanitizedKind.Field;
                    scope = field.DeclaringType?.FullName ?? "";
                    return true;
                case IParameter param:
                    kind = SanitizedKind.Parameter;
                    scope = param.Owner?.FullName ?? "";
                    return true;
                case IVariable:
                    kind = SanitizedKind.Local;
                    scope = EnclosingScope(parent);
                    return true;
            }
        }

        // 2. AST structural fallback when annotations were dropped by earlier transforms.
        var name = id.Name;
        switch (parent)
        {
            case NamespaceDeclaration:
            case UsingDeclaration:
            case UsingAliasDeclaration:
                kind = SanitizedKind.Namespace;
                scope = EnclosingScope(parent);
                return true;

            case TypeDeclaration td:
                kind = SanitizedKind.Type;
                scope = EnclosingNamespaceOrType(td);
                return true;

            case DelegateDeclaration dd:
                kind = SanitizedKind.Type;
                scope = EnclosingNamespaceOrType(dd);
                return true;

            case ConstructorDeclaration cd:
                kind = SanitizedKind.Type;
                scope = cd.GetParent<TypeDeclaration>()?.Name ?? "";
                return true;

            case DestructorDeclaration dt:
                kind = SanitizedKind.Type;
                scope = dt.GetParent<TypeDeclaration>()?.Name ?? "";
                return true;

            case TypeParameterDeclaration:
                kind = SanitizedKind.TypeParameter;
                scope = EnclosingScope(parent);
                return true;

            case MethodDeclaration md:
                if (IsExternalOverrideByName(name, context)) return false;
                kind = SanitizedKind.Method;
                scope = EnclosingScope(md);
                return true;

            case PropertyDeclaration pd:
                if (IsExternalOverrideByName(name, context)) return false;
                kind = SanitizedKind.Property;
                scope = EnclosingScope(pd);
                return true;

            case EventDeclaration ed:
                kind = SanitizedKind.Event;
                scope = EnclosingScope(ed);
                return true;

            case CustomEventDeclaration ced:
                kind = SanitizedKind.Event;
                scope = EnclosingScope(ced);
                return true;

            case EnumMemberDeclaration emd:
                kind = SanitizedKind.Field;
                scope = EnclosingScope(emd);
                return true;

            case VariableInitializer vi when vi.Parent is FieldDeclaration or EventDeclaration:
                kind = vi.Parent is EventDeclaration ? SanitizedKind.Event : SanitizedKind.Field;
                scope = EnclosingScope(vi.Parent);
                return true;

            case VariableInitializer vi:
                kind = SanitizedKind.Local;
                scope = EnclosingScope(vi);
                return true;

            case ParameterDeclaration:
            case NamedArgumentExpression:
                kind = SanitizedKind.Parameter;
                scope = EnclosingScope(parent);
                return true;

            case ForeachStatement:
            case CatchClause:
            case SingleVariableDesignation:
            case LabelStatement:
            case GotoStatement:
                kind = SanitizedKind.Local;
                scope = EnclosingScope(parent);
                return true;

            case SimpleType st:
                if (IsNamespaceQualifier(st, context))
                {
                    kind = SanitizedKind.Namespace;
                    scope = EnclosingScope(st);
                    return true;
                }
                kind = IsEnclosingTypeParameter(st, name) ? SanitizedKind.TypeParameter : SanitizedKind.Type;
                scope = EnclosingScope(st);
                return true;

            case MemberType mt:
                if (IsNamespaceQualifier(mt, context))
                {
                    kind = SanitizedKind.Namespace;
                    scope = EnclosingScope(mt);
                    return true;
                }
                kind = SanitizedKind.Type;
                scope = EnclosingScope(mt);
                return true;

            case MemberReferenceExpression mre:
                if (mre.Parent is InvocationExpression inv && inv.Target == mre)
                {
                    if (IsExternalOverrideByName(name, context) && !context.IsExportedDirtyMember(name))
                        return false;
                    kind = SanitizedKind.Method;
                }
                else if (mre.Target is TypeReferenceExpression && IsNamespaceSegment(mre.Target, context))
                {
                    kind = SanitizedKind.Type;
                }
                else if (context.IsExportedDirtyMember(name))
                {
                    kind = GuessMemberKindFromName(parent, name);
                }
                else
                {
                    kind = SanitizedKind.Field;
                }
                scope = EnclosingScope(mre);
                return true;

            case IdentifierExpression ie:
                if (ie.Parent is InvocationExpression inv2 && inv2.Target == ie)
                {
                    if (IsExternalOverrideByName(name, context) && !context.IsExportedDirtyMember(name))
                        return false;
                    kind = SanitizedKind.Method;
                }
                else if (IsEnclosingParameter(ie, name))
                {
                    kind = SanitizedKind.Parameter;
                }
                else if (IsEnclosingLocal(ie, name))
                {
                    kind = SanitizedKind.Local;
                }
                else if (context.IsKnownNamespace(name))
                {
                    kind = SanitizedKind.Namespace;
                }
                else if (IsEnclosingTypeOrMember(ie, name, out var memberKind))
                {
                    kind = memberKind;
                }
                else
                {
                    kind = SanitizedKind.Field;
                }
                scope = EnclosingScope(ie);
                return true;

            default:
                return false;
        }
    }

    private static bool ShouldSkipMember(IMember member, ExportSanitizationContext context)
    {
        var asm = member.ParentModule?.AssemblyName;
        if (!context.IsExportedAssembly(asm))
            return true;

        // If an exported member overrides or implements a non-exported base/interface member, keep its name.
        if (member.IsOverride || member.IsVirtual || member.IsExplicitInterfaceImplementation)
        {
            foreach (var baseMember in InheritanceHelper.GetBaseMembers(member, includeImplementedInterfaces: true))
            {
                if (!context.IsExportedAssembly(baseMember.ParentModule?.AssemblyName))
                    return true;
            }
        }
        return false;
    }

    private static bool IsExternalOverrideByName(string name, ExportSanitizationContext context) =>
        context.IsExternalMemberName(name) && !name.Contains('<') && !name.Contains('>');

    private static bool IsNamespaceQualifier(AstNode typeNode, ExportSanitizationContext context)
    {
        if (typeNode.Parent is MemberType mt && mt.Target == typeNode)
            return true;
        if (typeNode is SimpleType st && context.IsKnownNamespace(st.Identifier))
            return true;
        return false;
    }

    private static bool IsNamespaceSegment(AstNode target, ExportSanitizationContext context) =>
        target is TypeReferenceExpression { Type: SimpleType st } && context.IsKnownNamespace(st.Identifier);

    private static bool IsEnclosingTypeParameter(AstNode node, string name)
    {
        for (AstNode? cur = node.Parent; cur is not null; cur = cur.Parent)
        {
            if (cur is MethodDeclaration md && md.TypeParameters.Any(tp => tp.Name == name)) return true;
            if (cur is TypeDeclaration td && td.TypeParameters.Any(tp => tp.Name == name)) return true;
            if (cur is DelegateDeclaration dd && dd.TypeParameters.Any(tp => tp.Name == name)) return true;
        }
        return false;
    }

    private static bool IsEnclosingParameter(AstNode node, string name)
    {
        for (AstNode? cur = node.Parent; cur is not null; cur = cur.Parent)
        {
            switch (cur)
            {
                case MethodDeclaration md when md.Parameters.Any(p => p.Name == name): return true;
                case ConstructorDeclaration cd when cd.Parameters.Any(p => p.Name == name): return true;
                case OperatorDeclaration od when od.Parameters.Any(p => p.Name == name): return true;
                case IndexerDeclaration ix when ix.Parameters.Any(p => p.Name == name): return true;
                case LambdaExpression le when le.Parameters.Any(p => p.Name == name): return true;
                case AnonymousMethodExpression am when am.Parameters.Any(p => p.Name == name): return true;
                case LocalFunctionDeclarationStatement lf when lf.Declaration?.Parameters.Any(p => p.Name == name) == true: return true;
            }
        }
        return false;
    }

    private static bool IsEnclosingLocal(AstNode node, string name)
    {
        for (AstNode? cur = node.Parent; cur is not null; cur = cur.Parent)
        {
            if (cur is BlockStatement block)
            {
                foreach (var stmt in block.Statements)
                {
                    if (stmt is VariableDeclarationStatement vds && vds.Variables.Any(v => v.Name == name))
                        return true;
                }
            }
            if (cur is ForeachStatement fe && fe.VariableDesignation is SingleVariableDesignation svd && svd.Identifier == name)
                return true;
            if (cur is CatchClause cc && cc.VariableName == name)
                return true;
            if (cur is EntityDeclaration)
                break;
        }
        return false;
    }

    private static bool IsEnclosingTypeOrMember(AstNode node, string name, out SanitizedKind kind)
    {
        kind = SanitizedKind.Field;
        for (AstNode? cur = node.Parent; cur is not null; cur = cur.Parent)
        {
            if (cur is TypeDeclaration td)
            {
                if (td.Name == name) { kind = SanitizedKind.Type; return true; }
                foreach (var member in td.Members)
                {
                    switch (member)
                    {
                        case FieldDeclaration fd when fd.Variables.Any(v => v.Name == name):
                            kind = SanitizedKind.Field; return true;
                        case PropertyDeclaration pd when pd.Name == name:
                            kind = SanitizedKind.Property; return true;
                        case EventDeclaration ed when ed.Variables.Any(v => v.Name == name):
                            kind = SanitizedKind.Event; return true;
                        case CustomEventDeclaration ced when ced.Name == name:
                            kind = SanitizedKind.Event; return true;
                        case MethodDeclaration md when md.Name == name:
                            kind = SanitizedKind.Method; return true;
                        case TypeDeclaration nt when nt.Name == name:
                            kind = SanitizedKind.Type; return true;
                    }
                }
            }
        }
        return false;
    }

    private static SanitizedKind GuessMemberKindFromName(AstNode node, string name)
    {
        if (name.StartsWith('<') && name.EndsWith("k__BackingField", StringComparison.Ordinal))
            return SanitizedKind.Field;
        if (IsEnclosingTypeOrMember(node, name, out var kind))
            return kind;
        return SanitizedKind.Field;
    }

    private static string EnclosingScope(AstNode node)
    {
        var td = node.GetParent<TypeDeclaration>();
        if (td is null) return "";
        var ns = EnclosingNamespaceOrType(td);
        return string.IsNullOrEmpty(ns) ? td.Name : $"{ns}.{td.Name}";
    }

    private static readonly HashSet<string> PrimitiveTypeKeywords = new(StringComparer.Ordinal)
    {
        "object", "string", "bool", "byte", "sbyte", "short", "ushort",
        "int", "uint", "long", "ulong", "float", "double", "decimal",
        "char", "void", "nint", "nuint", "dynamic",
    };

    private static string SanitizeExplicitTypeName(string raw, ExportSanitizationContext context, string scope)
    {
        var sb = new StringBuilder(raw.Length);
        var changed = false;
        var i = 0;
        while (i < raw.Length)
        {
            var c = raw[i];
            if (c is '.' or '<' or '>' or ',' or '[' or ']' or '?' or '*' || char.IsWhiteSpace(c))
            {
                sb.Append(c);
                i++;
                continue;
            }

            if (c == ':' && i + 1 < raw.Length && raw[i + 1] == ':')
            {
                sb.Append("::");
                i += 2;
                continue;
            }

            var start = i;
            while (i < raw.Length)
            {
                var ch = raw[i];
                if (ch is '.' or ',' or '[' or ']' or '?' or '*' or ':' || char.IsWhiteSpace(ch))
                    break;
                if (ch is '<' or '>')
                {
                    // Treat '<' as generic-argument opener only when it follows an identifier token;
                    // a leading '<' (e.g. '<timerDoorclosed>d__6') belongs to the identifier name itself.
                    if (i > start && ch == '<') break;
                    if (ch == '>')
                    {
                        var tokenSoFar = raw[start..i];
                        if (!tokenSoFar.Contains('<')) break;
                    }
                }
                i++;
            }

            var token = raw[start..i];
            var isGlobalAlias = token == "global" && i + 1 < raw.Length && raw[i] == ':' && raw[i + 1] == ':';
            if (isGlobalAlias || PrimitiveTypeKeywords.Contains(token) || !NeedsSanitization(token))
            {
                sb.Append(token);
                continue;
            }

            var followedByDot = i < raw.Length && raw[i] == '.';
            var kind = followedByDot ? SanitizedKind.Namespace : SanitizedKind.Type;
            var replacement = context.GetOrCreate(kind, token, scope);
            if (!string.Equals(replacement, token, StringComparison.Ordinal))
                changed = true;
            sb.Append(replacement);
        }

        return changed ? sb.ToString() : raw;
    }

    private static string EnclosingNamespaceOrType(AstNode node)
    {
        var parts = new Stack<string>();
        for (AstNode? cur = node.Parent; cur is not null; cur = cur.Parent)
        {
            if (cur is TypeDeclaration td) parts.Push(td.Name);
            else if (cur is NamespaceDeclaration nd && !string.IsNullOrEmpty(nd.Name)) parts.Push(nd.Name);
        }
        return string.Join('.', parts);
    }
}
