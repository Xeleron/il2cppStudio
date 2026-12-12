using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A bare type name that only exists as a nested type of a sibling. The IL references the enum
/// <c>Event2D_Controller/CgEffectParam/Type</c> by its own name, so the emitted reference is
/// <c>Type.SX</c>; inside <c>Event2D_Controller</c> that name is not in scope (<c>System.Type</c> wins),
/// and the member access is CS0117. The type is qualified through the nesting chain that is actually in
/// scope (<c>CgEffectParam.Type.SX</c>).
///
/// Only rewritten when the name is not declared in any enclosing scope, the tree declares a nested type of
/// that name with the referenced member, and exactly one such declaration exists.
/// </summary>
public static class NestedTypeQualification
{
    public static void Apply(SyntaxTree tree)
    {
        var declarations = AstWalk.Collect<TypeDeclaration>(tree);
        if (declarations.Count == 0) return;

        foreach (var member in AstWalk.Collect<MemberReferenceExpression>(tree))
        {
            var name = member.Target switch
            {
                TypeReferenceExpression { Type: SimpleType { TypeArguments.Count: 0 } simple } => simple.Identifier,
                IdentifierExpression identifier => identifier.Identifier,
                _ => null,
            };
            if (name is null || name.Length == 0 || !char.IsUpper(name[0])) continue;

            var scopes = new List<TypeDeclaration>();
            for (AstNode? node = member.Parent; node is not null; node = node.Parent)
                if (node is TypeDeclaration scope) scopes.Add(scope);
            if (scopes.Count == 0) continue;

            // A name that an enclosing (or enclosing-nested) type declares is already in scope.
            var inScope = scopes.Any(s => s.Name == name || s.Members.OfType<TypeDeclaration>().Any(t => t.Name == name));
            if (inScope) continue;

            // A bare identifier can also be a value that happens to be named like the type; only a type reference is
            // qualified. Locals, parameters and any member name shadow the nested type.
            if (member.Target is IdentifierExpression && IsValueName(member, scopes, name)) continue;

            TypeDeclaration? match = null;
            var count = 0;
            foreach (var candidate in declarations)
            {
                if (candidate.Name != name) continue;
                if (candidate.Parent is not TypeDeclaration) continue;
                if (!HasMember(candidate, member.MemberName)) continue;
                match = candidate;
                count++;
            }
            if (count != 1 || match is null) continue;

            var chain = new List<TypeDeclaration>();
            for (var d = match; d is not null; d = d.Parent as TypeDeclaration) chain.Add(d);

            // Anchor at the outermost type whose declaring type is in scope; that is the shortest chain that resolves.
            var start = -1;
            for (var k = chain.Count - 1; k >= 0; k--)
                if (chain[k].Parent is TypeDeclaration parent && scopes.Contains(parent))
                {
                    start = k;
                    break;
                }
            if (start < 0) continue;

            AstType type = new SimpleType(chain[start].Name);
            for (var k = start - 1; k >= 0; k--)
                type = new MemberType { Target = type, MemberName = chain[k].Name };

            member.Target = new TypeReferenceExpression(type);
        }
    }

    private static bool IsValueName(MemberReferenceExpression member, List<TypeDeclaration> scopes, string name)
    {
        foreach (var scope in scopes)
            foreach (var memberNode in scope.Members)
                if (memberNode is EntityDeclaration { Name: var memberName } && memberName == name)
                    return true;

        for (AstNode? node = member.Parent; node is not null; node = node.Parent)
        {
            switch (node)
            {
                case VariableInitializer v when v.Name == name:
                case ParameterDeclaration p when p.Name == name:
                    return true;
                case EntityDeclaration:
                    return false;
            }
        }
        return false;
    }

    private static bool HasMember(TypeDeclaration type, string name)
    {
        foreach (var member in type.Members)
            if (member is EntityDeclaration { Name: var memberName } && memberName == name)
                return true;
        return false;
    }
}

/// <summary>
/// A nested type of a keyword-aliased declaring type prints through the alias:
/// <c>decimal.DecCalc</c> for <c>System.Decimal.DecCalc</c>, <c>string.TrimType</c> for
/// <c>System.String.TrimType</c>. A keyword alias cannot be qualified in a type position,
/// so the declaration does not parse at all (CS1026/CS1002) — or, in a type-argument
/// position, parses as a member access on the type (CS0119). Rewrite the alias root of
/// such a chain to the full <c>System.&lt;Type&gt;</c> name. MemberType nodes only occur in
/// type positions, so expression uses of the alias (<c>string.Concat</c>) are untouched.
/// </summary>
public static class KeywordNestedTypeQualification
{
    private static readonly Dictionary<string, string> KeywordToSystemType = new(StringComparer.Ordinal)
    {
        ["bool"] = "Boolean",
        ["byte"] = "Byte",
        ["sbyte"] = "SByte",
        ["char"] = "Char",
        ["decimal"] = "Decimal",
        ["double"] = "Double",
        ["float"] = "Single",
        ["int"] = "Int32",
        ["uint"] = "UInt32",
        ["long"] = "Int64",
        ["ulong"] = "UInt64",
        ["object"] = "Object",
        ["short"] = "Int16",
        ["ushort"] = "UInt16",
        ["string"] = "String",
    };

    public static void Apply(SyntaxTree tree)
    {
        foreach (var member in AstWalk.Collect<MemberType>(tree).ToList())
        {
            if (member.Target is not PrimitiveType primitive) continue;
            if (!KeywordToSystemType.TryGetValue(primitive.Keyword, out var systemName)) continue;
            if (member.MemberName.Length == 0 || !char.IsUpper(member.MemberName[0])) continue;
            member.Target.ReplaceWith(new MemberType { Target = new SimpleType("System"), MemberName = systemName });
        }
    }
}

/// <summary>
/// A bare type name that is ambiguous across the file's usings (<c>Event</c> from both
/// <c>Bokura.Plugins.Report</c> and <c>UnityEngine</c>) binds to the wrong type or not at all
/// (CS0104/CS0117, and CS0535 when the wrong binding breaks an interface implementation).
/// When the resolved symbol is known and its simple name has more than one candidate in
/// scope (file usings, enclosing namespace chain, global), qualify it with its namespace —
/// relative to the enclosing namespace when that resolves the same way.
/// </summary>
public static class AmbiguousTypeQualification
{
    public static void Apply(SyntaxTree tree, ICompilation? compilation, MetadataModel model)
    {
        var scope = new HashSet<string>(StringComparer.Ordinal) { "" };
        foreach (var u in AstWalk.Collect<UsingDeclaration>(tree))
            if (u.Namespace is { Length: > 0 } ns) scope.Add(ns);
        var enclosing = AstWalk.Collect<NamespaceDeclaration>(tree).FirstOrDefault()?.Name ?? "";
        for (var ns = enclosing; ns.Length > 0;)
        {
            scope.Add(ns);
            var cut = ns.LastIndexOf('.');
            ns = cut < 0 ? "" : ns[..cut];
        }

        var byName = model.Types
            .Where(t => t.DeclaringType is null)
            .GroupBy(t => t.Name, StringComparer.Ordinal)
            .ToDictionary(g => g.Key, g => g.ToList(), StringComparer.Ordinal);

        foreach (var simple in AstWalk.Collect<SimpleType>(tree).ToList())
        {
            var name = simple.Identifier;
            if (name.Length == 0 || !byName.TryGetValue(name, out var sameName)) continue;
            var candidates = sameName
                .Where(t => scope.Contains(t.Namespace))
                .Select(t => t.FullName)
                .Distinct(StringComparer.Ordinal)
                .ToList();
            if (candidates.Count <= 1) continue;
            var resolved = simple.Annotation<TypeResolveResult>()?.Type?.GetDefinition()
                ?? (simple.Parent as TypeReferenceExpression)?.Annotation<TypeResolveResult>()?.Type?.GetDefinition();
            string? resolvedFullName = resolved?.FullName;
            if (resolved is null && simple.Parent is TypeReferenceExpression tre
                && tre.Parent is MemberReferenceExpression mr && mr.Target == tre)
            {
                resolved = mr.Annotation<MemberResolveResult>()?.Member?.DeclaringTypeDefinition;
                resolvedFullName = resolved?.FullName;
                if (resolvedFullName is null)
                {
                    // Synthesized member references carry no annotation: if exactly one
                    // candidate in scope declares the accessed member, it is the only
                    // possible target of the access.
                    var declaring = sameName
                        .Where(t => scope.Contains(t.Namespace)
                            && (t.Fields.Any(f => f.Name == mr.MemberName)
                                || t.Properties.Any(p => p.Name == mr.MemberName)
                                || t.Events.Any(e => e.Name == mr.MemberName)
                                || t.Methods.Any(m => m.Name == mr.MemberName)))
                        .ToList();
                    if (declaring.Count == 1) resolvedFullName = declaring[0].FullName;
                }
            }
            if (resolvedFullName is null || resolved?.DeclaringTypeDefinition is not null) continue;
            if (QualificationSegments(resolvedFullName, name, candidates, enclosing) is not { } segments) continue;

            AstType qualified = new SimpleType(segments[0]);
            for (var i = 1; i < segments.Length; i++)
                qualified = new MemberType { Target = qualified, MemberName = segments[i] };
            foreach (var ta in simple.TypeArguments.ToList())
            {
                ta.Detach();
                qualified.AddChild(ta, Roles.TypeArgument);
            }
            simple.ReplaceWith(qualified);
        }
    }

    /// <summary>
    /// The namespace segments to prefix <paramref name="simpleName"/> with, or null when no
    /// qualification is needed (unambiguous, or the resolved type is not among the candidates).
    /// Relative to the enclosing namespace when the resolved namespace is nested inside it.
    /// </summary>
    internal static string[]? QualificationSegments(string resolvedFullName, string simpleName,
        IReadOnlyList<string> candidateFullNames, string enclosingNamespace)
    {
        if (candidateFullNames.Count <= 1 || !candidateFullNames.Contains(resolvedFullName)) return null;
        var resolvedNs = resolvedFullName.Length == simpleName.Length
            ? ""
            : resolvedFullName[..^(simpleName.Length + 1)];
        if (resolvedNs.Length == 0) return null;
        if (enclosingNamespace.Length > 0 && resolvedNs.StartsWith(enclosingNamespace + ".", StringComparison.Ordinal))
            return resolvedNs[(enclosingNamespace.Length + 1)..].Split('.').Concat([simpleName]).ToArray();
        return resolvedNs.Split('.').Concat([simpleName]).ToArray();
    }
}
