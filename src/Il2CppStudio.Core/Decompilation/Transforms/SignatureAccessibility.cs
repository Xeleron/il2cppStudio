using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A <c>public</c>/<c>protected</c> member whose signature names a nested type that is only <c>private</c> or
/// <c>internal</c> is CS0050/CS0052 — the type is not visible where the member is. The same holds for the base type of
/// a public nested type (CS0060). IL2CPP bodies reach such types through their declaring type, so the metadata often
/// keeps them private even though a protected member exposes them; the declaration is widened to <c>public</c> (and
/// its enclosing chain, which must be visible too).
/// </summary>
public static class SignatureAccessibility
{
    private const Modifiers Access = Modifiers.Private | Modifiers.Protected | Modifiers.Internal | Modifiers.Public;

    public static void Apply(SyntaxTree tree)
    {
        var types = AstWalk.Collect<TypeDeclaration>(tree);
        var nested = new Dictionary<string, List<EntityDeclaration>>(StringComparer.Ordinal);
        foreach (var td in types)
        {
            if (td.Parent is not TypeDeclaration) continue;
            if (!nested.TryGetValue(td.Name, out var list)) nested[td.Name] = list = [];
            list.Add(td);
        }
        // Delegate declarations are EntityDeclarations, not TypeDeclarations, but a wider
        // member exposing one has the same accessibility requirement (CS0052).
        foreach (var dd in AstWalk.Collect<DelegateDeclaration>(tree))
        {
            if (dd.Parent is not TypeDeclaration) continue;
            if (!nested.TryGetValue(dd.Name, out var list)) nested[dd.Name] = list = [];
            list.Add(dd);
        }
        if (nested.Count == 0) return;

        // A public member of a private or internal nested type cannot expose
        // that type to callers outside the assembly. In particular, a field of
        // its own type must not promote the owner and all its other fields.
        var pending = new Queue<TypeDeclaration>(types.Where(t => t.Parent is not TypeDeclaration));
        var visited = new HashSet<TypeDeclaration>();
        var used = new HashSet<string>(StringComparer.Ordinal);
        while (pending.Count != 0)
        {
            while (pending.TryDequeue(out var owner))
            {
                if (!visited.Add(owner)) continue;
                foreach (var bt in owner.BaseTypes) AddSimpleTypes(bt, used);
                foreach (var decl in owner.Members)
                {
                    if (decl is TypeDeclaration child)
                    {
                        if (IsExposed(child.Modifiers & Access)) pending.Enqueue(child);
                        else Diagnostics.ShapeCounters.Hit("signature-accessibility:deferred-owner");
                        continue;
                    }
                    if (!IsExposed(decl.Modifiers & Access)) continue;
                    var typeNodes = decl switch
                    {
                        MethodDeclaration m => new[] { m.ReturnType }.Concat(m.Parameters.Select(p => p.Type)),
                        ConstructorDeclaration c => c.Parameters.Select(p => p.Type),
                        PropertyDeclaration p => new[] { p.ReturnType },
                        IndexerDeclaration i => new[] { i.ReturnType },
                        FieldDeclaration f => new[] { f.ReturnType },
                        EventDeclaration e => new[] { e.ReturnType },
                        _ => Enumerable.Empty<AstType>(),
                    };
                    foreach (var typeNode in typeNodes)
                        if (typeNode is not null) AddSimpleTypes(typeNode, used);
                }
            }

            foreach (var name in used)
            {
                if (!nested.TryGetValue(name, out var candidates)) continue;
                foreach (var td in candidates)
                {
                    if ((td.Modifiers & Access) is Modifiers.Public) continue;
                    // Compiler-generated helpers (__c, <...>c, _...d__) are not part of the API: promoting one to public
                    // would expose the internal anonymous/closure types its members mention, which is CS0052 again.
                    if (td.Name.StartsWith('_') || td.Name.StartsWith('<')) continue;
                    td.Modifiers = (td.Modifiers & ~Access) | Modifiers.Public;
                    if (td is TypeDeclaration promoted) pending.Enqueue(promoted);
                    Diagnostics.ShapeCounters.Hit("signature-accessibility:promoted");
                    // A public nested type inside an invisible enclosing type is still invisible.
                    for (var parent = td.Parent as TypeDeclaration; parent is not null && parent.Parent is TypeDeclaration; parent = parent.Parent as TypeDeclaration)
                        if ((parent.Modifiers & Access) is not Modifiers.Public)
                        {
                            parent.Modifiers = (parent.Modifiers & ~Access) | Modifiers.Public;
                            pending.Enqueue(parent);
                            Diagnostics.ShapeCounters.Hit("signature-accessibility:promoted");
                        }
                }
            }
            used.Clear();
        }
    }

    private static void AddSimpleTypes(AstNode node, HashSet<string> dest)
    {
        if (node is SimpleType { Identifier: { } rootName }) dest.Add(rootName);
        AstWalk.Visit<SimpleType>(node, st => { if (st.Identifier is { } name) dest.Add(name); });
    }

    private static bool IsExposed(Modifiers access) =>
        access is Modifiers.Public or Modifiers.Protected or (Modifiers.Protected | Modifiers.Internal);
}
