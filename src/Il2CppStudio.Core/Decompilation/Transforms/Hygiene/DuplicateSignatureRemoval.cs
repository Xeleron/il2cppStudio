using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Drops members that repeat a name and parameter list, which C# forbids.</summary>
internal static class DuplicateSignatureRemoval
{
    /// <summary>
    /// Two members with one name and one parameter list are legal in IL but not in C# (CS0111). Metadata occasionally
    /// carries such a pair for a type (a duplicated constructor, a method whose only difference was its return type),
    /// so the first definition wins and later duplicates are dropped; a body is preferred over a declaration.
    /// </summary>
    public static void Apply(SyntaxTree tree)
    {
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            Dictionary<string, EntityDeclaration>? seen = null;
            foreach (var member in type.Members.ToList())
            {
                if (!TrySignature(member, out var signature)) continue;
                seen ??= new Dictionary<string, EntityDeclaration>(StringComparer.Ordinal);
                if (!seen.TryGetValue(signature, out var existing))
                {
                    seen[signature] = member;
                    continue;
                }
                if (HasBody(existing) || !HasBody(member))
                {
                    member.Remove();
                    continue;
                }
                existing.Remove();
                seen[signature] = member;
            }
        }
    }

    private static bool TrySignature(EntityDeclaration member, out string signature)
    {
        switch (member)
        {
            case ConstructorDeclaration ctor:
                // A type's static constructor is a separate C# member from a parameterless instance constructor, so the
                // static marker has to be part of the key or one of the two would be dropped as a duplicate.
                signature = (ctor.Modifiers.HasFlag(Modifiers.Static) ? "static .ctor(" : ".ctor(")
                    + HygieneNodes.JoinTypes(ctor.Parameters) + ")";
                return true;
            case MethodDeclaration method:
                // A differing return type is not a duplicate C# member: overload-by-return-type pairs are the raw shape
                // of an explicit interface implementation, which ExplicitImplementationFixer restores. The same
                // holds for explicit implementations of one member through two interfaces (e.g. IDictionary and
                // IOrderedDictionary both declaring GetEnumerator returning IDictionaryEnumerator): the
                // private implementation type is part of the member's identity, so it keys the signature.
                var iface = method.PrivateImplementationType is null ? "" : method.PrivateImplementationType + ".";
                signature = iface + method.ReturnType + " " + method.Name + "`" + method.TypeParameters.Count
                    + "(" + HygieneNodes.JoinTypes(method.Parameters) + ")";
                return true;
            default:
                signature = string.Empty;
                return false;
        }
    }

    private static bool HasBody(EntityDeclaration member) =>
        member is MethodDeclaration { Body: not null } or ConstructorDeclaration { Body: not null };
}
