using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Exposing a nested type in a public signature also exposes its enclosing
/// chain. Revisit the signatures of newly exposed owners until stable.
/// </summary>
public static class SignatureAccessibility
{
    private const Modifiers Access = Modifiers.Private | Modifiers.Protected | Modifiers.Internal | Modifiers.Public;

    public static void Apply(SyntaxTree tree)
    {
        var types = AstWalk.Collect<TypeDeclaration>(tree);
        var nested = types.Cast<EntityDeclaration>().Concat(AstWalk.Collect<DelegateDeclaration>(tree))
            .Where(t => t.Parent is TypeDeclaration).ToLookup(t => t.Name, StringComparer.Ordinal);
        if (nested.Count == 0) return;

        // A public field on a private helper cannot promote its own owner.
        var pending = new Queue<TypeDeclaration>(types.Where(t => t.Parent is not TypeDeclaration));
        var visited = new HashSet<TypeDeclaration>();
        while (pending.TryDequeue(out var owner))
        {
            if (!visited.Add(owner)) continue;
            foreach (var bt in owner.BaseTypes) Expose(bt, owner);
            foreach (var bound in owner.Constraints.SelectMany(c => c.BaseTypes)) Expose(bound, owner);
            foreach (var decl in owner.Members)
            {
                var access = decl.Modifiers & Access;
                var exposed = access is Modifiers.Public or Modifiers.Protected or (Modifiers.Protected | Modifiers.Internal)
                    || access == Modifiers.None && owner.ClassType == ClassType.Interface;
                if (decl is TypeDeclaration child)
                {
                    if (exposed) pending.Enqueue(child);
                    else ShapeCounters.Hit("signature-accessibility:deferred-owner");
                    continue;
                }
                if (!exposed) continue;
                if (decl is MethodDeclaration method)
                    foreach (var bound in method.Constraints.SelectMany(c => c.BaseTypes)) Expose(bound, owner);
                if (decl is DelegateDeclaration callback)
                    foreach (var bound in callback.Constraints.SelectMany(c => c.BaseTypes)) Expose(bound, owner);
                if (decl is MethodDeclaration or PropertyDeclaration or IndexerDeclaration or FieldDeclaration
                    or EventDeclaration or OperatorDeclaration or DelegateDeclaration)
                    Expose(decl.ReturnType, owner);
                var parameters = decl switch
                {
                    MethodDeclaration m => m.Parameters,
                    ConstructorDeclaration c => c.Parameters,
                    OperatorDeclaration op => op.Parameters,
                    IndexerDeclaration i => i.Parameters,
                    DelegateDeclaration d => d.Parameters,
                    _ => null,
                };
                if (parameters is not null)
                    foreach (var parameter in parameters) Expose(parameter.Type, owner);
            }
        }

        void Expose(AstType? type, TypeDeclaration owner)
        {
            if (type is null) return;
            foreach (var part in type.DescendantsAndSelf.OfType<AstType>())
            {
                // A qualification is resolved as a whole. Its generic
                // arguments are still independent parts of the signature.
                if (part.Parent is MemberType parent && parent.Target == part) continue;
                var name = part switch { SimpleType s => s.Identifier, MemberType m => m.MemberName, _ => null };
                if (name is null || !nested.Contains(name)) continue;
                var candidates = nested[name];
                if (part.Annotation<TypeResolveResult>() is { } binding)
                {
                    if (binding.Type.GetDefinition() is not { } definition) continue;
                    candidates = candidates.Where(t => definition.Equals(t.GetSymbol()));
                }
                else
                {
                    if (name.StartsWith('_') || name.StartsWith('<')) continue;
                    if (part is MemberType qualified)
                        candidates = candidates.Where(t => Matches(qualified, t));
                    else
                    {
                        // Prefer lexical scope. A same-named type inside an
                        // unrelated sibling cannot bind this unqualified use.
                        var scope = owner.AncestorsAndSelf.OfType<TypeDeclaration>()
                            .FirstOrDefault(o => candidates.Any(t => t.Parent == o));
                        if (scope is null) continue;
                        candidates = candidates.Where(t => t.Parent == scope && Matches(part, t));
                    }
                }
                if (candidates.Take(2).ToArray() is not [var target])
                {
                    ShapeCounters.Hit("signature-accessibility:declined:identity");
                    continue;
                }
                for (EntityDeclaration? t = target; t?.Parent is TypeDeclaration container; t = container)
                {
                    if ((t.Modifiers & Access) == Modifiers.Public) continue;
                    t.Modifiers = (t.Modifiers & ~Access) | Modifiers.Public;
                    if (t is TypeDeclaration promoted) pending.Enqueue(promoted);
                    ShapeCounters.Hit("signature-accessibility:promoted");
                }
            }
        }
    }

    private static bool Matches(AstType type, EntityDeclaration declaration)
    {
        var arity = declaration is TypeDeclaration td ? td.TypeParameters.Count : ((DelegateDeclaration)declaration).TypeParameters.Count;
        return type switch
        {
            SimpleType s => s.Identifier == declaration.Name && s.TypeArguments.Count == arity,
            MemberType m => m.MemberName == declaration.Name && m.TypeArguments.Count == arity
                && declaration.Parent is TypeDeclaration parent && Matches(m.Target, parent),
            _ => false,
        };
    }
}
