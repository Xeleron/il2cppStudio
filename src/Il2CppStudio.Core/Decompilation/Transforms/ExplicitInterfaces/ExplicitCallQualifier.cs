using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

/// <summary>Qualifies a bare call to an explicit implementation with the interface it belongs to.</summary>
internal static class ExplicitCallQualifier
{
    /// <summary>
    /// A caller inside the implementing type can only reach an explicit implementation through its interface
    /// (<c>((IOptimizableDescriptor)this).Optimize()</c>). Reconstructed calls to such a member print as a bare
    /// <c>Optimize()</c>, which no longer names anything (CS0103).
    /// </summary>
    public static void Apply(SyntaxTree tree)
    {
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            Dictionary<string, AstType>? explicitMembers = null;
            HashSet<string>? plainMembers = null;
            foreach (var member in type.Members)
            {
                var iface = member switch
                {
                    MethodDeclaration md => md.PrivateImplementationType,
                    PropertyDeclaration pd => pd.PrivateImplementationType,
                    IndexerDeclaration id => id.PrivateImplementationType,
                    CustomEventDeclaration ce => ce.PrivateImplementationType,
                    _ => null,
                };
                if (member is not EntityDeclaration entity) continue;
                if (iface is not null)
                    (explicitMembers ??= new Dictionary<string, AstType>(StringComparer.Ordinal)).TryAdd(entity.Name, iface);
                else
                    (plainMembers ??= new HashSet<string>(StringComparer.Ordinal)).Add(entity.Name);
            }
            if (explicitMembers is null) continue;

            var locals = new HashSet<string>(StringComparer.Ordinal);
            foreach (var entity in type.Members.OfType<EntityDeclaration>())
            {
                AstWalk.Visit<ParameterDeclaration>(entity, parameter => locals.Add(parameter.Name));
                AstWalk.Visit<VariableInitializer>(entity, v => locals.Add(v.Name));
            }

            MemberReferenceExpression Qualified(AstType iface, string name) => new(
                new ParenthesizedExpression(new CastExpression((AstType)iface.Clone(), new ThisReferenceExpression())), name);

            foreach (var node in AstWalk.Collect<IdentifierExpression>(type))
            {
                if (node.Ancestors.OfType<TypeDeclaration>().FirstOrDefault() != type) continue;
                var name = node.Identifier;
                if (!explicitMembers.TryGetValue(name, out var iface)) continue;
                if (plainMembers is not null && plainMembers.Contains(name)) continue;
                if (locals.Contains(name)) continue;
                if (node.Parent is MemberReferenceExpression mr && mr.Target == node) continue;
                if (node.Parent is AssignmentExpression assign && assign.Left == node) continue;
                if (node.Parent is DirectionExpression) continue;
                // A call target of a reconstructed inlined call: `Optimize()` -> `((IOptimizableDescriptor)this).Optimize()`.
                node.ReplaceWith(Qualified(iface, name));
            }
        }
    }
}
