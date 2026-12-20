using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Resolver;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Transforms.Hygiene;

/// <summary>Restores a constructor that ILSpy split into a primary constructor plus an explicit one.</summary>
internal static class PrimaryConstructorMerge
{
    /// <summary>
    /// ILSpy may express a constructor as a primary constructor on the type header, splitting its field assignments
    /// into initializers while an explicit constructor with the same parameters survives in the body (CS0111, and the
    /// assignments would then also run for every instance). When no other member captures the header parameters, the
    /// split assignments are moved back into that constructor and the header form is dropped, restoring one constructor.
    /// </summary>
    public static void Apply(SyntaxTree tree)
    {
        foreach (var type in AstWalk.Collect<TypeDeclaration>(tree))
        {
            if (type.PrimaryConstructorParameters.Count == 0)
            {
                RestoreParameterInitializers(type);
                continue;
            }
            var signature = HygieneNodes.JoinTypes(type.PrimaryConstructorParameters);
            var ctor = type.Members.OfType<ConstructorDeclaration>()
                .FirstOrDefault(c => !c.Modifiers.HasFlag(Modifiers.Static) && HygieneNodes.JoinTypes(c.Parameters) == signature);
            if (ctor?.Body is not BlockStatement body) continue;

            var paramNames = type.PrimaryConstructorParameters.Select(p => p.Name)
                .Where(n => !string.IsNullOrEmpty(n)).ToHashSet(StringComparer.Ordinal);
            if (paramNames.Count == 0) continue;

            var splits = new List<(FieldDeclaration Field, VariableInitializer Variable)>();
            foreach (var field in type.Members.OfType<FieldDeclaration>())
            {
                if (field.Modifiers.HasFlag(Modifiers.Static)) continue;
                foreach (var v in field.Variables)
                {
                    if (v.Initializer is null) continue;
                    if (AstWalk.Collect<IdentifierExpression>(v).Any(id => paramNames.Contains(id.Identifier)))
                        splits.Add((field, v));
                }
            }
            if (splits.Count == 0) continue;

            // A member body that reads a header parameter is reading the field the constructor assigns it to: the
            // parameter only exists in the constructor, so a name used elsewhere has to be the member. Each such use is
            // rebound to that field; only an unambiguous field (one name, one owner) is accepted.
            var capturedUses = new List<IdentifierExpression>();
            foreach (var member in type.Members)
            {
                if (member is FieldDeclaration field && splits.Any(s => s.Field == field)) continue;
                // The same name may be a parameter or local of this member, which then means that value, not the header.
                var shadowed = new HashSet<string>(member switch
                {
                    MethodDeclaration m => m.Parameters.Select(p => p.Name),
                    ConstructorDeclaration c => c.Parameters.Select(p => p.Name),
                    OperatorDeclaration o => o.Parameters.Select(p => p.Name),
                    IndexerDeclaration i => i.Parameters.Select(p => p.Name),
                    _ => Enumerable.Empty<string>(),
                }, StringComparer.Ordinal);
                foreach (var v in AstWalk.Collect<VariableInitializer>(member)) shadowed.Add(v.Name);
                capturedUses.AddRange(AstWalk.Collect<IdentifierExpression>(member)
                    .Where(id => paramNames.Contains(id.Identifier) && !shadowed.Contains(id.Identifier)));
            }
            if (capturedUses.Count > 0 && !RebindCapturedParameters(type, capturedUses)) continue;

            var hoisted = new List<Statement>(splits.Count);
            foreach (var (_, v) in splits)
            {
                hoisted.Add(new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new ThisReferenceExpression(), v.Name),
                    v.Initializer.Detach())));
                v.Initializer = null;
            }
            var original = body.Statements.ToList();
            body.Statements.Clear();
            foreach (var statement in hoisted.Concat(original)) body.Statements.Add(statement);
            type.PrimaryConstructorParameters.Clear();
        }
    }

    // A field initializer cannot refer to an ordinary constructor parameter.
    // ILSpy may have lifted the assignment out of the sole instance constructor.
    // Move the initializer and its successors together to preserve evaluation order.
    private static void RestoreParameterInitializers(TypeDeclaration type)
    {
        var constructors = type.Members.OfType<ConstructorDeclaration>().Where(c => !c.Modifiers.HasFlag(Modifiers.Static)).ToArray();
        if (constructors is not [var ctor] || ctor.Body is null || ctor.Parameters.Count == 0) return;
        var variables = type.Members.OfType<FieldDeclaration>()
            .Where(f => !f.Modifiers.HasFlag(Modifiers.Static) && !f.Modifiers.HasFlag(Modifiers.Const))
            .SelectMany(f => f.Variables).Where(v => v.Initializer is not null).ToArray();
        var first = Array.FindIndex(variables, v => AstWalk.Collect<IdentifierExpression>(v).Any(id =>
            id.Annotation<ILVariableResolveResult>()?.Variable is { Kind: VariableKind.Parameter }
            && ctor.Parameters.Any(p => p.Name == id.Identifier)));
        if (first < 0) return;
        for (var i = variables.Length - 1; i >= first; i--)
        {
            var v = variables[i];
            var store = new AssignmentExpression(new MemberReferenceExpression(new ThisReferenceExpression(), v.Name), v.Initializer.Detach());
            ctor.Body.Statements.InsertAfter(null, new ExpressionStatement(store));
        }
    }

    /// <summary>
    /// Replaces header-parameter uses in member bodies with the field they name (<c>itemDefaultSize</c> for a
    /// <c>mItemDefaultSize</c> field). Returns false when any use has no single matching field, so the caller leaves the
    /// type in its original shape rather than guessing.
    /// </summary>
    private static bool RebindCapturedParameters(TypeDeclaration type, List<IdentifierExpression> uses)
    {
        var fields = type.Members.OfType<FieldDeclaration>()
            .SelectMany(f => f.Variables.Select(v => (Name: v.Name, Static: f.Modifiers.HasFlag(Modifiers.Static))))
            .ToList();

        string? FieldFor(string parameter)
        {
            string? match = null;
            foreach (var (name, isStatic) in fields)
            {
                if (isStatic) continue;
                var trimmed = name.StartsWith('m') && name.Length > 1 && char.IsUpper(name[1]) ? name[1..]
                    : name.TrimStart('_');
                if (!string.Equals(trimmed, parameter, StringComparison.OrdinalIgnoreCase)) continue;
                if (match is not null) return null;   // ambiguous: two fields answer to the same name
                match = name;
            }
            return match;
        }

        var replacement = new Dictionary<IdentifierExpression, string>();
        foreach (var use in uses)
        {
            if (FieldFor(use.Identifier) is not { } field) return false;
            replacement[use] = field;
        }
        foreach (var (use, field) in replacement)
            use.ReplaceWith(new MemberReferenceExpression(new ThisReferenceExpression(), field));
        return true;
    }
}
