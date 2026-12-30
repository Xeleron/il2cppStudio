using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Prints a parameterized anonymous method as the lambda it was written as: <c>delegate(int result) { … }</c> →
/// <c>result =&gt; { … }</c>.
///
/// The two forms are the same anonymous function with the same parameter list, so nothing is re-bound. The parameter
/// types are dropped, since a lambda takes them from the delegate type it converts to — the same conversion the
/// anonymous method was already doing — and the untyped form is what the source read. Two exceptions keep the types:
/// a lambda passed as a call argument, because <c>SendPacketCallback&lt;Res&gt;(packet, result =&gt; …)</c> would no
/// longer infer <c>Res</c>, which was the only place its parameter type came from; and the parameterless form
/// <c>delegate { }</c>, which converts to <em>any</em> delegate type while <c>() =&gt; { }</c> needs a target with no
/// parameters, and the target is not known here.
/// </summary>
public static class AnonymousMethodToLambda
{
    public static void Apply(AstNode root)
    {
        foreach (var method in AstWalk.Collect<AnonymousMethodExpression>(root))
        {
            if (!AstWalk.IsAttachedTo(method, root)) continue;
            if (method.Parameters.Count == 0) continue;
            var lambda = new LambdaExpression { Body = method.Body.Detach() };
            var anyModifier = method.Parameters.Any(p =>
                p.ParameterModifier != ReferenceKind.None || p.IsScopedRef);
            foreach (var parameter in method.Parameters)
            {
                var copy = (ParameterDeclaration)parameter.Clone();
                // Passing an untyped lambda to a generic method loses the argument its type parameter was inferred
                // from (`SendPacketCallback<Res>(packet, result => …)` cannot infer `Res`), so a type that is passed
                // as a call argument keeps its parameter types.
                // Untyped lambda parameters with modifiers are C# 12;
                // keep the type when a modifier is present at any version.
                // All explicit or all implicit: one modifier keeps every type.
                if (!PassedAsArgument(method) && !anyModifier)
                    copy.Type = null;
                lambda.Parameters.Add(copy);
            }
            method.ReplaceWith(lambda);
        }
    }

    private static bool PassedAsArgument(AstNode node)
    {
        var current = node;
        while (current.Parent is ParenthesizedExpression or CastExpression or NamedArgumentExpression) current = current.Parent;
        return current.Parent is InvocationExpression;
    }
}
