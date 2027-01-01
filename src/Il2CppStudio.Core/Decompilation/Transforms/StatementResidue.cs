using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Stmt throws and takes only a description. Keep each operand at the original
/// site before the marker, in source order. Moving whole expressions preserves
/// casts, exceptions, short circuiting and the unselected arms of conditionals.
/// </summary>
internal sealed class StatementResidue(ExpressionStatement site)
{
    private readonly List<Statement> evaluations = [];
    private HashSet<string>? occupied;

    internal sealed class Retained;

    internal static bool IsStatement(Expression value) => value switch
    {
        InvocationExpression or AssignmentExpression => true,
        // ILSpy wraps the whole ?. chain. Only a chain ending in a call
        // can stand alone, and that call may return void (CS0815).
        UnaryOperatorExpression { Operator: UnaryOperatorType.NullConditionalRewrap, Expression: InvocationExpression } => true,
        UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
            or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement or UnaryOperatorType.Await } => true,
        // C# 9 rejects a bare delegate creation (CS0201). Synthesized
        // new D(target.Method) can lack resolution info, so require proof
        // of ordinary construction before printing a one-argument new alone.
        ObjectCreateExpression { Arguments.Count: 1 } creation =>
            (creation.Type.Annotation<TypeResolveResult>()?.Type.Kind ?? creation.Annotation<ResolveResult>()?.Type.Kind)
                is TypeKind.Class or TypeKind.Struct,
        ObjectCreateExpression => true,
        _ => false,
    };

    internal static bool Inert(Expression value) => value is PrimitiveExpression or NullReferenceExpression
        or DefaultValueExpression or ThisReferenceExpression or BaseReferenceExpression or TypeReferenceExpression
        or TypeOfExpression or LambdaExpression or AnonymousMethodExpression or OutVarDeclarationExpression
        || value is IdentifierExpression id && id.GetSymbol() is not IProperty;

    internal string Operand(Expression value)
    {
        value = CompileFixups.UnwrapParens(value);
        if (value is NamedArgumentExpression named) return named.Name + ": " + Operand(named.Expression);
        if (value is DirectionExpression direction)
        {
            if (direction.Expression is IdentifierExpression or DeclarationExpression) return direction.ToString();
            return direction.FieldDirection.ToString().ToLowerInvariant() + " " + Operand(direction.Expression);
        }
        if (Inert(value)) return value.ToString();
        return Evaluate(value);
    }

    internal string Evaluate(Expression expression)
    {
        Statement evaluation;
        if (IsStatement(expression))
            evaluation = new ExpressionStatement(expression.Detach());
        else if (site.Parent is ForStatement loop && loop.EmbeddedStatement != site)
            evaluation = new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("_"), expression.Detach()));
        else
            evaluation = new VariableDeclarationStatement(new SimpleType("var"), FreshName(), expression.Detach());
        evaluation.AddAnnotation(new Retained());
        evaluations.Add(evaluation);
        return $"#{evaluations.Count}";
    }

    // A discarded construction is fully accounted for by its evaluation.
    // There is no missing operation to mark with a throwing Stmt.
    internal void KeepConstruction(ObjectCreateExpression creation)
    {
        Evaluate(creation);
        InsertBefore(site, evaluations);
        site.Remove();
    }

    private string FreshName()
    {
        occupied ??= (site.Ancestors.OfType<EntityDeclaration>().FirstOrDefault() ?? site.Ancestors.Last())
            .Descendants.OfType<Identifier>().Select(id => id.Name).ToHashSet(StringComparer.Ordinal);
        var i = evaluations.Count + 1;
        while (!occupied.Add("_stmtResidue" + i)) i++;
        return "_stmtResidue" + i;
    }

    internal void Emit(string description, string? counter = null)
    {
        if (counter is not null) ShapeCounters.Hit(counter);
        var marker = new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"), new PrimitiveExpression(description));
        marker.AddAnnotation(new Retained());
        site.Expression = marker;
        InsertBefore(site, evaluations);
    }

    private static void InsertBefore(ExpressionStatement statement, List<Statement> evaluations)
    {
        if (evaluations.Count == 0) return;
        if (statement.Parent is BlockStatement block)
        {
            foreach (var evaluation in evaluations) block.Statements.InsertBefore(statement, evaluation);
        }
        else if (statement.Parent is ForStatement loop && loop.EmbeddedStatement != statement)
        {
            var header = loop.Initializers.Contains(statement) ? loop.Initializers : loop.Iterators;
            foreach (var evaluation in evaluations) header.InsertBefore(statement, evaluation);
        }
        else
        {
            // In particular, never hoist an evaluation out of a conditional.
            var replacement = new BlockStatement();
            statement.ReplaceWith(replacement);
            foreach (var evaluation in evaluations) replacement.Add(evaluation);
            replacement.Add(statement);
        }
    }
}
