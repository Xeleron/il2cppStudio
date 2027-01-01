using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// A write to a literal or a computed value has lost its destination. Evaluate
/// the recoverable operands once and leave the missing write visible.
/// </summary>
public static class NonAssignableStoreDropper
{
    public static void Apply(AstNode root)
    {
        foreach (var statement in AstWalk.Collect<ExpressionStatement>(root))
        {
            if (!AstWalk.IsAttachedTo(statement, root)) continue;
            if (statement.Expression is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } update
                && !IsAssignable(CompileFixups.UnwrapParens(update.Expression)))
            {
                var residue = new StatementResidue(statement);
                residue.Emit($"unresolved {update.Operator} of {residue.Operand(update.Expression)}", "silent:nonassignable:update");
                continue;
            }
            if (statement.Expression is not AssignmentExpression assignment || !HasNoAssignableTarget(assignment.Left)) continue;
            var store = new StatementResidue(statement);
            var left = CompileFixups.UnwrapParens(assignment.Left);
            var target = left is TupleExpression tuple
                ? "(" + string.Join(", ", tuple.Children.OfType<Expression>().ToArray().Select(store.Operand)) + ")"
                : store.Operand(left);
            store.Emit($"unresolved store {target} ({assignment.Operator}) {store.Operand(assignment.Right)}",
                left is TupleExpression ? "silent:nonassignable:tuple" : "silent:nonassignable:store");
        }
    }

    private static bool HasNoAssignableTarget(Expression target)
    {
        target = CompileFixups.UnwrapParens(target);
        if (target is not TupleExpression tuple) return !IsAssignable(target);
        var invalid = false;
        foreach (var child in tuple.Children.OfType<Expression>())
        {
            var element = CompileFixups.UnwrapParens(child);
            if (element is IdentifierExpression { Identifier: "_" } id && CompileFixups.IsDiscard(id)) continue;
            if (IsAssignable(element)) return false;
            invalid = true;
        }
        return invalid;
    }

    private static bool IsAssignable(Expression target) => target
        is IdentifierExpression or MemberReferenceExpression or IndexerExpression or DirectionExpression
        or PointerReferenceExpression or ThisReferenceExpression or DeclarationExpression or TupleExpression
        or UnaryOperatorExpression { Operator: UnaryOperatorType.Dereference }
        || target is InvocationExpression invocation && invocation.GetSymbol() is IMethod { ReturnType.Kind: TypeKind.ByReference };
}
