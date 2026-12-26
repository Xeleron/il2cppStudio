using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Removes a store whose target cannot be assigned to: <c>(0) = 0;</c>, <c>(0, _) = equipmentSet1;</c>,
/// <c>(value - 1) = 0;</c>.
///
/// The lifter models a two-field struct write it has no destination for as a tuple store, and a write through an
/// address it lost as a store to the literal it tracked. Neither statement can compile — a literal is not a variable —
/// and neither records anything observable: every element is either a literal (no storage) or a discard. The statement
/// is dropped when its right side has no side effects; otherwise the right side stays as a visible expression
/// statement (or a discard store) so its evaluation is preserved without the invalid target.
/// </summary>
public static class NonAssignableStoreDropper
{
    public static void Apply(AstNode root)
    {
        foreach (var statement in AstWalk.Collect<ExpressionStatement>(root))
        {
            if (!AstWalk.IsAttachedTo(statement, root)) continue;
            // `0--;` — an update of a literal, left where the lift folded a loop counter into the constant it held.
            if (statement.Expression is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } update
                && !IsAssignable(Unparenthesize(update.Expression)))
            {
                statement.Remove();
                continue;
            }
            if (statement.Expression is not AssignmentExpression { Operator: AssignmentOperatorType.Assign } assignment) continue;
            if (!HasNoAssignableTarget(assignment.Left)) continue;
            if (HasSideEffect(assignment.Right))
            {
                statement.ReplaceWith(new ExpressionStatement(StatementExpression(assignment.Right.Detach())));
                continue;
            }
            statement.Remove();
        }
    }

    private static Expression StatementExpression(Expression right)
    {
        var e = right;
        while (true)
        {
            if (e is ParenthesizedExpression p) { e = p.Expression.Detach(); continue; }
            if (e is CastExpression c) { e = c.Expression.Detach(); continue; }
            break;
        }
        if (e is InvocationExpression or ObjectCreateExpression or AssignmentExpression
            or UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
            return e;
        return new AssignmentExpression(new IdentifierExpression("_"), AssignmentOperatorType.Assign, right);
    }

    /// <summary>True when nothing on the left can hold a value: a literal, or a tuple of literals and discards.</summary>
    private static bool HasNoAssignableTarget(Expression target)
    {
        target = Unparenthesize(target);
        if (target is TupleExpression tuple)
        {
            var nonAssignable = false;
            for (var child = tuple.FirstChild; child is not null; child = child.NextSibling)
            {
                if (child is not Expression element) continue;
                element = Unparenthesize(element);
                if (element is IdentifierExpression { Identifier: "_" }) continue;   // a discard stores nothing
                // A deconstruction declaration element declares storage: `(num, _) = tuple;`
                // is a declaration, not a store to nowhere, and must stay.
                if (element is DeclarationExpression decl
                    && decl.Designation is not SingleVariableDesignation { Identifier: "_" }) return false;
                if (IsAssignable(element)) return false;
                nonAssignable = true;
            }
            return nonAssignable;
        }
        // A declaration target (`var (num, _) = tuple;`) declares storage and stays.
        if (target is DeclarationExpression) return false;
        // Any other target shape a C# assignment cannot name (a literal, a computed
        // expression) stores nowhere; both sides must be side-effect free to drop it.
        return !IsAssignable(target) && !HasSideEffect(target);
    }

    private static bool IsAssignable(Expression target) => target
        is IdentifierExpression or MemberReferenceExpression or IndexerExpression or DirectionExpression
        or PointerReferenceExpression or ThisReferenceExpression;

    [return: NotNullIfNotNull(nameof(expression))]
    private static Expression? Unparenthesize(Expression? expression)
    {
        while (expression is ParenthesizedExpression parenthesized) expression = parenthesized.Expression;
        return expression;
    }

    /// <summary>A right side worth keeping must not be dropped: no call, construction, store or increment in it.</summary>
    private static bool HasSideEffect(Expression expression)
    {
        var stack = new Stack<AstNode>(8);
        stack.Push(expression);
        while (stack.Count > 0)
        {
            var node = stack.Pop();
            if (node is InvocationExpression or ObjectCreateExpression or AssignmentExpression
                or UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }
                or DirectionExpression)
                return true;
            for (var child = node.FirstChild; child is not null; child = child.NextSibling) stack.Push(child);
        }
        return false;
    }
}
