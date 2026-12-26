using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Eliminates residual IL2CPP null-dereference guard patterns (<c>if ((object)x != null) { body; return; } throw null;</c>,
/// <c>if ((object)x == null) throw null;</c>) and simplifies redundant <c>(object)</c> casts in null comparisons.
/// </summary>
public static class NullGuardCleaner
{
    public static void Apply(SyntaxTree tree)
    {
        if (AstWalk.HasAny<ThrowStatement>(tree))
            UnwrapNullGuards(tree);
        CleanNullComparisonCasts(tree);
    }

    /// <summary>Rewrites <c>(object)x == null</c> / <c>(object)x != null</c> across the tree without disturbing UnityEngine.Object equality.</summary>
    public static void CleanNullComparisonCasts(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (bin.Parent is null) continue;
            CastExpression? cast;
            if (IsNullLiteral(bin.Right))
                cast = Unparen(bin.Left) as CastExpression;
            else if (IsNullLiteral(bin.Left))
                cast = Unparen(bin.Right) as CastExpression;
            else
                continue;

            if (cast is not { Type: PrimitiveType { Keyword: "object" } }) continue;

            var inner = cast.Expression;
            var innerType = inner.Annotation<ResolveResult>()?.Type;
            if (innerType?.IsReferenceType == false) continue;

            var rr = bin.Annotation<ResolveResult>();
            var isEq = bin.Operator == BinaryOperatorType.Equality;

            Expression replacement;
            if (innerType is not null && !HasOverloadedEquality(innerType))
            {
                var detachedInner = inner.Detach();
                replacement = new BinaryOperatorExpression(detachedInner, bin.Operator, new NullReferenceExpression());
            }
            else
            {
                var detachedInner = inner.Detach();
                Expression pattern = isEq
                    ? new NullReferenceExpression()
                    : new UnaryOperatorExpression(UnaryOperatorType.PatternNot, new NullReferenceExpression());
                replacement = new BinaryOperatorExpression(detachedInner, BinaryOperatorType.IsPattern, pattern);
            }

            if (rr is not null) replacement.AddAnnotation(rr);
            bin.ReplaceWith(replacement);
        }
    }

    private static void UnwrapNullGuards(SyntaxTree tree)
    {
        var blocks = AstWalk.Collect<BlockStatement>(tree);
        foreach (var block in blocks)
        {
            if (block.Parent is null) continue;
            var changed = true;
            while (changed)
            {
                changed = false;
                var stmts = block.Statements.ToList();
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is not IfElseStatement ifs || ifs.Parent != block) continue;

                    // Pattern 1: if (x == null) { throw null; } [else { body }]
                    if (IsNullCheck(ifs.Condition, expectNotNull: false) && IsThrowNull(ifs.TrueStatement))
                    {
                        if (ifs.FalseStatement is null)
                        {
                            ifs.Remove();
                            changed = true;
                            break;
                        }
                        if (TryReplaceIfWithBranchStatements(block, ifs, ifs.FalseStatement, removeTrailingThrow: null))
                        {
                            changed = true;
                            break;
                        }
                    }

                    // Pattern 2: if (x != null) { body } else { throw null; }
                    if (IsNullCheck(ifs.Condition, expectNotNull: true) && IsThrowNull(ifs.FalseStatement))
                    {
                        if (TryReplaceIfWithBranchStatements(block, ifs, ifs.TrueStatement, removeTrailingThrow: null))
                        {
                            changed = true;
                            break;
                        }
                    }

                    // Pattern 3: if (x != null) { ... terminal or nested null-guard } ; throw null;
                    if (IsNullCheck(ifs.Condition, expectNotNull: true)
                        && ifs.FalseStatement is null
                        && ifs.NextSibling is ThrowStatement { Expression: NullReferenceExpression } trailingThrow
                        && i + 1 == stmts.Count - 1)
                    {
                        if (EndsWithTerminal(ifs.TrueStatement))
                        {
                            if (TryReplaceIfWithBranchStatements(block, ifs, ifs.TrueStatement, trailingThrow))
                            {
                                TrimTrailingBareReturn(block);
                                changed = true;
                                break;
                            }
                        }
                        else if (EndsWithNestedNullGuard(ifs.TrueStatement))
                        {
                            // Splice outer true-branch statements while keeping trailing `throw null;` so the next pass unwraps the inner guard.
                            if (TryReplaceIfWithBranchStatements(block, ifs, ifs.TrueStatement, removeTrailingThrow: null))
                            {
                                changed = true;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }

    private static bool TryReplaceIfWithBranchStatements(
        BlockStatement enclosingBlock,
        IfElseStatement ifs,
        Statement branch,
        ThrowStatement? removeTrailingThrow)
    {
        var extracted = ExtractStatements(branch);
        if (HasLaterLocalNameConflict(enclosingBlock, ifs, extracted))
            return false;

        foreach (var s in extracted)
            enclosingBlock.Statements.InsertBefore(ifs, s.Detach());
        ifs.Remove();
        removeTrailingThrow?.Remove();
        return true;
    }

    private static void TrimTrailingBareReturn(BlockStatement block)
    {
        if (block.Parent is not (MethodDeclaration or ConstructorDeclaration or Accessor))
            return;
        if (block.Statements.LastOrDefault() is ReturnStatement ret && ret.Expression is null)
            ret.Remove();
    }

    private static List<Statement> ExtractStatements(Statement branch) =>
        branch is BlockStatement b ? [.. b.Statements] : [branch];

    private static bool HasLaterLocalNameConflict(BlockStatement enclosingBlock, IfElseStatement ifs, List<Statement> spliced)
    {
        var declared = new HashSet<string>(StringComparer.Ordinal);
        foreach (var s in spliced)
        {
            if (s is VariableDeclarationStatement d)
                foreach (var v in d.Variables) declared.Add(v.Name);
        }
        if (declared.Count == 0) return false;

        for (var cur = ifs.NextSibling; cur is not null; cur = cur.NextSibling)
        {
            if (AstWalk.HasAny(cur, n => n is VariableInitializer vi && declared.Contains(vi.Name)
                                         || n is IdentifierExpression id && declared.Contains(id.Identifier)))
                return true;
        }
        return false;
    }

    private static bool EndsWithTerminal(Statement branch)
    {
        var stmts = ExtractStatements(branch);
        if (stmts.Count == 0) return false;
        return stmts[^1] is ReturnStatement or GotoStatement or BreakStatement or ContinueStatement or ThrowStatement;
    }

    private static bool EndsWithNestedNullGuard(Statement branch)
    {
        var stmts = ExtractStatements(branch);
        if (stmts.Count == 0 || stmts[^1] is not IfElseStatement nested) return false;
        if (nested.FalseStatement is not null || !IsNullCheck(nested.Condition, expectNotNull: true)) return false;
        return EndsWithTerminal(nested.TrueStatement) || EndsWithNestedNullGuard(nested.TrueStatement);
    }

    private static bool IsThrowNull(Statement s) => s switch
    {
        ThrowStatement { Expression: NullReferenceExpression } => true,
        BlockStatement { Statements.Count: 1 } b => b.Statements.First() is ThrowStatement { Expression: NullReferenceExpression },
        _ => false,
    };

    internal static bool IsNullCheckPublic(Expression cond, bool expectNotNull) => IsNullCheck(cond, expectNotNull);

    private static bool IsNullCheck(Expression cond, bool expectNotNull)
    {
        cond = Unparen(cond);
        if (!EmptyIfRemover.IsPure(cond)) return false;
        if (cond is BinaryOperatorExpression { Operator: BinaryOperatorType.IsPattern } ip)
        {
            return expectNotNull
                ? ip.Right is UnaryOperatorExpression { Operator: UnaryOperatorType.PatternNot, Expression: NullReferenceExpression }
                : ip.Right is NullReferenceExpression;
        }
        if (cond is BinaryOperatorExpression bin
            && ((expectNotNull && bin.Operator == BinaryOperatorType.InEquality)
                || (!expectNotNull && bin.Operator == BinaryOperatorType.Equality)))
        {
            return IsNullLiteral(bin.Right) || IsNullLiteral(bin.Left);
        }
        return false;
    }

    private static bool IsNullLiteral(Expression? e) => Unparen(e) is NullReferenceExpression;

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? Unparen(Expression? e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }

    private static bool HasOverloadedEquality(IType type)
    {
        if (type.IsKnownType(KnownTypeCode.String) || type.IsKnownType(KnownTypeCode.Object))
            return false;
        return type.GetMethods(m => m.IsOperator && m.Name is "op_Equality" or "op_Inequality").Any();
    }
}
