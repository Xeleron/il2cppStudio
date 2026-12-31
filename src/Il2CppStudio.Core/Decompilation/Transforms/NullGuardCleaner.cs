using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.CSharp;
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
        CastNullReceivers(tree);
        RespellNullConditionalAssignments(tree);
        // RespellVarNullOutLocals runs only at print time: hoisting an
        // out-var declaration mints an invalid temp initializer.
    }

    /// <summary>Null-conditional assignment (<c>a?["k"] = v</c>) is C# 14; the
    /// explicit null check is the same statement at every version. Only a
    /// side-effect-free receiver chain is duplicated.</summary>
    public static void RespellNullConditionalAssignments(SyntaxTree tree)
    {
        foreach (var statement in AstWalk.Collect<ExpressionStatement>(tree))
        {
            if (statement.Expression is not AssignmentExpression
                { Operator: AssignmentOperatorType.Assign } assign) continue;
            Expression? receiver = assign.Left switch
            {
                IndexerExpression { Target: UnaryOperatorExpression
                    { Operator: UnaryOperatorType.NullConditional } conditional } => conditional.Expression,
                MemberReferenceExpression { Target: UnaryOperatorExpression
                    { Operator: UnaryOperatorType.NullConditional } conditional } => conditional.Expression,
                _ => null,
            };
            if (receiver is null || !IsSideEffectFreeChain(receiver)) continue;
            if (statement.Parent is not BlockStatement) continue;
            var target = (Expression)assign.Left.Clone();
            switch (target)
            {
                case IndexerExpression indexer:
                    indexer.Target = ((UnaryOperatorExpression)indexer.Target!).Expression.Detach();
                    break;
                case MemberReferenceExpression member:
                    member.Target = ((UnaryOperatorExpression)member.Target!).Expression.Detach();
                    break;
            }
            var guarded = new IfElseStatement
            {
                Condition = new BinaryOperatorExpression(receiver.Clone(),
                    BinaryOperatorType.InEquality, new NullReferenceExpression()),
                TrueStatement = new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(target, assign.Right.Clone())),
                },
            };
            statement.ReplaceWith(guarded);
            Diagnostics.ShapeCounters.Hit("null-conditional-assignment:explicit-check");
        }
    }

    private static bool IsSideEffectFreeChain(Expression expression) => expression switch
    {
        IdentifierExpression or ThisReferenceExpression => true,
        MemberReferenceExpression member => IsSideEffectFreeChain(member.Target),
        ParenthesizedExpression paren => IsSideEffectFreeChain(paren.Expression),
        _ => false,
    };

    /// <summary><c>var x = null;</c> whose only use is an <c>out</c> argument
    /// (CS0815): the declaration moves to the call as <c>out var x</c>, which
    /// is what the source shape proves.</summary>
    public static void RespellVarNullOutLocals(SyntaxTree tree)
    {
        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(tree))
        {
            if (decl.Type is not SimpleType { Identifier: "var" }
                || decl.Variables.Count != 1) continue;
            var variable = decl.Variables.Single();
            if (variable.Initializer is not NullReferenceExpression) continue;
            var scope = decl.GetParent<BlockStatement>();
            if (scope is null) continue;
            var uses = AstWalk.Collect<IdentifierExpression>(scope)
                .Where(id => id.Identifier == variable.Name).ToList();
            if (uses.Count != 1) continue;
            var use = uses[0];
            if (use.Parent is not DirectionExpression { FieldDirection: FieldDirection.Out } direction)
                continue;
            direction.ReplaceWith(new OutVarDeclarationExpression(
                new SimpleType("var"), variable.Name));
            decl.Remove();
            Diagnostics.ShapeCounters.Hit("var-null:out-var");
        }
    }

    /// <summary>A lost receiver spelled <c>null.member</c> does not bind (CS0023).
    /// Casting the placeholder to the member's declaring type keeps the loss
    /// visible while letting the source compile.</summary>
    public static void CastNullReceivers(SyntaxTree tree)
    {
        var typeBuilder = new TypeSystemAstBuilder { AlwaysUseGlobal = true };
        foreach (var member in AstWalk.Collect<MemberReferenceExpression>(tree,
                     static m => m.Target is NullReferenceExpression))
        {
            var declaring = member.Annotation<MemberResolveResult>()?.Member?.DeclaringType;
            if (declaring is not { IsReferenceType: true }) continue;
            member.Target.ReplaceWith(new CastExpression(
                typeBuilder.ConvertType(declaring), new NullReferenceExpression()));
            Diagnostics.ShapeCounters.Hit("null-receiver:cast-declaring-type");
        }
    }

    /// <summary>Rewrites <c>(object)x == null</c> / <c>(object)x != null</c> across the tree without disturbing UnityEngine.Object equality.</summary>
    public static void CleanNullComparisonCasts(SyntaxTree tree)
    {
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (bin.Parent is null) continue;
            // struct == (object)nullableStruct does not bind (CS0019); the
            // lifted equality struct == nullableStruct is the same comparison.
            foreach (var (castSide, otherSide) in new[] { (bin.Left, bin.Right), (bin.Right, bin.Left) })
            {
                if (Unparen(castSide) is not CastExpression { Type: PrimitiveType { Keyword: "object" } } objectCast) continue;
                var castInnerType = objectCast.Expression.Annotation<ResolveResult>()?.Type;
                var otherType = Unparen(otherSide)?.Annotation<ResolveResult>()?.Type;
                if (castInnerType is null || otherType is null) continue;
                var nullable = NullableType.IsNullable(castInnerType) ? castInnerType
                    : NullableType.IsNullable(otherType) ? otherType : null;
                var plain = NullableType.IsNullable(castInnerType) ? otherType : castInnerType;
                if (nullable is null || nullable.TypeArguments.Count != 1 || !nullable.TypeArguments[0].Equals(plain)) continue;
                objectCast.ReplaceWith(objectCast.Expression.Detach());
                Diagnostics.ShapeCounters.Hit("equality:object-cast-nullable-struct");
                break;
            }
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
            // The merged annotation can claim object while the printed
            // expression is a conditional over value-typed branches; a null
            // pattern on that does not bind (CS0037). The object cast boxes,
            // so it stays whenever a branch is proven non-nullable value.
            if (IsProvenNonNullableValue(inner)) continue;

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

    /// <summary>
    /// Below C# 9, <c>x is not null</c> respells to <c>!(x is null)</c>:
    /// exact, subject evaluated once, no user-defined equality binds.
    /// </summary>
    public static void RespellNotPatterns(SyntaxTree tree, LanguageVersion languageVersion)
    {
        if (CSharpLanguageVersions.Normalize(languageVersion) >= LanguageVersion.CSharp9_0) return;
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(tree, static b =>
            b.Operator == BinaryOperatorType.IsPattern
            && b.Right is UnaryOperatorExpression { Operator: UnaryOperatorType.PatternNot, Expression: NullReferenceExpression }))
        {
            if (bin.Parent is null) continue;
            var subject = bin.Left.Detach();
            var isNull = new BinaryOperatorExpression(subject, BinaryOperatorType.IsPattern, new NullReferenceExpression());
            bin.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.Not,
                new ParenthesizedExpression(isNull)));
        }
    }

    /// <summary>True when the printed expression's own shape proves a non-nullable value type,
    /// whatever its merged annotation claims: a conditional with a value-typed branch, a cast to a
    /// primitive value type, a value literal, or a reinterpretation to a primitive value type.</summary>
    private static bool IsProvenNonNullableValue(Expression expr)
    {
        expr = Unparen(expr) ?? expr;
        switch (expr)
        {
            case ConditionalExpression conditional:
                return IsProvenNonNullableValue(conditional.TrueExpression)
                    || IsProvenNonNullableValue(conditional.FalseExpression);
            case CastExpression cast:
                return IsPrimitiveValueType(cast.Type);
            case PrimitiveExpression primitive:
                return primitive.Value is not null and not string;
            case InvocationExpression { Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } member }:
                return IsPrimitiveValueType(member.TypeArguments.SingleNode());
            case BinaryOperatorExpression binary:
                // Comparisons and logical operators always produce bool.
                return binary.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality
                    or BinaryOperatorType.LessThan or BinaryOperatorType.LessThanOrEqual
                    or BinaryOperatorType.GreaterThan or BinaryOperatorType.GreaterThanOrEqual
                    or BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr
                    or BinaryOperatorType.IsPattern;
            case UnaryOperatorExpression unary:
                return unary.Operator is UnaryOperatorType.Not or UnaryOperatorType.BitNot
                    or UnaryOperatorType.Minus or UnaryOperatorType.Plus;
            default:
                var type = expr.Annotation<ResolveResult>()?.Type
                    ?? expr.Annotation<LocalResolveResult>()?.Type;
                return type is { IsReferenceType: false, Kind: not TypeKind.TypeParameter }
                    && !NullableType.IsNullable(type);
        }
    }

    private static bool IsPrimitiveValueType(AstType type) => type switch
    {
        PrimitiveType primitive => primitive.Keyword is "bool" or "byte" or "sbyte" or "char"
            or "decimal" or "double" or "float" or "int" or "uint" or "long" or "ulong"
            or "short" or "ushort" or "nint" or "nuint",
        SimpleType { TypeArguments.Count: 0 } simple => simple.Identifier is "Boolean" or "Byte"
            or "SByte" or "Char" or "Decimal" or "Double" or "Single" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Int16" or "UInt16" or "IntPtr" or "UIntPtr",
        MemberType { TypeArguments.Count: 0 } member => member.MemberName is "Boolean" or "Byte"
            or "SByte" or "Char" or "Decimal" or "Double" or "Single" or "Int32" or "UInt32"
            or "Int64" or "UInt64" or "Int16" or "UInt16" or "IntPtr" or "UIntPtr",
        _ => false,
    };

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

    private static bool IsThrowNull(Statement? s) => s switch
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
