using System.Diagnostics.CodeAnalysis;
using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Rewrites MSVC <c>test eax, eax</c> pre-increment snapshot comparisons
/// (<c>int tmp = target; target++; if (tmp == K)</c>) into post-increment comparisons
/// (<c>target++; if (target == K + 1)</c>), resolving simple block aliases along the way.
/// </summary>
public static class PreIncrementSnapshotNormalizer
{
    public static void Apply(SyntaxTree tree)
    {
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = entity switch
            {
                MethodDeclaration m => m.Body,
                ConstructorDeclaration c => c.Body,
                Accessor a => a.Body,
                OperatorDeclaration o => o.Body,
                DestructorDeclaration d => d.Body,
                _ => null,
            };
            if (body is null) continue;

            var paramNames = CollectParamNames(entity);
            var blocks = new List<BlockStatement> { body };
            AstWalk.CollectInto(body, blocks);
            blocks.Reverse();

            foreach (var block in blocks)
            {
                if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body))
                    continue;
                NormalizeBlock(body, block, paramNames);
            }
        }
    }

    private static void NormalizeBlock(BlockStatement methodBody, BlockStatement block, HashSet<string> paramNames)
    {
        var changed = true;
        while (changed)
        {
            changed = false;
            var stmts = block.Statements.ToList();
            var aliases = BuildAliases(stmts);

            // First, fold aliased `+ 1` increments (`alias.field = root.field + 1;` -> `root.field++;`).
            foreach (var stmt in stmts)
            {
                if (stmt is ExpressionStatement
                    {
                        Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var lhs, Right: var rhs } assign
                    }
                    && IsPureLValue(lhs)
                    && TryMatchIncrementRhs(rhs, lhs, aliases, snapshotName: null, out var canonicalTarget))
                {
                    var incTarget = canonicalTarget is not null ? (Expression)canonicalTarget.Clone() : (Expression)lhs.Clone();
                    assign.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, incTarget));
                    changed = true;
                    break;
                }
            }
            if (changed) continue;

            for (var i = 0; i < stmts.Count; i++)
            {
                if (!TryParseSnapshotStatement(stmts[i], out var tmpName, out var targetExpr, out var isDecl, out var snapshotAssign))
                    continue;
                if (paramNames.Contains(tmpName))
                    continue;

                // Find the immediately following increment of `targetExpr` (skipping only pure alias declarations).
                var incIdx = i + 1;
                while (incIdx < stmts.Count && IsPureAliasDecl(stmts[incIdx], tmpName, targetExpr))
                    incIdx++;
                if (incIdx >= stmts.Count) continue;

                if (!TryMatchIncrementStmt(stmts[incIdx], targetExpr, tmpName, aliases, out var incAssignToRewrite, out var rewrittenTarget))
                    continue;

                // Find the next non-alias-decl statement whose expression/condition compares `tmpName == K` or `tmpName != K`.
                var cmpIdx = incIdx + 1;
                while (cmpIdx < stmts.Count && IsPureAliasDecl(stmts[cmpIdx], tmpName, targetExpr))
                    cmpIdx++;
                if (cmpIdx >= stmts.Count) continue;

                var cmpExpr = FindSinglePreIncrementComparison(stmts[cmpIdx], tmpName, out var targetCompareLiteral);
                if (cmpExpr is null || targetCompareLiteral is null) continue;

                if (!IsOnlyMethodUseOfLocal(methodBody, tmpName, isDecl ? null : snapshotAssign, cmpExpr))
                    continue;

                // Ensure any pure increment form `target = tmp + 1` or `target = target + 1` becomes `target++`.
                var canonicalIncTarget = rewrittenTarget ?? ResolveCanonicalExpr(targetExpr, aliases);
                if (incAssignToRewrite is not null)
                    incAssignToRewrite.ReplaceWith(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, (Expression)canonicalIncTarget.Clone()));

                var cmpTargetClone = (Expression)canonicalIncTarget.Clone();
                if (cmpExpr.Left is IdentifierExpression lId && lId.Identifier == tmpName)
                {
                    cmpExpr.Left = cmpTargetClone;
                    cmpExpr.Right = targetCompareLiteral;
                }
                else
                {
                    cmpExpr.Right = cmpTargetClone;
                    cmpExpr.Left = targetCompareLiteral;
                }

                stmts[i].Remove();
                changed = true;
                break;
            }
        }
    }

    private static bool TryParseSnapshotStatement(
        Statement stmt,
        out string tmpName,
        out Expression targetExpr,
        out bool isDecl,
        out AssignmentExpression? assignExpr)
    {
        tmpName = "";
        targetExpr = null!;
        isDecl = false;
        assignExpr = null;

        if (stmt is VariableDeclarationStatement { Variables.Count: 1 } vds
            && !(vds.Type is ComposedType { HasRefSpecifier: true })
            && IsIntegralType(vds.Type)
            && vds.Variables.Single() is { Initializer: {} init } v
            && IsPureLValue(init))
        {
            tmpName = v.Name;
            targetExpr = init;
            isDecl = true;
            return true;
        }

        if (stmt is ExpressionStatement
            {
                Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var rhs } a
            }
            && IsPureLValue(rhs))
        {
            tmpName = lhs.Identifier;
            targetExpr = rhs;
            isDecl = false;
            assignExpr = a;
            return true;
        }

        return false;
    }

    private static bool IsIntegralType(AstType t) => t switch
    {
        PrimitiveType pt => pt.Keyword is "int" or "long" or "uint" or "ulong" or "short" or "ushort" or "byte" or "sbyte",
        SimpleType st => st.Identifier is "Int32" or "Int64" or "var",
        _ => false,
    };

    private static bool TryMatchIncrementStmt(
        Statement stmt,
        Expression snapshotTarget,
        string tmpName,
        Dictionary<string, Expression> aliases,
        out AssignmentExpression? assignToRewrite,
        out Expression? canonicalTarget)
    {
        assignToRewrite = null;
        canonicalTarget = null;
        if (stmt is not ExpressionStatement es) return false;

        switch (es.Expression)
        {
            case UnaryOperatorExpression
            {
                Operator: UnaryOperatorType.PostIncrement or UnaryOperatorType.Increment,
                Expression: var operand
            } when SameLValue(operand, snapshotTarget, aliases):
                canonicalTarget = PreferMoreDirectLValue(operand, snapshotTarget, aliases);
                return true;

            case AssignmentExpression
            {
                Operator: AssignmentOperatorType.Add,
                Left: var addLhs,
                Right: var addRhs
            } when SameLValue(addLhs, snapshotTarget, aliases) && TryGetIntLiteral(addRhs, out var delta) && delta == 1:
                canonicalTarget = PreferMoreDirectLValue(addLhs, snapshotTarget, aliases);
                return true;

            case AssignmentExpression
            {
                Operator: AssignmentOperatorType.Assign,
                Left: var lhs,
                Right: var rhs
            } assign when SameLValue(lhs, snapshotTarget, aliases)
                && TryMatchIncrementRhs(rhs, lhs, aliases, tmpName, out var rhsTarget):
                assignToRewrite = assign;
                canonicalTarget = PreferMoreDirectLValue(rhsTarget ?? lhs, snapshotTarget, aliases);
                return true;

            default:
                return false;
        }
    }

    private static bool TryMatchIncrementRhs(
        Expression rhs,
        Expression lhs,
        Dictionary<string, Expression> aliases,
        string? snapshotName,
        out Expression? matchedBase)
    {
        matchedBase = null;
        rhs = Unparen(rhs);
        if (rhs is not BinaryOperatorExpression { Operator: BinaryOperatorType.Add } add)
            return false;

        Expression? baseExpr = null;
        if (TryGetIntLiteral(add.Right, out var rLit) && rLit == 1)
            baseExpr = Unparen(add.Left);
        else if (TryGetIntLiteral(add.Left, out var lLit) && lLit == 1)
            baseExpr = Unparen(add.Right);

        if (baseExpr is null) return false;

        if (snapshotName is not null && baseExpr is IdentifierExpression snapId && snapId.Identifier == snapshotName)
        {
            matchedBase = lhs;
            return true;
        }
        if (SameLValue(baseExpr, lhs, aliases))
        {
            matchedBase = PreferMoreDirectLValue(baseExpr, lhs, aliases);
            return true;
        }
        return false;
    }

    private static BinaryOperatorExpression? FindSinglePreIncrementComparison(
        Statement stmt,
        string tmpName,
        out Expression? incrementedLiteral)
    {
        incrementedLiteral = null;
        AstNode? searchRoot = stmt switch
        {
            IfElseStatement ifs => ifs.Condition,
            ExpressionStatement es => es.Expression,
            VariableDeclarationStatement vds => vds,
            _ => null,
        };
        if (searchRoot is null) return null;

        // Do not cross into nested statements inside `if` when searching its condition;
        // ensure no references to `tmpName` exist outside the matched comparison in `stmt`.
        var comparisons = new List<BinaryOperatorExpression>();
        foreach (var bin in AstWalk.Collect<BinaryOperatorExpression>(searchRoot, static b =>
            b.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality))
        {
            if (IsComparisonWithLiteral(bin, tmpName, out _))
                comparisons.Add(bin);
        }
        if (searchRoot is BinaryOperatorExpression rootBin
            && rootBin.Operator is BinaryOperatorType.Equality or BinaryOperatorType.InEquality
            && IsComparisonWithLiteral(rootBin, tmpName, out _))
        {
            comparisons.Add(rootBin);
        }
        if (comparisons.Count != 1) return null;

        var targetCmp = comparisons[0];
        if (!IsComparisonWithLiteral(targetCmp, tmpName, out var incLit))
            return null;

        incrementedLiteral = incLit;
        return targetCmp;
    }

    private static bool IsComparisonWithLiteral(BinaryOperatorExpression bin, string tmpName, out Expression? incrementedLiteral)
    {
        incrementedLiteral = null;
        Expression? litExpr = null;
        if (bin.Left is IdentifierExpression lId && lId.Identifier == tmpName)
            litExpr = Unparen(bin.Right);
        else if (bin.Right is IdentifierExpression rId && rId.Identifier == tmpName)
            litExpr = Unparen(bin.Left);

        if (litExpr is null) return false;

        switch (litExpr)
        {
            case PrimitiveExpression { Value: int i } when i < int.MaxValue:
                incrementedLiteral = MakeSignedLiteral(i + 1);
                return true;
            case PrimitiveExpression { Value: long l } when l < long.MaxValue:
                incrementedLiteral = MakeSignedLongLiteral(l + 1L);
                return true;
            case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression { Value: int ni } }:
                // Handles `-K` literal syntax produced by C# output/AST (`-1 + 1 == 0`).
                long negVal = -(long)ni;
                if (negVal < int.MaxValue)
                {
                    incrementedLiteral = MakeSignedLiteral((int)(negVal + 1));
                    return true;
                }
                return false;
            case UnaryOperatorExpression { Operator: UnaryOperatorType.Minus, Expression: PrimitiveExpression { Value: long nl } }:
                if (nl > long.MinValue && -nl < long.MaxValue)
                {
                    incrementedLiteral = MakeSignedLongLiteral((-nl) + 1L);
                    return true;
                }
                return false;
            default:
                return false;
        }
    }

    private static bool IsOnlyMethodUseOfLocal(
        BlockStatement methodBody,
        string tmpName,
        AssignmentExpression? hoistedAssign,
        BinaryOperatorExpression cmpExpr)
    {
        var declCount = 0;
        var hasOtherRef = false;
        var seenCmpRead = false;

        foreach (var id in AstWalk.Collect<IdentifierExpression>(methodBody))
        {
            if (id.Identifier != tmpName) continue;
            if (id.Parent is MemberReferenceExpression mr && mr.MemberName == tmpName && mr.Target != id)
                continue;

            if (hoistedAssign is not null && ReferenceEquals(id, hoistedAssign.Left))
                continue;

            if (ReferenceEquals(id.Parent, cmpExpr) || (id.Parent is ParenthesizedExpression && ReferenceEquals(id.Parent.Parent, cmpExpr)))
            {
                seenCmpRead = true;
                continue;
            }

            hasOtherRef = true;
            break;
        }

        if (hasOtherRef || !seenCmpRead) return false;

        foreach (var vi in AstWalk.Collect<VariableInitializer>(methodBody))
        {
            if (vi.Name != tmpName) continue;
            declCount++;
            if (declCount > 1) return false;
            if (hoistedAssign is not null && vi.Initializer is not (null or DefaultValueExpression))
                return false;
        }

        return hoistedAssign is not null ? declCount <= 1 : declCount == 1;
    }

    private static bool IsPureAliasDecl(Statement stmt, string tmpName, Expression targetExpr)
    {
        if (stmt is not VariableDeclarationStatement { Variables.Count: 1 } vds)
            return false;
        if (vds.Type is ComposedType { HasRefSpecifier: true })
            return false;
        var v = vds.Variables.Single();
        if (v.Name == tmpName) return false;
        if (v.Initializer is null || HasSideEffects(v.Initializer)) return false;
        if (ReferencesName(v.Initializer, tmpName)) return false;
        return targetExpr is not IdentifierExpression tId || v.Name != tId.Identifier;
    }

    private static Dictionary<string, Expression> BuildAliases(List<Statement> stmts)
    {
        var mutated = new HashSet<string>(StringComparer.Ordinal);
        foreach (var s in stmts)
        {
            AstWalk.ForEachNode(s, n =>
            {
                if (n is AssignmentExpression a && a.Left is IdentifierExpression aid)
                    mutated.Add(aid.Identifier);
                else if (n is DirectionExpression d && d.Expression is IdentifierExpression did)
                    mutated.Add(did.Identifier);
                else if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                    && u.Expression is IdentifierExpression uid)
                    mutated.Add(uid.Identifier);
            });
        }

        var map = new Dictionary<string, Expression>(StringComparer.Ordinal);
        foreach (var s in stmts)
        {
            if (s is VariableDeclarationStatement { Variables.Count: 1 } vds
                && vds.Variables.Single() is { Initializer: {} init } v
                && init is not DefaultValueExpression
                && !mutated.Contains(v.Name)
                && !HasSideEffects(init))
            {
                map[v.Name] = init;
            }
        }
        return map;
    }

    private static Expression ResolveCanonicalExpr(Expression expr, Dictionary<string, Expression> aliases)
    {
        expr = Unparen(expr);
        if (expr is IdentifierExpression id && aliases.TryGetValue(id.Identifier, out var aliased))
            return ResolveCanonicalExpr(aliased, aliases);
        if (expr is MemberReferenceExpression mr)
        {
            var resolvedTarget = ResolveCanonicalExpr(mr.Target, aliases);
            if (!ReferenceEquals(resolvedTarget, mr.Target))
                return new MemberReferenceExpression((Expression)resolvedTarget.Clone(), mr.MemberName);
        }
        return expr;
    }

    private static Expression PreferMoreDirectLValue(Expression a, Expression b, Dictionary<string, Expression> aliases)
    {
        var ra = ResolveCanonicalExpr(a, aliases);
        var rb = ResolveCanonicalExpr(b, aliases);
        if (string.Equals(ra.ToString(), b.ToString(), StringComparison.Ordinal)) return b;
        if (string.Equals(rb.ToString(), a.ToString(), StringComparison.Ordinal)) return a;
        return ra;
    }

    private static bool SameLValue(Expression a, Expression b, Dictionary<string, Expression> aliases)
    {
        var ra = ResolveCanonicalExpr(a, aliases);
        var rb = ResolveCanonicalExpr(b, aliases);
        return string.Equals(ra.ToString(), rb.ToString(), StringComparison.Ordinal);
    }

    private static bool IsPureLValue(Expression e)
    {
        e = Unparen(e);
        if (HasSideEffects(e)) return false;
        return e switch
        {
            IdentifierExpression => true,
            MemberReferenceExpression mr => mr.Target is ThisReferenceExpression or TypeReferenceExpression || IsPureLValue(mr.Target),
            _ => false,
        };
    }

    private static bool HasSideEffects(Expression e) =>
        e is InvocationExpression or ObjectCreateExpression or ArrayCreateExpression or AssignmentExpression or DirectionExpression
            or UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement }
        || AstWalk.HasAny(e, static n =>
            n is InvocationExpression or ObjectCreateExpression or ArrayCreateExpression or AssignmentExpression or DirectionExpression
            || n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement });

    private static bool ReferencesName(Expression expr, string name) =>
        (expr is IdentifierExpression id0 && id0.Identifier == name)
        || AstWalk.HasAny(expr, n => n is IdentifierExpression id && id.Identifier == name
            && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id));

    private static HashSet<string> CollectParamNames(EntityDeclaration entity)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (entity is MethodDeclaration m)
            foreach (var p in m.Parameters) set.Add(p.Name);
        else if (entity is ConstructorDeclaration c)
            foreach (var p in c.Parameters) set.Add(p.Name);
        else if (entity is OperatorDeclaration o)
            foreach (var p in o.Parameters) set.Add(p.Name);
        else if (entity is Accessor a && a.Parent is PropertyDeclaration pd && pd.Setter == a)
            set.Add("value");
        return set;
    }

    private static bool TryGetIntLiteral(Expression e, out int value)
    {
        e = Unparen(e);
        if (e is PrimitiveExpression { Value: int i }) { value = i; return true; }
        if (e is PrimitiveExpression { Value: long l } && l >= int.MinValue && l <= int.MaxValue) { value = (int)l; return true; }
        value = 0;
        return false;
    }

    private static Expression MakeSignedLiteral(int val) =>
        val < 0
            ? new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression(-val))
            : new PrimitiveExpression(val);

    private static Expression MakeSignedLongLiteral(long val) =>
        val < 0
            ? new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression(-val))
            : new PrimitiveExpression(val);

    [return: NotNullIfNotNull(nameof(e))]
    private static Expression? Unparen(Expression? e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        return e;
    }
}
