using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Folds lifted array-backed <c>string.Concat(object[])</c> sequences
/// (<c>object[] array = new object[N]; array[0] = a; ... array[N-1] = z; string.Concat(array)</c>,
/// including optional array aliases and intermediate boxing locals) into idiomatic <c>+</c> chains
/// when type-safe (<see cref="string"/> in either of the first two operands) or <c>string.Concat(a, b, ...)</c>.
/// </summary>
public static class StringConcatFolder
{
    public static void Apply(SyntaxTree tree)
    {
        if (!AstWalk.HasAny(tree, static n => n is MemberReferenceExpression { MemberName: "Concat" }))
            return;

        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = entity switch
            {
                MethodDeclaration m => m.Body,
                ConstructorDeclaration c => c.Body,
                Accessor a => a.Body,
                _ => null,
            };
            if (body is null) continue;

            foreach (var block in CollectBlocksSelf(body))
            {
                var changed = true;
                while (changed)
                {
                    changed = false;
                    var stmts = block.Statements.ToList();
                    for (var i = 0; i < stmts.Count; i++)
                    {
                        if (TryFoldAt(body, block, stmts, i))
                        {
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }
    }

    private static List<BlockStatement> CollectBlocksSelf(BlockStatement root)
    {
        var list = new List<BlockStatement> { root };
        AstWalk.CollectInto(root, list);
        return list;
    }

    private static bool TryFoldAt(BlockStatement methodBody, BlockStatement block, List<Statement> stmts, int arrDeclIdx)
    {
        if (!TryMatchArrayCreation(stmts[arrDeclIdx], out var arrName, out var len, out _))
            return false;

        var scanIdx = arrDeclIdx + 1;
        string activeArr = arrName;
        Statement? aliasDecl = null;
        if (scanIdx < stmts.Count && TryMatchArrayAlias(stmts[scanIdx], arrName, out var aliasName))
        {
            var arrDeclInBlock = stmts[arrDeclIdx] is VariableDeclarationStatement;
            var expectedSrcRefs = arrDeclInBlock ? 1 : 2;
            if (CountIdentifiers(arrDeclInBlock ? block : methodBody, arrName) != expectedSrcRefs)
                return false;
            activeArr = aliasName;
            aliasDecl = stmts[scanIdx];
            scanIdx++;
        }

        // Allow unrelated preparation statements (e.g. `tMP_Text = questionText;`) before activeArr[0] = ...
        while (scanIdx < stmts.Count && !ContainsIdentifier(stmts[scanIdx], activeArr))
        {
            if (stmts[scanIdx] is VariableDeclarationStatement or ExpressionStatement)
            {
                if (stmts[scanIdx] is ExpressionStatement { Expression: AssignmentExpression })
                    scanIdx++;
                else if (stmts[scanIdx] is VariableDeclarationStatement)
                    scanIdx++;
                else
                    break;
            }
            else
            {
                break;
            }
        }

        var elemExprs = new Expression[len];
        var toRemove = new List<Statement> { stmts[arrDeclIdx] };
        if (aliasDecl is not null) toRemove.Add(aliasDecl);

        var tempVarsTouched = new HashSet<string>(StringComparer.Ordinal);
        var tempDeclsTouched = new List<VariableDeclarationStatement>();
        var idx = scanIdx;

        for (var k = 0; k < len; k++)
        {
            if (idx >= stmts.Count) return false;

            string? tempName = null;
            Expression? tempRhs = null;
            Statement? tempStmt = null;
            if (TryMatchBoxTemp(stmts[idx], activeArr, out var tName, out var tRhs, out var isDecl)
                && idx + 1 < stmts.Count)
            {
                tempName = tName;
                tempRhs = tRhs;
                tempStmt = stmts[idx];
                if (isDecl) tempDeclsTouched.Add((VariableDeclarationStatement)tempStmt);
                idx++;
            }

            if (idx >= stmts.Count || !TryMatchElementStore(stmts[idx], activeArr, k, out var storedExpr))
                return false;

            if (tempName is not null && storedExpr is IdentifierExpression sid && sid.Identifier == tempName)
            {
                elemExprs[k] = tempRhs!;
                tempVarsTouched.Add(tempName);
                toRemove.Add(tempStmt!);
            }
            else
            {
                if (tempName is not null) return false;
                elemExprs[k] = storedExpr;
            }
            toRemove.Add(stmts[idx]);
            idx++;
        }

        if (idx >= stmts.Count) return false;
        var concatStmt = stmts[idx];
        var concatInvocations = AstWalk.Collect<InvocationExpression>(concatStmt, inv => IsStringConcatOnArray(inv, activeArr));
        if (concatInvocations.Count != 1) return false;
        var concatCall = concatInvocations[0];

        var activeDeclaredHere = aliasDecl is VariableDeclarationStatement || stmts[arrDeclIdx] is VariableDeclarationStatement;
        var activeScope = activeDeclaredHere ? block : methodBody;

        // Ensure activeArr has no other uses in its owning scope besides its decl/alias, N element writes, and the Concat call.
        var isActiveAssignmentOnly = aliasDecl is null && stmts[arrDeclIdx] is ExpressionStatement;
        var expectedActiveCount = (isActiveAssignmentOnly ? 1 : 0) + len + 1;
        if (CountIdentifiers(activeScope, activeArr) != expectedActiveCount)
            return false;
        if (stmts[arrDeclIdx] is VariableDeclarationStatement && aliasDecl is null && activeScope != block)
            return false;

        var removeSet = new HashSet<Statement>(toRemove);
        foreach (var tDecl in tempDeclsTouched)
        {
            var tName = tDecl.Variables.Single().Name;
            var declBlock = tDecl.Parent as BlockStatement ?? block;
            var allUses = AstWalk.Collect<IdentifierExpression>(declBlock, id => id.Identifier == tName);
            if (!allUses.All(u => IsInsideAny(u, removeSet)))
                return false;
        }
        foreach (var tName in tempVarsTouched)
        {
            if (tempDeclsTouched.Any(d => d.Variables.Single().Name == tName))
                continue;
            // Outer-scoped reused temp: ensure `block` has no reads of tName outside `removeSet` before a re-assignment,
            // and no enclosing sibling statements after `block` read tName without writing first.
            if (HasUnassignedReadAfterInScope(block, stmts[idx], tName, removeSet)
                || HasUnassignedReadInMethod(methodBody, block, tName, removeSet))
                return false;
        }

        Expression replacement = BuildConcatReplacement(elemExprs, concatCall);
        concatCall.ReplaceWith(replacement);
        foreach (var r in toRemove)
            r.Remove();
        return true;
    }

    private static Expression BuildConcatReplacement(Expression[] rawElems, InvocationExpression concatCall)
    {
        var stringType = concatCall.Annotation<ResolveResult>()?.Type;
        var elems = new Expression[rawElems.Length];
        for (var i = 0; i < rawElems.Length; i++)
            elems[i] = rawElems[i].Detach();

        if (IsKnownString(elems[0]) || IsKnownString(elems[1]))
        {
            var cur = WrapForPlus(UnwrapBoxCast(elems[0]));
            for (var i = 1; i < elems.Length; i++)
            {
                var right = WrapForPlus(UnwrapBoxCast(elems[i]));
                cur = new BinaryOperatorExpression(cur, BinaryOperatorType.Add, right);
                if (stringType is not null)
                    cur.AddAnnotation(new ResolveResult(stringType));
            }
            return cur;
        }

        // Neither of the first two operands has static type string: keep string.Concat(arg0, arg1, ...) to prevent numeric '+'.
        var direct = new InvocationExpression(concatCall.Target.Detach(), elems);
        if (concatCall.Annotation<ResolveResult>() is { } rr)
            direct.AddAnnotation(rr);
        return direct;
    }

    private static Expression UnwrapBoxCast(Expression e)
    {
        if (e is CastExpression { Type: PrimitiveType { Keyword: "object" }, Expression: var inner }
            && inner is not NullReferenceExpression)
            return inner.Detach();
        return e;
    }

    private static Expression WrapForPlus(Expression e)
    {
        if (e is AssignmentExpression or ConditionalExpression or LambdaExpression)
            return new ParenthesizedExpression(e);
        if (e is BinaryOperatorExpression bin && bin.Operator is not (BinaryOperatorType.Multiply or BinaryOperatorType.Divide or BinaryOperatorType.Modulus))
            return new ParenthesizedExpression(e);
        return e;
    }

    private static bool IsKnownString(Expression e)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        if (e is PrimitiveExpression { Value: string }) return true;
        if (e.Annotation<ResolveResult>()?.Type.IsKnownType(KnownTypeCode.String) == true) return true;
        if (e is MemberReferenceExpression { MemberName: "Empty", Target: TypeReferenceExpression or IdentifierExpression { Identifier: "string" or "String" } })
            return true;
        if (e is InvocationExpression { Target: MemberReferenceExpression { MemberName: "ToString" or "Concat" } })
            return true;
        if (e is BinaryOperatorExpression { Operator: BinaryOperatorType.Add } b)
            return IsKnownString(b.Left) || IsKnownString(b.Right);
        return false;
    }

    private static bool TryMatchArrayCreation(Statement stmt, out string arrName, out int length, out bool isObjectArray)
    {
        arrName = "";
        length = 0;
        isObjectArray = false;

        AstType? arrType;
        Expression? init;
        if (stmt is VariableDeclarationStatement { Variables.Count: 1 } decl)
        {
            arrName = decl.Variables.Single().Name;
            arrType = decl.Type;
            init = decl.Variables.Single().Initializer;
        }
        else if (stmt is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var r } })
        {
            arrName = lhs.Identifier;
            arrType = null;
            init = r;
        }
        else
        {
            return false;
        }

        if (init is not ArrayCreateExpression { Arguments.Count: 1, Initializer: null } ace)
            return false;
        if (ace.Arguments.Single() is not PrimitiveExpression { Value: int n } || n < 2)
            return false;

        if (ace.Type is PrimitiveType { Keyword: "object" } || arrType is ComposedType { BaseType: PrimitiveType { Keyword: "object" } })
        {
            isObjectArray = true;
            length = n;
            return true;
        }
        if (ace.Type is PrimitiveType { Keyword: "string" } || arrType is ComposedType { BaseType: PrimitiveType { Keyword: "string" } })
        {
            isObjectArray = false;
            length = n;
            return true;
        }
        return false;
    }

    private static bool TryMatchArrayAlias(Statement stmt, string srcArr, out string aliasName)
    {
        aliasName = "";
        if (stmt is VariableDeclarationStatement { Variables.Count: 1 } d
            && d.Type is ComposedType { ArraySpecifiers.Count: > 0 }
            && d.Variables.Single() is { Initializer: IdentifierExpression initId } v
            && initId.Identifier == srcArr)
        {
            aliasName = v.Name;
            return true;
        }
        return false;
    }

    private static bool TryMatchBoxTemp(Statement stmt, string activeArr, out string name, out Expression rhs, out bool isDecl)
    {
        name = "";
        rhs = null!;
        isDecl = false;

        if (stmt is VariableDeclarationStatement { Variables.Count: 1 } d
            && d.Type is PrimitiveType { Keyword: "object" }
            && d.Variables.Single() is { Initializer: {} init } v
            && init is not DefaultValueExpression
            && !ContainsIdentifier(init, activeArr))
        {
            name = v.Name;
            rhs = init;
            isDecl = true;
            return true;
        }
        if (stmt is ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lhs,
                    Right: {} r
                }
            }
            && r is not DefaultValueExpression
            && !ContainsIdentifier(r, activeArr))
        {
            name = lhs.Identifier;
            rhs = r;
            isDecl = false;
            return true;
        }
        return false;
    }

    private static bool TryMatchElementStore(Statement stmt, string activeArr, int expectedIndex, out Expression value)
    {
        value = null!;
        if (stmt is not ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IndexerExpression
                    {
                        Target: IdentifierExpression arrId,
                        Arguments.Count: 1
                    } idxExpr,
                    Right: var r
                }
            })
            return false;

        if (arrId.Identifier != activeArr) return false;
        if (idxExpr.Arguments.Single() is not PrimitiveExpression { Value: int k } || k != expectedIndex)
            return false;
        value = r;
        return true;
    }

    private static bool IsStringConcatOnArray(InvocationExpression inv, string activeArr)
    {
        if (inv.Arguments.Count != 1 || inv.Arguments.Single() is not IdentifierExpression argId || argId.Identifier != activeArr)
            return false;
        if (inv.Target is not MemberReferenceExpression { MemberName: "Concat" } mr)
            return false;
        return mr.Target is IdentifierExpression { Identifier: "string" or "String" }
            or TypeReferenceExpression { Type: PrimitiveType { Keyword: "string" } or SimpleType { Identifier: "String" } };
    }

    private static int CountIdentifiers(AstNode root, string name)
    {
        var count = 0;
        AstWalk.Visit<IdentifierExpression>(root, id => { if (id.Identifier == name) count++; });
        return count;
    }

    private static bool ContainsIdentifier(AstNode root, string name) =>
        AstWalk.HasAny(root, n => n is IdentifierExpression id && id.Identifier == name);

    private static bool IsInsideAny(AstNode node, HashSet<Statement> set)
    {
        for (AstNode? a = node; a is not null; a = a.Parent)
            if (a is Statement s && set.Contains(s))
                return true;
        return false;
    }

    private static bool HasUnassignedReadAfterInScope(BlockStatement block, Statement concatStmt, string varName, HashSet<Statement> removeSet)
    {
        var past = false;
        foreach (var stmt in block.Statements)
        {
            if (!past)
            {
                if (stmt == concatStmt) past = true;
                continue;
            }
            if (removeSet.Contains(stmt)) continue;
            if (stmt is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var rhs } }
                && lhs.Identifier == varName && !ContainsIdentifier(rhs, varName))
                return false; // cleanly overwritten before any read
            if (ContainsIdentifier(stmt, varName))
                return true;
        }
        return false;
    }

    private static bool HasUnassignedReadInMethod(BlockStatement methodBody, BlockStatement innerBlock, string varName, HashSet<Statement> removeSet)
    {
        if (methodBody == innerBlock) return false;
        foreach (var id in AstWalk.Collect<IdentifierExpression>(methodBody, i => i.Identifier == varName))
        {
            if (IsInsideAny(id, removeSet)) continue;
            if (id.Ancestors.Any(a => a == innerBlock)) continue;
            if (id.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } a && a.Left == id)
                continue;
            return true;
        }
        return false;
    }
}
