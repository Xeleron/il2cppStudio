using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class UnityInlineRecognizer
{
    private static void InlineScalarComponentTemps(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            if (block.Parent is null) continue;
            var enclosingEntity = block.Ancestors.FirstOrDefault(static a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
            HashSet<string>? localDeclNames = null;
            var changed = true;
            while (changed)
            {
                changed = false;
                var stmts = block.Statements.ToList();
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (!TryGetScalarTempDef(stmts[i], out var name, out var rhs, out var isDecl)) continue;
                    if (!IsPureScalarComponentExpr(rhs)) continue;

                    if (!isDecl)
                    {
                        localDeclNames ??= CollectLocalDeclNames(enclosingEntity);
                        if (!localDeclNames.Contains(name)) continue;
                    }

                    var rhsDeps = CollectReferencedNames(rhs);
                    var useStmtIdx = -1;
                    var unsafeIntervening = false;
                    for (var j = i + 1; j < stmts.Count; j++)
                    {
                        if (stmts[j] is LabelStatement or GotoStatement or IfElseStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement or TryCatchStatement or ThrowStatement or ReturnStatement or YieldReturnStatement or YieldBreakStatement or BreakStatement or ContinueStatement)
                        {
                            unsafeIntervening = true;
                            break;
                        }
                        if (AstWalk.HasAny(stmts[j], n => n is IdentifierExpression id && id.Identifier == name))
                        {
                            useStmtIdx = j;
                            break;
                        }
                        if (stmts[j] is not (VariableDeclarationStatement or ExpressionStatement) || StatementHasCallOrMutates(stmts[j], rhsDeps))
                        {
                            unsafeIntervening = true;
                            break;
                        }
                    }
                    if (unsafeIntervening || useStmtIdx < 0) continue;

                    var useStmt = stmts[useStmtIdx];
                    var usesInStmt = AstWalk.Collect<IdentifierExpression>(useStmt, id => id.Identifier == name);
                    if (usesInStmt.Count != 1) continue;
                    var soleUse = usesInStmt[0];
                    if (soleUse.Parent is DirectionExpression
                        || (soleUse.Parent is AssignmentExpression ae && ae.Left == soleUse)
                        || soleUse.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                        continue;

                    var insideVectorTarget = soleUse.Ancestors.Any(a =>
                        a is ObjectCreateExpression oce && TryGetVectorStructInfo(oce.Type, out _)
                        || a is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a" } });
                    if (!insideVectorTarget) continue;

                    // Verify no other statement before any safe overwrite depends on this value.
                    if (isDecl)
                    {
                        var totalCount = 0;
                        AstWalk.Visit<IdentifierExpression>(block, id => { if (id.Identifier == name) totalCount++; });
                        if (totalCount != 1) continue;
                    }
                    else
                    {
                        var safeAfter = false;
                        var sawAnyAfterRef = false;
                        var sawJumpAfter = false;
                        for (var k = useStmtIdx + 1; k < stmts.Count; k++)
                        {
                            if (stmts[k] is LabelStatement or GotoStatement or ReturnStatement or BreakStatement or ContinueStatement or YieldReturnStatement or YieldBreakStatement or ThrowStatement
                                or IfElseStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement or TryCatchStatement)
                            {
                                sawJumpAfter = stmts.Skip(k).Any(static s => AstWalk.HasAny(s, static n => n is LabelStatement or GotoStatement));
                                for (var m = k; m < stmts.Count; m++)
                                {
                                    if (AstWalk.HasAny(stmts[m], n => n is IdentifierExpression id && id.Identifier == name))
                                    {
                                        sawAnyAfterRef = true;
                                        break;
                                    }
                                }
                                break;
                            }
                            if (stmts[k] is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lid, Right: var rr } }
                                && lid.Identifier == name && !AstWalk.HasAny(rr, n => n is IdentifierExpression rId && rId.Identifier == name))
                            {
                                safeAfter = true; // cleanly overwritten unconditionally before any read or control flow
                                break;
                            }
                            if (AstWalk.HasAny(stmts[k], n => n is IdentifierExpression id && id.Identifier == name))
                            {
                                sawAnyAfterRef = true;
                                break;
                            }
                        }
                        if (!safeAfter)
                        {
                            // Without an unconditional overwrite later in the same block, only safe if this block IS the method/accessor body
                            // and `name` is never referenced or jumped past afterwards.
                            safeAfter = block.Parent is MethodDeclaration or ConstructorDeclaration or Accessor
                                && !sawAnyAfterRef && !sawJumpAfter;
                        }
                        if (!safeAfter) continue;
                    }

                    var replacement = rhs.Detach();
                    if (replacement is BinaryOperatorExpression && soleUse.Parent is BinaryOperatorExpression or UnaryOperatorExpression or MemberReferenceExpression)
                        replacement = new ParenthesizedExpression(replacement);
                    soleUse.ReplaceWith(replacement);
                    stmts[i].Remove();
                    changed = true;
                    break;
                }
            }
        }
    }

    private static HashSet<string> CollectLocalDeclNames(AstNode? root)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (root is null) return set;
        AstWalk.Visit<VariableInitializer>(root, vi => set.Add(vi.Name));
        return set;
    }

    private static bool TryGetScalarTempDef(Statement stmt, out string name, out Expression rhs, out bool isDecl)
    {
        name = "";
        rhs = null!;
        isDecl = false;
        if (stmt is VariableDeclarationStatement { Variables.Count: 1, Type: PrimitiveType { Keyword: "float" or "double" or "byte" } } decl
            && decl.Variables.Single() is { Initializer: {} init } v
            && init is not DefaultValueExpression)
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
            && IsPureScalarComponentExpr(r)
            && !AstWalk.HasAny(r, n => n is IdentifierExpression id && id.Identifier == lhs.Identifier))
        {
            name = lhs.Identifier;
            rhs = r;
            isDecl = false;
            return true;
        }
        return false;
    }

    private static bool IsPureScalarComponentExpr(Expression e) => Unparen(e) switch
    {
        PrimitiveExpression => true,
        IdentifierExpression or ThisReferenceExpression or TypeReferenceExpression => true,
        MemberReferenceExpression { MemberName: "x" or "y" or "z" or "w" or "r" or "g" or "b" or "a" or "position" or "localPosition" or "rotation" or "localRotation" or "forward" or "right" or "up" or "down" or "left" or "back" or "zero" or "one" or "identity" or "deltaTime" } m => IsPureVectorSource(m.Target),
        MemberReferenceExpression m => EmptyIfRemover.IsPure(m) && HasLocalOrThisRootOrType(m),
        UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus } u => IsPureScalarComponentExpr(u.Expression),
        BinaryOperatorExpression { Operator: BinaryOperatorType.Add or BinaryOperatorType.Subtract or BinaryOperatorType.Multiply or BinaryOperatorType.Divide } b =>
            IsPureScalarComponentExpr(b.Left) && IsPureScalarComponentExpr(b.Right),
        _ => false,
    };

    private static bool HasLocalOrThisRootOrType(Expression e) => e switch
    {
        IdentifierExpression or ThisReferenceExpression or TypeReferenceExpression => true,
        MemberReferenceExpression m => HasLocalOrThisRootOrType(m.Target),
        _ => false,
    };

    private static HashSet<string> CollectReferencedNames(Expression e)
    {
        var names = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<IdentifierExpression>(e, id => names.Add(id.Identifier));
        AstWalk.Visit<MemberReferenceExpression>(e, mr => names.Add(mr.MemberName));
        return names;
    }

    private static bool StatementHasCallOrMutates(Statement s, HashSet<string> deps)
    {
        if (AstWalk.HasAny(s, n => n is InvocationExpression or ObjectCreateExpression or DirectionExpression
            or YieldReturnStatement or YieldBreakStatement or LabelStatement or GotoStatement))
            return true;
        if (AstWalk.HasAny(s, n => n is UnaryOperatorExpression
            {
                Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement
            } u && HasNameOrMember(u.Expression, deps)))
            return true;
        if (AstWalk.HasAny(s, n => n is AssignmentExpression ae && HasNameOrMember(ae.Left, deps)))
            return true;
        return false;
    }

    private static bool HasNameOrMember(AstNode root, HashSet<string> deps) =>
        (root is IdentifierExpression rid && deps.Contains(rid.Identifier))
        || (root is MemberReferenceExpression rmr && deps.Contains(rmr.MemberName))
        || AstWalk.HasAny(root, x => (x is IdentifierExpression id && deps.Contains(id.Identifier))
            || (x is MemberReferenceExpression mr && deps.Contains(mr.MemberName)));

    private static void CollapseLocalCopyChains(SyntaxTree tree)
    {
        foreach (var block in AstWalk.Collect<BlockStatement>(tree))
        {
            if (block.Parent is null) continue;
            var enclosing = block.Ancestors.FirstOrDefault(static a => a is MethodDeclaration or ConstructorDeclaration or Accessor);
            HashSet<string>? localAndParamNames = null;
            var changed = true;
            while (changed)
            {
                changed = false;
                var stmts = block.Statements.ToList();
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is not VariableDeclarationStatement { Variables.Count: 1 } decl) continue;
                    var v = decl.Variables.Single();
                    if (decl.Type is ComposedType { HasRefSpecifier: true } || v.Initializer is not IdentifierExpression srcId)
                        continue;

                    var copyName = v.Name;
                    var srcName = srcId.Identifier;
                    if (copyName == srcName) continue;

                    localAndParamNames ??= CollectLocalAndParamNames(enclosing);
                    var srcIsNonLocal = !localAndParamNames.Contains(srcName);

                    var uses = AstWalk.Collect<IdentifierExpression>(block, id => id.Identifier == copyName);
                    if (uses.Count != 1) continue;
                    var soleUse = uses[0];
                    if (soleUse.Parent is DirectionExpression
                        || (soleUse.Parent is AssignmentExpression ae && ae.Left == soleUse)
                        || soleUse.Parent is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement })
                        continue;

                    // Verify `srcName` is not reassigned, field-mutated, or passed by ref/out between decl and soleUse,
                    // and no LabelStatement sits in between.
                    var safe = true;
                    Statement? useStmt = null;
                    for (AstNode? a = soleUse.Parent; a is not null; a = a.Parent)
                        if (a is Statement st && st.Parent == block) { useStmt = st; break; }
                    if (useStmt is null) continue;

                    for (var j = i + 1; j < stmts.Count; j++)
                    {
                        var cur = stmts[j];
                        if (cur == useStmt)
                        {
                            // Ensure srcName is not mutated (or called across if non-local) within useStmt before soleUse.
                            var stack = new Stack<AstNode>(16);
                            stack.Push(cur);
                            while (stack.Count > 0)
                            {
                                var n = stack.Pop();
                                if (n == soleUse) break;
                                if (IsNodeMutationOrNonLocalHazard(n, srcName, srcIsNonLocal, soleUse)) { safe = false; break; }
                                var ch = n.LastChild;
                                while (ch is not null) { stack.Push(ch); ch = ch.PrevSibling; }
                            }
                            break;
                        }
                        if (cur is LabelStatement or GotoStatement) { safe = false; break; }
                        if (AstWalk.HasAny(cur, n => IsNodeMutationOrNonLocalHazard(n, srcName, srcIsNonLocal, ignoreAncestorsOf: null)))
                        {
                            safe = false;
                            break;
                        }
                    }
                    if (!safe) continue;

                    // Preserve exact ResolveResult on srcId / copy if available.
                    var replacement = srcId.Detach();
                    soleUse.ReplaceWith(replacement);
                    decl.Remove();
                    changed = true;
                    break;
                }
            }
        }
    }

    private static HashSet<string> CollectLocalAndParamNames(AstNode? entity)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (entity is null) return set;
        AstWalk.Visit<VariableInitializer>(entity, vi => set.Add(vi.Name));
        if (entity is MethodDeclaration md)
            foreach (var p in md.Parameters) set.Add(p.Name);
        else if (entity is ConstructorDeclaration cd)
            foreach (var p in cd.Parameters) set.Add(p.Name);
        else if (entity is Accessor)
            set.Add("value");
        return set;
    }

    private static bool IsNodeMutationOrNonLocalHazard(AstNode n, string srcName, bool srcIsNonLocal, AstNode? ignoreAncestorsOf)
    {
        if (srcIsNonLocal && n is InvocationExpression or ObjectCreateExpression or YieldReturnStatement or YieldBreakStatement)
            return ignoreAncestorsOf is null || !IsDescendantOf(ignoreAncestorsOf, n);
        if (n is DirectionExpression d && MatchesNameOrMemberOrDescendant(d.Expression, srcName))
            return true;
        if (n is AssignmentExpression a && MatchesNameOrMemberOrDescendant(a.Left, srcName))
            return true;
        if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
            && MatchesNameOrMemberOrDescendant(u.Expression, srcName))
            return true;
        return false;
    }

    private static bool MatchesNameOrMemberOrDescendant(AstNode root, string name) =>
        MatchesNameOrMember(root, name) || AstWalk.HasAny(root, x => MatchesNameOrMember(x, name));

    private static bool MatchesNameOrMember(AstNode x, string name) =>
        (x is IdentifierExpression xi && xi.Identifier == name)
        || (x is MemberReferenceExpression xm && xm.MemberName == name);

    private static bool IsPureVectorSource(Expression e) => e switch
    {
        IdentifierExpression => true,
        MemberReferenceExpression { Target: TypeReferenceExpression or ThisReferenceExpression or IdentifierExpression { Identifier: "Vector3" or "Vector2" or "Quaternion" } } => true,
        _ => EmptyIfRemover.IsPure(e),
    };

    private static void RemoveRepeatedDefault(SyntaxTree tree)
    {
        foreach (var decl in AstWalk.Collect<VariableDeclarationStatement>(tree, static d => d.Variables.Count == 1 && d.Parent is BlockStatement))
        {
            if (!AstWalk.IsAttachedTo(decl, tree)) continue;
            var v = decl.Variables.Single();
            if (v.Initializer is not DefaultValueExpression) continue;
            if (decl.NextSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression l, Right: DefaultValueExpression } } next
                && l.Identifier == v.Name && AstWalk.IsAttachedTo(next, tree))
                next.Remove();
        }
    }

}
