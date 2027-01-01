using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

/// <summary>
/// Eliminates unreachable statements after terminators, dead write-only locals (including dead pure
/// field-read stores left behind after AST outlining), completely unused local variable declarations,
/// and sinks hoisted <c>T v = default(T);</c> declarations down to their first dominating assignment.
/// </summary>
public static class LocalDeclarationCleaner
{
    public static void Apply(SyntaxTree tree)
    {
        PruneUnreachable(tree);
        CleanAllBlocks(tree);
        if (PruneDeadWriteOnlyLocals(tree))
            CleanAllBlocks(tree);
    }

    private static void CleanAllBlocks(SyntaxTree tree)
    {
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = GetEntityBody(entity);
            if (body is null) continue;

            var changed = true;
            while (changed)
            {
                changed = false;
                var blocks = new List<BlockStatement> { body };
                AstWalk.CollectInto(body, blocks);
                foreach (var block in blocks)
                {
                    if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body)) continue;
                    if (CleanBlock(block))
                        changed = true;
                }
            }
        }
    }

    /// <summary>
    /// Removes unreachable statements immediately following an unconditional terminator
    /// (<c>return</c>, <c>throw</c>, <c>break</c>, <c>continue</c>, <c>goto</c>, <c>yield break</c>)
    /// within the same <see cref="BlockStatement"/>, stopping at the first <see cref="LabelStatement"/>.
    /// </summary>
    public static bool PruneUnreachable(SyntaxTree tree)
    {
        var any = false;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = GetEntityBody(entity);
            if (body is null) continue;

            var blocks = new List<BlockStatement> { body };
            AstWalk.CollectInto(body, blocks);
            foreach (var block in blocks)
            {
                if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body)) continue;
                var stmts = block.Statements.ToList();
                var unreachable = false;
                for (var i = 0; i < stmts.Count; i++)
                {
                    var stmt = stmts[i];
                    if (stmt is LabelStatement)
                    {
                        unreachable = false;
                        continue;
                    }
                    if (unreachable)
                    {
                        if (stmt is VariableDeclarationStatement { Variables.Count: 1 } vds)
                        {
                            var name = vds.Variables.Single().Name;
                            var referencedAfter = false;
                            for (var j = i + 1; j < stmts.Count; j++)
                            {
                                if (ContainsIdentifier(stmts[j], name))
                                {
                                    referencedAfter = true;
                                    break;
                                }
                            }
                            if (referencedAfter)
                            {
                                var v = vds.Variables.Single();
                                if (v.Initializer is not null && v.Initializer is not DefaultValueExpression)
                                {
                                    v.Initializer = new DefaultValueExpression(vds.Type.Clone());
                                    any = true;
                                }
                                continue;
                            }
                        }
                        stmt.Remove();
                        any = true;
                        continue;
                    }
                    if (stmt is ReturnStatement or ThrowStatement or BreakStatement or ContinueStatement or GotoStatement or YieldBreakStatement)
                    {
                        unreachable = true;
                    }
                }
            }
        }
        return any;
    }

    /// <summary>
    /// Removes local variable declarations and all pure-RHS assignments to locals that are never read
    /// anywhere in their enclosing method/accessor/constructor body.
    /// </summary>
    public static bool PruneDeadWriteOnlyLocals(SyntaxTree tree)
    {
        var any = false;
        foreach (var entity in AstWalk.Collect<EntityDeclaration>(tree))
        {
            var body = GetEntityBody(entity);
            if (body is null) continue;
            var paramNames = CollectParamNames(entity);

            var progress = true;
            while (progress)
            {
                progress = false;
                var decls = AstWalk.Collect<VariableDeclarationStatement>(body);
                var declCounts = new Dictionary<string, int>(StringComparer.Ordinal);
                foreach (var vi in AstWalk.Collect<VariableInitializer>(body))
                    declCounts[vi.Name] = declCounts.GetValueOrDefault(vi.Name) + 1;

                foreach (var decl in decls)
                {
                    if (decl.Parent is null || !AstWalk.IsAttachedTo(decl, body)) continue;
                    if (decl.Variables.Count != 1 || decl.Modifiers.HasFlag(Modifiers.Const)
                        || decl.Type is ComposedType { HasRefSpecifier: true })
                        continue;

                    var v = decl.Variables.Single();
                    var name = v.Name;
                    if (name.StartsWith("_ctorResidue", StringComparison.Ordinal)) continue;
                    if (paramNames.Contains(name)) continue;
                    if (declCounts.GetValueOrDefault(name) != 1) continue;
                    if (!IsPureDeadStoreExpr(v.Initializer)) continue;

                    var deadAssignStmts = new List<ExpressionStatement>();
                    var canDelete = true;
                    foreach (var id in AstWalk.Collect<IdentifierExpression>(body))
                    {
                        if (id.Identifier != name) continue;
                        if (id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id)
                            continue;

                        if (id.Parent is AssignmentExpression { Operator: AssignmentOperatorType.Assign } assign
                            && ReferenceEquals(assign.Left, id)
                            && assign.Parent is ExpressionStatement es
                            && IsPureDeadStoreExpr(assign.Right))
                        {
                            deadAssignStmts.Add(es);
                            continue;
                        }

                        canDelete = false;
                        break;
                    }

                    if (!canDelete) continue;

                    foreach (var es in deadAssignStmts)
                    {
                        // A for header holds statements, not a body: an empty block there is not valid C#
                        // (`for (;; x = 1, { })`), so a dead initializer/iterator is dropped instead.
                        if (es.Parent is BlockStatement
                            || (es.Parent is ForStatement fs && (fs.Initializers.Contains(es) || fs.Iterators.Contains(es))))
                            es.Remove();
                        else
                            es.ReplaceWith(new BlockStatement());
                    }
                    decl.Remove();
                    progress = true;
                    any = true;
                    break;
                }
            }
        }
        return any;
    }

    private static BlockStatement? GetEntityBody(EntityDeclaration entity) => entity switch
    {
        MethodDeclaration m => m.Body,
        ConstructorDeclaration c => c.Body,
        Accessor a => a.Body,
        OperatorDeclaration o => o.Body,
        DestructorDeclaration d => d.Body,
        _ => null,
    };

    private static HashSet<string> CollectParamNames(EntityDeclaration entity)
    {
        var set = new HashSet<string>(StringComparer.Ordinal);
        if (entity is MethodDeclaration m)
        {
            foreach (var p in m.Parameters) if (p.Name is { } name) set.Add(name);
        }
        else if (entity is ConstructorDeclaration c)
        {
            foreach (var p in c.Parameters) if (p.Name is { } name) set.Add(name);
        }
        else if (entity is OperatorDeclaration o)
        {
            foreach (var p in o.Parameters) if (p.Name is { } name) set.Add(name);
        }
        else if (entity is Accessor a && a.Parent is PropertyDeclaration pd && pd.Setter == a)
            set.Add("value");
        return set;
    }

    private static bool IsPureDeadStoreExpr(Expression? expr)
    {
        if (expr is null) return true;
        switch (expr)
        {
            case DefaultValueExpression:
            case NullReferenceExpression:
            case PrimitiveExpression:
            case ThisReferenceExpression:
            case BaseReferenceExpression:
            case IdentifierExpression:
            case TypeOfExpression:
            case SizeOfExpression:
            case TypeReferenceExpression:
                return true;
            case ParenthesizedExpression p:
                return IsPureDeadStoreExpr(p.Expression);
            case CastExpression c:
                return IsPureDeadStoreExpr(c.Expression);
            case AsExpression a:
                return IsPureDeadStoreExpr(a.Expression);
            case IsExpression isE:
                return IsPureDeadStoreExpr(isE.Expression);
            case UnaryOperatorExpression { Operator: UnaryOperatorType.Plus or UnaryOperatorType.Minus or UnaryOperatorType.Not or UnaryOperatorType.BitNot } u:
                return IsPureDeadStoreExpr(u.Expression);
            case BinaryOperatorExpression { Operator: not (BinaryOperatorType.Divide or BinaryOperatorType.Modulus) } b:
                return IsPureDeadStoreExpr(b.Left) && IsPureDeadStoreExpr(b.Right);
            case ConditionalExpression cond:
                return IsPureDeadStoreExpr(cond.Condition) && IsPureDeadStoreExpr(cond.TrueExpression) && IsPureDeadStoreExpr(cond.FalseExpression);
            case MemberReferenceExpression mr:
                if (mr.Annotation<MemberResolveResult>()?.Member is IProperty or IMethod)
                    return false;
                return IsPureDeadStoreExpr(mr.Target);
            default:
                return false;
        }
    }

    private static bool CleanBlock(BlockStatement block)
    {
        var any = false;
        var progress = true;
        while (progress)
        {
            progress = false;
            var stmts = block.Statements.ToList();
            for (var i = 0; i < stmts.Count; i++)
            {
                if (stmts[i] is not VariableDeclarationStatement { Variables.Count: 1 } decl) continue;
                if (decl.Modifiers.HasFlag(Modifiers.Const) || decl.Type is ComposedType { HasRefSpecifier: true })
                    continue;

                var v = decl.Variables.Single();
                var name = v.Name;
                if (name.StartsWith("_ctorResidue", StringComparison.Ordinal)) continue;

                // 1. Dead unused local declaration with pure initializer (e.g., `int num = default(int);`)
                var hasAnyRef = false;
                for (var j = 0; j < stmts.Count; j++)
                {
                    if (j == i) continue;
                    if (ContainsIdentifier(stmts[j], name))
                    {
                        hasAnyRef = true;
                        break;
                    }
                }
                if (!hasAnyRef && IsSafeDeadInitializer(v.Initializer))
                {
                    decl.Remove();
                    progress = true;
                    any = true;
                    break;
                }

                // 2. Sink hoisted `T v = default(T);` to its first dominating assignment or `out T v`
                if (v.Initializer is not DefaultValueExpression || decl.Type is SimpleType { Identifier: "var" })
                    continue;

                if (TrySinkDeclaration(block, stmts, i, decl, name))
                {
                    progress = true;
                    any = true;
                    break;
                }
            }
        }
        return any;
    }

    private static bool TrySinkDeclaration(
        BlockStatement block,
        List<Statement> stmts,
        int declIdx,
        VariableDeclarationStatement decl,
        string name)
    {
        // Rule: must not be referenced before declIdx (already impossible for its own decl unless shadowed)
        // and find first/last statement after declIdx that references `name`.
        var firstIdx = -1;
        var lastIdx = -1;
        for (var j = declIdx + 1; j < stmts.Count; j++)
        {
            if (ContainsIdentifier(stmts[j], name))
            {
                if (firstIdx < 0) firstIdx = j;
                lastIdx = j;
            }
        }
        if (firstIdx < 0) return false;

        var firstStmt = stmts[firstIdx];
        if (firstStmt is LabelStatement) return false;

        // Dominance & jump safety: no GotoStatement can precede `firstIdx`,
        // because a goto jumping into `stmts[firstIdx + 1 ..]` would bypass `firstIdx` before reading `name`.
        for (var j = 0; j < firstIdx; j++)
        {
            if (stmts[j] is GotoStatement || AstWalk.HasAny<GotoStatement>(stmts[j]))
                return false;
        }

        // Case A: Direct unconditional assignment `name = rhs;` at firstIdx, where rhs does not read `name`.
        if (firstStmt is ExpressionStatement
            {
                Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lhs,
                    Right: var rhs
                }
            }
            && lhs.Identifier == name
            && !ContainsIdentifier(rhs, name))
        {
            var newDecl = new VariableDeclarationStatement(decl.Type.Clone(), name, rhs.Detach());
            firstStmt.ReplaceWith(newDecl);
            decl.Remove();
            return true;
        }

        // Case B: First reference is an unconditional `out name` argument in an ExpressionStatement or IfElseStatement condition.
        if (TryFindUnconditionalOutUse(firstStmt, name, out var dirExpr))
        {
            if (firstStmt is IfElseStatement ifs
                && (ifs.FalseStatement is not null && ContainsIdentifier(ifs.FalseStatement, name)))
                return false;

            // The final dictionary repair needs the original storage for its
            // success-only conversion. Inlining it as "out T name" loses that slot.
            if (dirExpr.Parent is InvocationExpression { Target: MemberReferenceExpression { MemberName: "TryGetValue" } } call
                && dirExpr.Expression is IdentifierExpression local
                && NullGuardCleaner.DictionaryOutCastType(call, local, decl.Type, out _) is not null)
                return false;

            var outVar = new OutVarDeclarationExpression(decl.Type.Clone(), name);
            dirExpr.ReplaceWith(outVar);
            decl.Remove();
            return true;
        }

        return false;
    }

    private static bool TryFindUnconditionalOutUse(Statement stmt, string name, out DirectionExpression outDir)
    {
        outDir = null!;
        AstNode? root = stmt switch
        {
            ExpressionStatement es => es.Expression,
            VariableDeclarationStatement { Variables.Count: 1 } vds => vds.Variables.Single().Initializer,
            IfElseStatement ifs => ifs.Condition,
            _ => null,
        };
        if (root is null) return false;

        var allRefs = AstWalk.Collect<IdentifierExpression>(stmt, id => id.Identifier == name);
        var inRootRefs = AstWalk.Collect<IdentifierExpression>(root, id => id.Identifier == name);
        if (inRootRefs.Count != 1) return false;
        var soleRef = inRootRefs[0];
        if (soleRef.Parent is not DirectionExpression { FieldDirection: FieldDirection.Out } dir)
            return false;

        // Ensure `dir` is unconditionally evaluated (not nested inside &&, ||, ??, or ?: relative to `root`).
        for (AstNode? cur = dir.Parent; cur is not null && cur != root.Parent; cur = cur.Parent)
        {
            if (cur is ConditionalExpression) return false;
            if (cur is BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr or BinaryOperatorType.NullCoalescing })
                return false;
            if (cur == root) break;
        }

        // If `stmt` is ExpressionStatement or VariableDeclarationStatement, ensure `name` wasn't also referenced outside `dir` (allRefs.Count == 1).
        if (stmt is ExpressionStatement or VariableDeclarationStatement && allRefs.Count != 1)
            return false;

        outDir = dir;
        return true;
    }

    private static bool IsSafeDeadInitializer(Expression? init)
    {
        if (init is null) return true;
        if (init is DefaultValueExpression or NullReferenceExpression or PrimitiveExpression or ThisReferenceExpression or IdentifierExpression)
            return true;
        if (init is UnaryOperatorExpression { Operator: UnaryOperatorType.Minus or UnaryOperatorType.Plus, Expression: PrimitiveExpression })
            return true;
        return EmptyIfRemover.IsPure(init);
    }

    private static bool ContainsIdentifier(AstNode root, string name) =>
        AstWalk.HasAny(root, n => n is IdentifierExpression id && id.Identifier == name
            && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == name && mr.Target != id));
}
