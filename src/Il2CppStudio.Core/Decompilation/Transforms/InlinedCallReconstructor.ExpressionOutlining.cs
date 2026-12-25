using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class InlinedCallReconstructor
{
    // ------------------------------------------------------------------ expression outlining

    /// <summary>
    /// Root-shape index over expression templates. Matching every template against every
    /// expression node is quadratic and dominated export cost
    /// (profiled: the getter/reconstruct bucket was ~3/4 of export CPU). A template can
    /// only match a node whose root shape is compatible with the template's root shape
    /// (see <see cref="MatchExpr"/>): member name, invocation target name, operator, cast
    /// type, and so on. Templates whose root can match anything (a bare parameter or
    /// identifier, a named-argument wrapper, an unrecognised shape) stay in an always-list
    /// tried for every node, and the known MatchExpr look-throughs (this-member vs bare
    /// identifier, Add template vs Subtract node, lossless int cast, alias expansion,
    /// named-argument unwrap) add their extra candidate keys. Candidate order is the
    /// original template priority order, so which template wins a node never changes;
    /// only hopeless attempts are skipped (and no longer spend match budget).
    /// </summary>
    private sealed class TemplateIndex
    {
        private readonly Dictionary<string, List<(int Order, CalleeTemplate Template)>> _buckets =
            new(StringComparer.Ordinal);
        private readonly List<(int Order, CalleeTemplate Template)> _always = [];

        public List<CalleeTemplate> ChainTemplates { get; } = [];

        public TemplateIndex(List<CalleeTemplate> templates)
        {
            for (var i = 0; i < templates.Count; i++)
            {
                var tmpl = templates[i];
                if (tmpl.PureReturnExpression is BinaryOperatorExpression
                    { Operator: BinaryOperatorType.ConditionalAnd })
                    ChainTemplates.Add(tmpl);
                var key = TemplateRootKey(tmpl);
                if (key is null) _always.Add((i, tmpl));
                else
                {
                    if (!_buckets.TryGetValue(key, out var bucket))
                        _buckets[key] = bucket = [];
                    bucket.Add((i, tmpl));
                }
            }
        }

        public List<CalleeTemplate> CandidatesFor(
            Expression node, Dictionary<string, Expression> aliases)
        {
            var keys = new HashSet<string>(StringComparer.Ordinal);
            CollectNodeKeys(node, aliases, keys, depth: 0);
            var merged = new List<(int Order, CalleeTemplate Template)>(_always);
            foreach (var key in keys)
                if (_buckets.TryGetValue(key, out var bucket))
                    merged.AddRange(bucket);
            merged.Sort(static (a, b) => a.Order.CompareTo(b.Order));
            var result = new List<CalleeTemplate>(merged.Count);
            var seen = new HashSet<int>();
            foreach (var (order, tmpl) in merged)
                if (seen.Add(order))
                    result.Add(tmpl);
            return result;
        }

        private static string? TemplateRootKey(CalleeTemplate tmpl)
        {
            var expr = Unparen(tmpl.PureReturnExpression!)!;
            // A bare parameter/identifier root binds against any node shape.
            if (expr is IdentifierExpression) return null;
            return RootKey(expr);
        }

        private static string? RootKey(Expression expr) => expr switch
        {
            MemberReferenceExpression { Target: ThisReferenceExpression } m => "this-member:" + m.MemberName,
            MemberReferenceExpression m => "member:" + m.MemberName,
            InvocationExpression { Target: MemberReferenceExpression m } => "invoke:" + m.MemberName,
            InvocationExpression => "invoke:?",
            BinaryOperatorExpression b => "bin:" + b.Operator,
            UnaryOperatorExpression u => "un:" + u.Operator,
            AssignmentExpression a => "assign:" + a.Operator,
            IndexerExpression => "indexer",
            ObjectCreateExpression o => "new:" + o.Type,
            CastExpression c => "cast:" + c.Type,
            PrimitiveExpression => "prim",
            NullReferenceExpression => "null",
            ThisReferenceExpression => "this",
            TypeReferenceExpression t => "type:" + t.Type,
            _ => null,
        };

        private static void CollectNodeKeys(
            Expression node, Dictionary<string, Expression> aliases,
            HashSet<string> keys, int depth)
        {
            if (depth > 4) return;
            node = Unparen(node)!;
            if (RootKey(node) is { } key) keys.Add(key);
            switch (node)
            {
                case MemberReferenceExpression member:
                    // this.member templates also match recv.member.
                    keys.Add("this-member:" + member.MemberName);
                    break;
                case IdentifierExpression id:
                    // this.member templates also match a bare member identifier, and an
                    // aliased local matches through its aliased expression.
                    keys.Add("this-member:" + id.Identifier);
                    if (aliases.TryGetValue(id.Identifier, out var aliased))
                        CollectNodeKeys(aliased, aliases, keys, depth + 1);
                    break;
                case BinaryOperatorExpression { Operator: BinaryOperatorType.Subtract }:
                    // Add(x, const) templates match Subtract nodes with a negatable constant.
                    keys.Add("bin:" + BinaryOperatorType.Add);
                    break;
                case CastExpression { Type: PrimitiveType { Keyword: "int" } } cast:
                    // Lossless int casts are looked through on the caller side.
                    CollectNodeKeys(cast.Expression, aliases, keys, depth + 1);
                    break;
                case NamedArgumentExpression named:
                    CollectNodeKeys(named.Expression, aliases, keys, depth + 1);
                    break;
                case DirectionExpression direction:
                    CollectNodeKeys(direction.Expression, aliases, keys, depth + 1);
                    break;
            }
        }
    }

    private static bool OutlineExpressions(BlockStatement body, TemplateIndex templates, CallerContext caller, MatchBudget budget)
    {
        var baseAliases = BuildBlockAliasMap(body, caller);
        return OutlineExpressionsInBlock(body, templates, caller, baseAliases, budget);
    }

    private static bool OutlineExpressionsInBlock(
        BlockStatement block,
        TemplateIndex templates,
        CallerContext caller,
        Dictionary<string, Expression> baseAliases,
        MatchBudget budget)
    {
        var changed = false;
        var liveAliases = new Dictionary<string, Expression>(baseAliases, StringComparer.Ordinal);

        foreach (var stmt in block.Statements.ToList())
        {
            if (stmt.Parent is null) continue;

            // Outlining step A: run De Morgan / logic chain matching FIRST on expressions directly owned by `stmt`.
            changed |= OutlineChainsInStatement(stmt, templates, caller, liveAliases, budget);

            // Outlining step B: direct expression replacement on `stmt`'s expressions.
            var directChanged = OutlineDirectExprsInStatement(stmt, templates, caller, liveAliases, budget);
            if (directChanged)
            {
                changed = true;
                // Re-run chain matching in case an inner expression simplified into `GetActionKey(...)` for `GetActionKeyDown`.
                changed |= OutlineChainsInStatement(stmt, templates, caller, liveAliases, budget);
            }

            // Recurse into nested blocks/branches with scoped alias copies.
            foreach (var childBlock in CollectDirectChildBlocks(stmt))
            {
                var childBase = new Dictionary<string, Expression>(liveAliases, StringComparer.Ordinal);
                foreach (var kv in BuildBlockAliasMap(childBlock, caller))
                    childBase[kv.Key] = kv.Value;
                changed |= OutlineExpressionsInBlock(childBlock, templates, caller, childBase, budget);
            }

            // Maintain live per-statement alias map (handles reassigned temporaries like `inputManager = Singleton<InputManager>.Instance;`).
            UpdateLiveAliasesAfterStatement(stmt, liveAliases, baseAliases);
        }

        return changed;
    }

    private static bool OutlineDirectExprsInStatement(
        Statement stmt,
        TemplateIndex templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBudget budget)
    {
        var changed = false;
        foreach (var root in GetDirectOwnedExprRoots(stmt))
        {
            var nodes = AstWalk.Collect<Expression>(root).AsEnumerable().Reverse().ToList();
            nodes.Add(root);
            foreach (var node in nodes)
            {
                if (node.Parent is null || !AstWalk.IsAttachedTo(node, stmt)) continue;
                if (node is PrimitiveExpression or IdentifierExpression or ThisReferenceExpression or NullReferenceExpression)
                    continue;
                if (node.Parent is AssignmentExpression a && a.Left == node) continue;
                if (node.Parent is DirectionExpression) continue;
                if (node is MemberReferenceExpression member && InlinedGetterRestorer.IsWrite(member)) continue;

                var candidates = templates.CandidatesFor(node, aliases);
                ExportProfiler.CountExprNode(candidates.Count);
                foreach (var tmpl in candidates)
                {
                    if (!budget.Spend()) return changed;
                    if (IsSameCallee(tmpl, caller) || tmpl.PureReturnExpression is null) continue;
                    if (IsSingleReturnPeerOutline(tmpl, caller, node)) continue;
                    var bindings = new MatchBindings();
                    Expression? receiver = null;
                    bool receiverIsExplicitThis = false;
                    if (!MatchExpr(tmpl.PureReturnExpression, node, tmpl, caller, aliases, bindings, ref receiver, ref receiverIsExplicitThis))
                        continue;
                    if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, receiverIsExplicitThis, isExpr: true))
                        continue;
                    if (!ValidateArgumentBindings(tmpl, tmpl.PureReturnExpression, bindings, receiver))
                        continue;
                    // Outlining must not change the static type of the expression. IL2CPP inlines a whole
                    // getter chain, so a call site written against the concrete type keeps that type in its
                    // locals (e.g. `SelectButton[] buttons = FieldButton;` where `FieldButton` is declared
                    // `IButton[]`): rebuilding the outer, wider call there yields code that no longer compiles.
                    if (!HasCompatibleResultType(tmpl, node))
                        continue;

                    var rep = BuildCallOrPropertyExpr(tmpl, caller, receiver, receiverIsExplicitThis, bindings);
                    if (rep is null) continue;
                    ReplaceMatchedNode(node, rep);
                    if (!string.IsNullOrEmpty(tmpl.ReturnTypeFullName)) OutlinedType.AddOrUpdate(rep, tmpl.ReturnTypeFullName);
                    changed = true;
                    break;
                }
            }
        }
        return changed;
    }

    /// <summary>
    /// Replaces the expression a template matched, keeping an argument's name. <see cref="MatchExpr"/> looks through
    /// a <c>name:</c> wrapper (its value is what the inlined body produced), but replacing the wrapper itself would
    /// drop the parameter name and leave a named argument ahead of an unnamed one (CS8323) — the name is what makes
    /// the call legal when the callee's parameters are not in call order.
    /// </summary>
    internal sealed class OutlinedReference;

    private static void ReplaceMatchedNode(Expression node, Expression replacement)
    {
        if (node is NamedArgumentExpression named) named.Expression = replacement;
        else if (node is DirectionExpression direction)
        {
            // The getter returns a reference. Keep the caller's direction both in
            // the syntax and on the synthesized call for later ref materialization.
            replacement.AddAnnotation(new OutlinedReference());
            direction.Expression = replacement;
        }
        else node.ReplaceWith(replacement);
    }

    private static bool OutlineChainsInStatement(
        Statement stmt,
        TemplateIndex templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        MatchBudget budget)
    {
        var changed = false;
        foreach (var root in GetDirectOwnedExprRoots(stmt))
        {
            var bins = AstWalk.Collect<BinaryOperatorExpression>(root, static b =>
                b.Operator is BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr).AsEnumerable().Reverse().ToList();
            if (root is BinaryOperatorExpression rb && rb.Operator is BinaryOperatorType.ConditionalAnd or BinaryOperatorType.ConditionalOr)
                bins.Add(rb);

            foreach (var bin in bins)
            {
                var curBin = bin;
                if (curBin.Parent is null || !AstWalk.IsAttachedTo(curBin, stmt)) continue;
                if (curBin.Parent is BinaryOperatorExpression parentBin && parentBin.Operator == curBin.Operator)
                    continue;

                var op = curBin.Operator;
                var chain = new List<Expression>();
                FlattenLogicChain(curBin, op, chain);
                if (chain.Count < 2) continue;

                var madeProgress = true;
                while (madeProgress && chain.Count >= 2)
                {
                    madeProgress = false;
                    for (var idx = 0; idx + 1 < chain.Count; idx++)
                    {
                        foreach (var tmpl in templates.ChainTemplates)
                        {
                            if (!budget.Spend()) return changed;
                            ExportProfiler.CountChainAttempt();
                            if (IsSameCallee(tmpl, caller) || tmpl.PureReturnExpression is not BinaryOperatorExpression tBin)
                                continue;
                            if (IsSingleReturnPeerOutline(tmpl, caller, curBin)) continue;

                            if (op == BinaryOperatorType.ConditionalAnd && tBin.Operator == BinaryOperatorType.ConditionalAnd)
                            {
                                if (TryMatchAdjacentPair(tBin.Left, tBin.Right, chain[idx], chain[idx + 1], negated: false, tmpl, caller, aliases, out var rep))
                                {
                                    ReplaceChainPair(curBin, ref chain, idx, rep);
                                    madeProgress = true;
                                    changed = true;
                                    break;
                                }
                            }
                            else if (op == BinaryOperatorType.ConditionalOr && tBin.Operator == BinaryOperatorType.ConditionalAnd)
                            {
                                // De Morgan: `!(A && B)` == `!A || !B`
                                if (TryMatchAdjacentPair(tBin.Left, tBin.Right, chain[idx], chain[idx + 1], negated: true, tmpl, caller, aliases, out var innerCall))
                                {
                                    var negRep = new UnaryOperatorExpression(UnaryOperatorType.Not, innerCall);
                                    ReplaceChainPair(curBin, ref chain, idx, negRep);
                                    madeProgress = true;
                                    changed = true;
                                    break;
                                }
                            }
                        }
                        if (madeProgress) break;
                    }
                    if (chain.Count < 2) break;
                    // Refresh chain root in case ReplaceChainPair swapped `curBin` inside its parent.
                    var attached = chain[0].Ancestors.OfType<BinaryOperatorExpression>().LastOrDefault(b => b.Operator == op && AstWalk.IsAttachedTo(b, stmt));
                    if (attached is null) break;
                    curBin = attached;
                }
            }
        }
        return changed;
    }

    private static IEnumerable<Expression> GetDirectOwnedExprRoots(Statement stmt)
    {
        switch (stmt)
        {
            case ExpressionStatement es:
                if (es.Expression is not null) yield return es.Expression;
                yield break;
            case VariableDeclarationStatement vds:
                foreach (var v in vds.Variables)
                    if (v.Initializer is not null) yield return v.Initializer;
                yield break;
            case ReturnStatement rs:
                if (rs.Expression is not null) yield return rs.Expression;
                yield break;
            case ThrowStatement ts:
                if (ts.Expression is not null) yield return ts.Expression;
                yield break;
            case IfElseStatement ifs:
                for (IfElseStatement? cur = ifs; cur is not null; cur = cur.FalseStatement as IfElseStatement)
                {
                    if (cur.Condition is not null) yield return cur.Condition;
                }
                yield break;
            case WhileStatement ws:
                if (ws.Condition is not null) yield return ws.Condition;
                yield break;
            case DoWhileStatement dws:
                if (dws.Condition is not null) yield return dws.Condition;
                yield break;
            case ForStatement fs:
                if (fs.Condition is not null) yield return fs.Condition;
                yield break;
            case SwitchStatement ss:
                if (ss.Expression is not null) yield return ss.Expression;
                yield break;
        }
    }

    private static IEnumerable<BlockStatement> CollectDirectChildBlocks(Statement stmt)
    {
        switch (stmt)
        {
            case BlockStatement b:
                yield return b;
                yield break;
            case IfElseStatement ifs:
                foreach (var cb in CollectBranchBlocks(ifs.TrueStatement)) yield return cb;
                foreach (var cb in CollectBranchBlocks(ifs.FalseStatement)) yield return cb;
                yield break;
            case WhileStatement ws:
                foreach (var cb in CollectBranchBlocks(ws.EmbeddedStatement)) yield return cb;
                yield break;
            case DoWhileStatement dws:
                foreach (var cb in CollectBranchBlocks(dws.EmbeddedStatement)) yield return cb;
                yield break;
            case ForStatement fs:
                foreach (var cb in CollectBranchBlocks(fs.EmbeddedStatement)) yield return cb;
                yield break;
            case ForeachStatement fes:
                foreach (var cb in CollectBranchBlocks(fes.EmbeddedStatement)) yield return cb;
                yield break;
            case SwitchStatement ss:
                foreach (var sec in ss.SwitchSections)
                    foreach (var s in sec.Statements)
                        foreach (var cb in CollectBranchBlocks(s)) yield return cb;
                yield break;
        }
    }

    private static IEnumerable<BlockStatement> CollectBranchBlocks(Statement s)
    {
        if (s is null) yield break;
        if (s is BlockStatement b) { yield return b; yield break; }
        if (s is IfElseStatement nestedIf)
        {
            foreach (var cb in CollectDirectChildBlocks(nestedIf)) yield return cb;
        }
    }

    private static void UpdateLiveAliasesAfterStatement(
        Statement stmt,
        Dictionary<string, Expression> liveAliases,
        Dictionary<string, Expression> baseAliases)
    {
        switch (stmt)
        {
            case VariableDeclarationStatement { Variables.Count: 1 } vds
                when vds.Variables.Single() is var v:
                InvalidateAliasesReferencing(liveAliases, v.Name);
                if (v.Initializer is not null && v.Initializer is not DefaultValueExpression
                    && !(vds.Type is ComposedType { HasRefSpecifier: true })
                    && !HasSideEffects(v.Initializer))
                {
                    liveAliases[v.Name] = ResolveThroughAliases(v.Initializer, liveAliases);
                }
                return;

            case ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lid, Right: var r } }:
                InvalidateAliasesReferencing(liveAliases, lid.Identifier);
                if (!HasSideEffects(r))
                    liveAliases[lid.Identifier] = ResolveThroughAliases(r, liveAliases);
                return;

            case LabelStatement:
                liveAliases.Clear();
                foreach (var kv in baseAliases) liveAliases[kv.Key] = kv.Value;
                return;

            default:
                // Invalidate aliases for any local modified anywhere inside nested statements / conditions.
                AstWalk.ForEachNode(stmt, n =>
                {
                    if (n is AssignmentExpression a && a.Left is IdentifierExpression aid)
                        InvalidateAliasesReferencing(liveAliases, aid.Identifier);
                    else if (n is DirectionExpression d && d.Expression is IdentifierExpression did)
                        InvalidateAliasesReferencing(liveAliases, did.Identifier);
                    else if (n is UnaryOperatorExpression { Operator: UnaryOperatorType.Increment or UnaryOperatorType.Decrement or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement } u
                        && u.Expression is IdentifierExpression uid)
                        InvalidateAliasesReferencing(liveAliases, uid.Identifier);
                });
                return;
        }
    }

    private static void InvalidateAliasesReferencing(Dictionary<string, Expression> liveAliases, string varName)
    {
        liveAliases.Remove(varName);
        var toRemove = liveAliases
            .Where(kv => ReferencesIdentifier(kv.Value, varName))
            .Select(kv => kv.Key)
            .ToList();
        foreach (var k in toRemove) liveAliases.Remove(k);
    }

    private static bool TryMatchAdjacentPair(
        Expression tLeft,
        Expression tRight,
        Expression cLeft,
        Expression cRight,
        bool negated,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        out Expression callExpr)
    {
        callExpr = null!;
        var bindings = new MatchBindings();
        Expression? receiver = null;
        var recvThis = false;

        Expression tl, tr, cl, cr;
        if (!negated)
        {
            tl = tLeft;
            tr = tRight;
            cl = Unparen(cLeft);
            cr = Unparen(cRight);
        }
        else
        {
            if (!StripNegationForDeMorgan(tLeft, cLeft, out tl, out cl)) return false;
            if (!StripNegationForDeMorgan(tRight, cRight, out tr, out cr)) return false;
        }

        if (!MatchExpr(tl, cl, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
            return false;
        if (!MatchExpr(tr, cr, tmpl, caller, aliases, bindings, ref receiver, ref recvThis))
            return false;
        if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: true))
            return false;
        if (!ValidateArgumentBindings(tmpl, tmpl.PureReturnExpression!, bindings, receiver))
            return false;

        var built = BuildCallOrPropertyExpr(tmpl, caller, receiver, recvThis, bindings);
        if (built is null) return false;
        callExpr = built;
        return true;
    }

    private static bool StripNegationForDeMorgan(Expression tExpr, Expression cExpr, out Expression effectiveT, out Expression effectiveC)
    {
        if (StripOuterNot(cExpr) is { } cInner)
        {
            effectiveT = tExpr;
            effectiveC = cInner;
            return true;
        }
        if (StripOuterNot(tExpr) is { } tInner)
        {
            effectiveT = tInner;
            effectiveC = Unparen(cExpr);
            return true;
        }
        effectiveT = null!;
        effectiveC = null!;
        return false;
    }

    private static void ReplaceChainPair(BinaryOperatorExpression root, ref List<Expression> chain, int pairIdx, Expression replacement)
    {
        var updated = new List<Expression>(chain.Count - 1);
        for (var i = 0; i < chain.Count; i++)
        {
            if (i == pairIdx)
            {
                updated.Add(replacement);
                i++; // skip pairIdx + 1
            }
            else
            {
                updated.Add(chain[i].Detach());
            }
        }
        var rebuilt = updated[0];
        for (var i = 1; i < updated.Count; i++)
            rebuilt = new BinaryOperatorExpression(rebuilt, root.Operator, updated[i]);
        root.ReplaceWith(rebuilt);
        chain = updated;
    }

    private static Expression? StripOuterNot(Expression e)
    {
        e = Unparen(e);
        if (e is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } u)
            return Unparen(u.Expression);
        return null;
    }

    private static void FlattenLogicChain(Expression e, BinaryOperatorType op, List<Expression> dest)
    {
        while (e is ParenthesizedExpression p) e = p.Expression;
        if (e is BinaryOperatorExpression b && b.Operator == op)
        {
            FlattenLogicChain(b.Left, op, dest);
            FlattenLogicChain(b.Right, op, dest);
            return;
        }
        dest.Add(e);
    }

}
