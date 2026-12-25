using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;

namespace Il2CppStudio.Core.Decompilation.Transforms;

public static partial class InlinedCallReconstructor
{
    // ------------------------------------------------------------------ statement-sequence outlining

    private static bool OutlineStatements(
        BlockStatement body, List<CalleeTemplate> templates,
        List<CalleeTemplate> singleIfTemplates, CallerContext caller, MatchBudget budget)
    {
        var changed = false;
        // Candidate templates for this body, computed once per call: every member
        // name in a template must occur somewhere in the body (as a member
        // reference, a bare identifier, or inside an alias definition, all of
        // which live in the body) for any run in any block to match it. This is
        // the same necessary condition FirstStatementMayMatch checks per block,
        // hoisted so the per-block sweep only walks plausible templates. Order
        // is preserved, so which template wins never changes.
        var bodyNames = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<MemberReferenceExpression>(body, m => bodyNames.Add(m.MemberName));
        AstWalk.Visit<IdentifierExpression>(body, id => bodyNames.Add(id.Identifier));
        var candidates = templates
            .Where(t =>
            {
                var names = TemplateMemberNames(t);
                return names.Length == 0 || names.All(bodyNames.Contains);
            })
            .ToList();
        var singleIfCandidates = singleIfTemplates
            .Where(t =>
            {
                var names = TemplateMemberNames(t);
                return names.Length == 0 || names.All(bodyNames.Contains);
            })
            .ToList();
        // Collect deepest blocks first (bottom-up outlining).
        var blocks = new List<BlockStatement> { body };
        AstWalk.CollectInto(body, blocks);
        blocks.Reverse();

        foreach (var block in blocks)
        {
            if (!ReferenceEquals(block, body) && !AstWalk.IsAttachedTo(block, body)) continue;

            var blockProgress = true;
            while (blockProgress)
            {
                blockProgress = false;
                var stmts = block.Statements.ToList();
                var aliases = BuildEffectiveAliasesForBlock(block, body, caller);

                // First: try matching single-if trailing conjunct split (`if (A && !bullySeen) { body }` -> `if (A) { TargetBully(); }`)
                for (var i = 0; i < stmts.Count; i++)
                {
                    if (stmts[i] is IfElseStatement { FalseStatement: null } ifs
                        && TrySplitIfTailConjunctMatch(ifs, singleIfCandidates, caller, aliases, stmts, i, out var rewrittenIf))
                    {
                        ifs.ReplaceWith(rewrittenIf);
                        blockProgress = true;
                        changed = true;
                        break;
                    }
                }
                if (blockProgress) continue;

                // Second: match contiguous runs of normalized statements, trying higher-Weight templates before earlier offsets
                // so a smaller prefix helper at `i` cannot split a larger callee starting at `i + 1` (e.g., `ConfirmReset` -> `ResetToDefaults`).
                // Prefilter: a template whose first statement is an expression statement
                // mentioning member names that appear nowhere in this block cannot match
                // any run in it (member names are matched literally); skipping it here
                // keeps the quadratic sweep off hopeless templates without changing which
                // template wins. All other first-statement shapes are always tried.
                var blockMemberNames = new HashSet<string>(StringComparer.Ordinal);
                foreach (var stmt in stmts)
                {
                    AstWalk.Visit<MemberReferenceExpression>(stmt, m => blockMemberNames.Add(m.MemberName));
                    AstWalk.Visit<IdentifierExpression>(stmt, id => blockMemberNames.Add(id.Identifier));
                }
                // A template member can also match through an aliased local whose
                // defining expression lives in an outer block.
                foreach (var aliased in aliases.Values)
                {
                    AstWalk.Visit<MemberReferenceExpression>(aliased, m => blockMemberNames.Add(m.MemberName));
                    AstWalk.Visit<IdentifierExpression>(aliased, id => blockMemberNames.Add(id.Identifier));
                }
                var blockRootNames = new HashSet<string>(StringComparer.Ordinal);
                var blockKinds = new HashSet<Type>();
                foreach (var stmt in stmts)
                {
                    blockKinds.Add(stmt.GetType());
                    if (stmt is ExpressionStatement { Expression: { } rootExpr }
                        && StatementRootName(rootExpr) is { } rootName)
                        blockRootNames.Add(rootName);
                    // Embedded assignments normalize into a leading expression
                    // statement (`T v = (lhs = rhs);`, `if ((x = rhs) op k)`).
                    if (stmt is VariableDeclarationStatement decl)
                        foreach (var variable in decl.Variables)
                            if (variable.Initializer is { } init
                                && StatementRootName(init) is { } declRoot)
                                blockRootNames.Add(declRoot);
                    if (stmt is IfElseStatement { Condition: { } condition }
                        && StatementRootName(condition) is { } condRoot)
                        blockRootNames.Add(condRoot);
                }
                foreach (var tmpl in candidates.Where(t =>
                             t.Statements.Count <= stmts.Count
                             && FirstStatementMayMatch(t, blockMemberNames, blockRootNames, blockKinds)))
                {
                    if (IsSameCallee(tmpl, caller) || tmpl.Statements.Count == 0) continue;

                    for (var i = 0; i < stmts.Count; i++)
                    {
                        if (!budget.Spend()) return changed;
                        ExportProfiler.CountStmtAttempt();
                        if (TryMatchStatementRun(block, stmts, i, tmpl, caller, aliases, out var endIdx, out var callStmt, out var preservedDecls))
                        {
                            foreach (var decl in preservedDecls)
                                block.Statements.InsertBefore(stmts[i], decl);
                            block.Statements.InsertBefore(stmts[i], callStmt);
                            for (var r = i; r <= endIdx; r++)
                                stmts[r].Remove();
                            blockProgress = true;
                            changed = true;
                            break;
                        }
                    }
                    if (blockProgress) break;
                }
            }
        }
        return changed;
    }

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<CalleeTemplate, string[]>
        FirstStatementNames = new();

    private static readonly System.Runtime.CompilerServices.ConditionalWeakTable<CalleeTemplate, string[]>
        AllStatementNames = new();

    /// <summary>Every member name mentioned anywhere in the template body.</summary>
    private static string[] TemplateMemberNames(CalleeTemplate tmpl) =>
        AllStatementNames.GetValue(tmpl, static t =>
        {
            var names = new HashSet<string>(StringComparer.Ordinal);
            foreach (var stmt in t.Statements)
                AstWalk.Visit<MemberReferenceExpression>(stmt, m => names.Add(m.MemberName));
            return names.ToArray();
        });

    /// <summary>Conservative statement-template prefilter; see OutlineStatements.</summary>
    private static bool FirstStatementMayMatch(
        CalleeTemplate tmpl, HashSet<string> blockMemberNames,
        HashSet<string> blockRootNames, HashSet<Type> blockKinds)
    {
        if (tmpl.Statements.Count == 0) return false;
        var first = tmpl.Statements[0];
        if (first is not ExpressionStatement { Expression: { } expr })
        {
            // Declaration-first templates match through hoisted/alias skipping;
            // other kinds must literally occur in the block (the if-tail split is
            // tried separately over the unfiltered template list). Either way the
            // whole-template member names must occur in the block.
            if (first is not VariableDeclarationStatement && !blockKinds.Contains(first.GetType()))
                return false;
            var declNames = TemplateMemberNames(tmpl);
            return declNames.Length == 0 || declNames.All(blockMemberNames.Contains);
        }
        // The run's first expression statement root name must occur as some
        // statement root in the block (or as the swap partner's root).
        if (StatementRootName(expr) is { } rootName && !blockRootNames.Contains(rootName))
        {
            var swapRoot = tmpl.Statements.Count > 1
                && tmpl.Statements[1] is ExpressionStatement { Expression: { } second }
                ? StatementRootName(second) : null;
            if (swapRoot is null || !blockRootNames.Contains(swapRoot))
                return false;
        }
        // No member names (parameter/identifier arithmetic): always try. Otherwise
        // every member name in the whole template must occur in the block (as a
        // member reference or a bare identifier for this-members, or through an
        // alias): MatchExpr compares member names literally and every template
        // statement must match a caller statement in this block, so a missing
        // name anywhere in the template is a proof the run cannot match here.
        var names = TemplateMemberNames(tmpl);
        return names.Length == 0 || names.All(blockMemberNames.Contains);
    }

    private static bool TrySplitIfTailConjunctMatch(
        IfElseStatement callerIf,
        List<CalleeTemplate> templates,
        CallerContext caller,
        Dictionary<string, Expression> aliases,
        List<Statement> stmts,
        int stmtIdx,
        out Statement rewrittenIf)
    {
        rewrittenIf = null!;
        var condRoot = Unparen(callerIf.Condition);
        if (condRoot is not BinaryOperatorExpression { Operator: BinaryOperatorType.ConditionalAnd or BinaryOperatorType.BitwiseAnd } topBin)
            return false;

        Expression prefixCond;
        Expression tailCond;
        if (topBin.Operator == BinaryOperatorType.ConditionalAnd)
        {
            var conjuncts = new List<Expression>();
            FlattenLogicChain(topBin, BinaryOperatorType.ConditionalAnd, conjuncts);
            if (conjuncts.Count < 2) return false;
            tailCond = Unparen(conjuncts[^1]);
            if (HasSideEffects(tailCond)) return false;
            prefixCond = Unparen(conjuncts[0]).Clone();
            for (var c = 1; c < conjuncts.Count - 1; c++)
                prefixCond = new BinaryOperatorExpression(prefixCond, BinaryOperatorType.ConditionalAnd, Unparen(conjuncts[c]).Clone());
        }
        else
        {
            prefixCond = Unparen(topBin.Left).Clone();
            tailCond = Unparen(topBin.Right);
            if (HasSideEffects(tailCond))
                return false;
        }
        var synthIf = new IfElseStatement(tailCond.Clone(), (Statement)callerIf.TrueStatement.Clone());

        var synthNames = new HashSet<string>(StringComparer.Ordinal);
        AstWalk.Visit<MemberReferenceExpression>(synthIf, m => synthNames.Add(m.MemberName));
        AstWalk.Visit<IdentifierExpression>(synthIf, id => synthNames.Add(id.Identifier));
        foreach (var aliased in aliases.Values)
        {
            AstWalk.Visit<MemberReferenceExpression>(aliased, m => synthNames.Add(m.MemberName));
            AstWalk.Visit<IdentifierExpression>(aliased, id => synthNames.Add(id.Identifier));
        }
        foreach (var tmpl in templates)
        {
            if (IsSameCallee(tmpl, caller) || tmpl.Statements.Count != 1) continue;
            if (tmpl.Statements[0] is not IfElseStatement { FalseStatement: null }) continue;
            var tmplNames = TemplateMemberNames(tmpl);
            if (tmplNames.Length > 0 && !tmplNames.All(synthNames.Contains)) continue;

            var bindings = new MatchBindings();
            Expression? receiver = null;
            var recvThis = false;
            var tempAliases = new Dictionary<string, Expression>(aliases, StringComparer.Ordinal);
            var ctx = new MatchContext(tmpl, caller, tempAliases, bindings, stmts, stmtIdx, stmtIdx);
            if (!MatchStatement(tmpl.Statements[0], synthIf, ctx, ref receiver, ref recvThis))
                continue;
            if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: false))
                continue;
            if (!ValidateStatementArgBindings(tmpl, bindings, receiver))
                continue;

            var callStmt = BuildCallStatement(tmpl, caller, receiver, recvThis, bindings);
            if (callStmt is null) continue;

            rewrittenIf = new IfElseStatement(prefixCond, new BlockStatement { Statements = { callStmt } });
            return true;
        }
        return false;
    }

    /// <summary>
    /// Cheap first-statement reject for statement runs, before any alias/binding
    /// allocation: statement kinds must be compatible (allowing the known
    /// normalizations: hoisted/alias declarations, embedded-assign if-split), and
    /// expression-statement root member names must agree (allowing the adjacent
    /// field-assign swap). Anything unrecognised is always tried.
    /// </summary>
    private static bool FirstRunMayMatch(
        IReadOnlyList<Statement> tStmts, List<Statement> stmts, int startIdx)
    {
        var t0 = tStmts[0];
        var c0 = stmts[startIdx];
        // Hoisted default declarations and alias declarations are skipped inside a run.
        if (c0 is VariableDeclarationStatement) return true;
        if (t0 is VariableDeclarationStatement) return true;
        if (t0.GetType() != c0.GetType())
        {
            // Embedded-assign normalization: caller if-statement splits into two
            // statements matching the template's first two.
            if (c0 is IfElseStatement && tStmts.Count > 1) return true;
            return false;
        }
        if (t0 is ExpressionStatement { Expression: { } tExpr }
            && c0 is ExpressionStatement { Expression: { } cExpr })
        {
            var tRoot = StatementRootName(tExpr);
            var cRoot = StatementRootName(cExpr);
            if (tRoot is null || cRoot is null || tRoot == cRoot) return true;
            // Adjacent independent field-assign swap.
            if (tStmts.Count > 1 && startIdx + 1 < stmts.Count
                && tStmts[1] is ExpressionStatement { Expression: { } t1Expr }
                && stmts[startIdx + 1] is ExpressionStatement { Expression: { } c1Expr })
                return StatementRootName(t1Expr) == cRoot && StatementRootName(c1Expr) == tRoot;
            return false;
        }
        return true;
    }

    private static string? StatementRootName(Expression expr) => Unparen(expr) switch
    {
        InvocationExpression { Target: MemberReferenceExpression m } => m.MemberName,
        AssignmentExpression { Left: MemberReferenceExpression m } => m.MemberName,
        AssignmentExpression { Left: IdentifierExpression id } => id.Identifier,
        MemberReferenceExpression m => m.MemberName,
        UnaryOperatorExpression u => StatementRootName(u.Expression),
        _ => null,
    };

    private static bool TryMatchStatementRun(
        BlockStatement block,
        List<Statement> stmts,
        int startIdx,
        CalleeTemplate tmpl,
        CallerContext caller,
        Dictionary<string, Expression> baseAliases,
        out int endIdx,
        out Statement callStmt,
        out List<VariableDeclarationStatement> preservedDecls)
    {
        endIdx = -1;
        callStmt = null!;
        preservedDecls = [];

        var tStmts = tmpl.Statements;
        if (startIdx + tStmts.Count > stmts.Count) return false;
        if (!FirstRunMayMatch(tStmts, stmts, startIdx)) return false;

        var bindings = new MatchBindings();
        var tempAliases = new Dictionary<string, Expression>(baseAliases, StringComparer.Ordinal);
        Expression? receiver = null;
        var recvThis = false;

        var cIdx = startIdx;
        var tIdx = 0;
        var skippedAliases = new List<(string LocalName, int StmtIdx)>();
        var candidatePreservedDecls = new List<VariableDeclarationStatement>();
        var hoistedMatchedLocals = new HashSet<string>(StringComparer.Ordinal);

        while (tIdx < tStmts.Count)
        {
            if (cIdx >= stmts.Count) return false;

            // Skip hoisted `T v = default(T);` or uninitialized `T v;` declarations encountered inside the run cleanly (preserve if used after the run).
            // A hoisted `T v;` / `T v = default(T);` at the start of a run is not part of the callee: ILSpy lifts locals
            // to the caller's body. It must stay out of the removed range whenever something after the run reads it,
            // even when the template's own first statement is a declaration (the callee's local of the same shape).
            if (stmts[cIdx] is VariableDeclarationStatement { Variables.Count: 1 } defaultDecl
                && defaultDecl.Variables.Single() is { Initializer: DefaultValueExpression } or { Initializer: null })
            {
                candidatePreservedDecls.Add(defaultDecl);
                cIdx++;
                continue;
            }

            // Allow skipping harmless single-use alias declarations or single-use dead spill assignments inside a run,
            // as long as the assigned variable isn't read after the run.
            if (TryConsumeInRunAlias(stmts, block, cIdx, tempAliases, caller, out var aliasLocal, out var aliasRhs))
            {
                // First try matching directly WITHOUT skipping (e.g. if the template itself declares a local like `AudioClip audioClip = audioQueue[i]`).
                var probeBindings = bindings.Clone();
                var probeReceiver = receiver;
                var probeRecvThis = recvThis;
                var probeCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), probeBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                if (!MatchStatement(tStmts[tIdx], stmts[cIdx], probeCtx, ref probeReceiver, ref probeRecvThis))
                {
                    tempAliases[aliasLocal] = aliasRhs;
                    skippedAliases.Add((aliasLocal, cIdx));
                    cIdx++;
                    continue;
                }
            }

            // Try 2-statement adjacent independent field assignment swap (`a.f1 = e1; a.f2 = e2;` <-> `a.f2 = e2; a.f1 = e1;`).
            if (tIdx + 1 < tStmts.Count && cIdx + 1 < stmts.Count
                && AreSwappableFieldAssigns(tStmts[tIdx], tStmts[tIdx + 1])
                && AreSwappableFieldAssigns(stmts[cIdx], stmts[cIdx + 1]))
            {
                var swapBindings = bindings.Clone();
                var swapReceiver = receiver;
                var swapRecvThis = recvThis;
                var swapCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), swapBindings, stmts, startIdx, cIdx + 1, hoistedMatchedLocals);
                if (MatchStatement(tStmts[tIdx], stmts[cIdx + 1], swapCtx, ref swapReceiver, ref swapRecvThis)
                    && MatchStatement(tStmts[tIdx + 1], stmts[cIdx], swapCtx, ref swapReceiver, ref swapRecvThis))
                {
                    bindings = swapBindings;
                    receiver = swapReceiver;
                    recvThis = swapRecvThis;
                    tIdx += 2;
                    cIdx += 2;
                    continue;
                }
            }

            // Try normalized embedded-assign condition split (`if ((x = rhs) op k)` -> `x = rhs; if (x op k)`).
            if (stmts[cIdx] is IfElseStatement callerIf && tIdx + 1 < tStmts.Count)
            {
                var norm = new List<Statement>();
                TemplateExtractor.NormalizeStatementInto((Statement)callerIf.Clone(), norm);
                if (norm.Count == 2)
                {
                    var normBindings = bindings.Clone();
                    var normReceiver = receiver;
                    var normRecvThis = recvThis;
                    var normCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), normBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                    if (MatchStatement(tStmts[tIdx], norm[0], normCtx, ref normReceiver, ref normRecvThis)
                        && MatchStatement(tStmts[tIdx + 1], norm[1], normCtx, ref normReceiver, ref normRecvThis))
                    {
                        bindings = normBindings;
                        receiver = normReceiver;
                        recvThis = normRecvThis;
                        tIdx += 2;
                        cIdx++;
                        continue;
                    }
                }
            }

            // Handle `T v = (lhs = rhs);` where caller aliases an embedded assignment (`float num = (baldiScript.baldiAnger = value + ...)`).
            if (stmts[cIdx] is VariableDeclarationStatement { Variables.Count: 1 } embeddedVd
                && embeddedVd.Variables.Single() is { Initializer: {} rawInit } embeddedVar
                && Unparen(rawInit) is AssignmentExpression { Operator: AssignmentOperatorType.Assign } embeddedAssign)
            {
                var embBindings = bindings.Clone();
                var embReceiver = receiver;
                var embRecvThis = recvThis;
                var embCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), embBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                if (MatchStatement(tStmts[tIdx], new ExpressionStatement((Expression)embeddedAssign.Clone()), embCtx, ref embReceiver, ref embRecvThis))
                {
                    bindings = embBindings;
                    receiver = embReceiver;
                    recvThis = embRecvThis;
                    tempAliases[embeddedVar.Name] = ResolveThroughAliases(embeddedAssign.Left, tempAliases);
                    skippedAliases.Add((embeddedVar.Name, cIdx));
                    tIdx++;
                    cIdx++;
                    continue;
                }
            }

            // Normal 1:1 statement match (including single-stmt normalized `T x = (a = b);`).
            var matchCtx = new MatchContext(tmpl, caller, tempAliases, bindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
            if (!MatchStatement(tStmts[tIdx], stmts[cIdx], matchCtx, ref receiver, ref recvThis))
            {
                if (stmts[cIdx] is VariableDeclarationStatement)
                {
                    var norm = new List<Statement>();
                    TemplateExtractor.NormalizeStatementInto((Statement)stmts[cIdx].Clone(), norm);
                    if (norm.Count == 2 && tIdx + 1 < tStmts.Count)
                    {
                        var normBindings = bindings.Clone();
                        var normReceiver = receiver;
                        var normRecvThis = recvThis;
                        var normCtx = new MatchContext(tmpl, caller, new Dictionary<string, Expression>(tempAliases, StringComparer.Ordinal), normBindings, stmts, startIdx, cIdx, hoistedMatchedLocals);
                        if (MatchStatement(tStmts[tIdx], norm[0], normCtx, ref normReceiver, ref normRecvThis)
                            && MatchStatement(tStmts[tIdx + 1], norm[1], normCtx, ref normReceiver, ref normRecvThis))
                        {
                            bindings = normBindings;
                            receiver = normReceiver;
                            recvThis = normRecvThis;
                            tIdx += 2;
                            cIdx++;
                            continue;
                        }
                    }
                }
                return false;
            }

            tIdx++;
            cIdx++;
        }

        var lastIdx = cIdx - 1;
        // Verify no skipped local assignment inside the matched run is read anywhere after `lastIdx` in `block` without overwrite,
        // nor referenced un-inlined in the captured call receiver or arguments.
        foreach (var (aliasName, _) in skippedAliases)
        {
            if (HasReadAfter(stmts, lastIdx + 1, aliasName))
                return false;
            if (receiver is not null && ReferencesIdentifier(receiver, aliasName))
                return false;
            foreach (var arg in bindings.Args.Values)
            {
                if (ReferencesIdentifier(arg, aliasName))
                    return false;
            }
        }
        foreach (var hoistedName in hoistedMatchedLocals)
        {
            if (HasReadAfter(stmts, lastIdx + 1, hoistedName))
                return false;
        }

        // A caller declaration consumed by the run is the only declaration of that name in this scope. The IL2CPP
        // compiler allocates the inlined callee's locals in the caller's frame and later callers reuse those slots,
        // so a statement after the run can still name the local (read or written). Outlining would delete its
        // declaration and leave a use of an undeclared name behind (CS0103), so the inlined body is kept instead.
        for (var k = startIdx; k <= lastIdx; k++)
        {
            if (stmts[k] is not VariableDeclarationStatement { Variables.Count: 1 } consumed) continue;
            if (candidatePreservedDecls.Contains(consumed)) continue;
            var consumedName = consumed.Variables.Single().Name;
            if (hoistedMatchedLocals.Contains(consumedName)) continue;
            for (var u = lastIdx + 1; u < stmts.Count; u++)
            {
                if (AstWalk.HasAny(stmts[u], n => n is IdentifierExpression id && id.Identifier == consumedName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == consumedName && mr.Target != id)))
                    return false;
            }
        }

        if (!CheckAccessibilityAndThreshold(tmpl, caller, receiver, recvThis, isExpr: false))
            return false;
        if (!ValidateStatementArgBindings(tmpl, bindings, receiver))
            return false;

        var built = BuildCallStatement(tmpl, caller, receiver, recvThis, bindings);
        if (built is null) return false;

        foreach (var pd in candidatePreservedDecls)
        {
            var pName = pd.Variables.Single().Name;
            var usedAfter = false;
            for (var k = lastIdx + 1; k < stmts.Count; k++)
            {
                if (AstWalk.HasAny(stmts[k], n => n is IdentifierExpression id && id.Identifier == pName
                    && !(id.Parent is MemberReferenceExpression mr && mr.MemberName == pName && mr.Target != id)))
                {
                    usedAfter = true;
                    break;
                }
            }
            if (usedAfter)
                preservedDecls.Add((VariableDeclarationStatement)pd.Clone());
        }

        endIdx = lastIdx;
        callStmt = built;
        return true;
    }

    private static bool TryConsumeInRunAlias(
        List<Statement> stmts,
        BlockStatement block,
        int idx,
        Dictionary<string, Expression> tempAliases,
        CallerContext caller,
        out string localName,
        out Expression rhs)
    {
        localName = "";
        rhs = null!;

        if (stmts[idx] is VariableDeclarationStatement { Variables.Count: 1 } vds
            && vds.Variables.Single() is { Initializer: {} init } v
            && !HasSideEffects(init)
            && !(vds.Type is ComposedType { HasRefSpecifier: true }))
        {
            localName = v.Name;
            rhs = ResolveThroughAliases(init, tempAliases);
            return caller.CallerLocalAndParamNames.Contains(localName) || !caller.OwnerMemberNames.Contains(localName);
        }

        if (stmts[idx] is ExpressionStatement
            {
                Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lhs, Right: var r }
            }
            && caller.CallerLocalAndParamNames.Contains(lhs.Identifier)
            && !HasSideEffects(r)
            && !(r is IdentifierExpression rid0 && rid0.Identifier == lhs.Identifier)
            && !AstWalk.HasAny(r, n => n is IdentifierExpression rid && rid.Identifier == lhs.Identifier))
        {
            localName = lhs.Identifier;
            rhs = ResolveThroughAliases(r, tempAliases);
            return true;
        }
        return false;
    }

    private static Expression ResolveThroughAliases(Expression expr, Dictionary<string, Expression> aliases)
    {
        var cur = expr;
        var depth = 0;
        while (depth++ < 6 && Unparen(cur) is IdentifierExpression id && aliases.TryGetValue(id.Identifier, out var aliased))
            cur = aliased;
        return cur;
    }

    private static bool AreSwappableFieldAssigns(Statement s1, Statement s2)
    {
        if (s1 is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var l1, Right: var r1 } })
            return false;
        if (s2 is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: var l2, Right: var r2 } })
            return false;
        if (!IsSimpleFieldTarget(l1) || !IsSimpleFieldTarget(l2)) return false;
        if (HasSideEffects(r1) || HasSideEffects(r2)) return false;
        var f1 = l1 is MemberReferenceExpression m1 ? m1.MemberName : ((IdentifierExpression)l1).Identifier;
        var f2 = l2 is MemberReferenceExpression m2 ? m2.MemberName : ((IdentifierExpression)l2).Identifier;
        return !string.Equals(f1, f2, StringComparison.Ordinal);
    }

    private static bool IsSimpleFieldTarget(Expression e) =>
        e is IdentifierExpression or MemberReferenceExpression;

}
