using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Semantics;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

/// <summary>
/// Rewrites iterator plumbing inside the laid-out body:
/// <c>&lt;&gt;2__current = V; …; &lt;&gt;1__state = k; return true;</c> → <c>…; yield return V; goto resume_k;</c>,
/// <c>return false;</c> → <c>yield break;</c>, other state stores are dropped, and field accesses become the
/// user's names (<c>&lt;&gt;4__this</c> → <c>this</c>, <c>&lt;time&gt;5__2</c> → <c>time</c>, parameter copies → parameters).
/// </summary>
public static class YieldRewriter
{
    public static bool Rewrite(BlockStatement body, StateMachineInfo info, IReadOnlyDictionary<long, string> labels, ISet<string> parameters) =>
        Rewrite(body, info, labels, parameters, out _);

    internal static bool Rewrite(BlockStatement body, StateMachineInfo info, IReadOnlyDictionary<long, string> labels,
        ISet<string> parameters, out string? failure)
    {
        failure = null;
        InlineSharedReturns(body);
        foreach (var ret in OwnNodes<ReturnStatement>(body).ToList())
        {
            if (ret.Expression is PrimitiveExpression { Value: false }) { ret.ReplaceWith(new YieldBreakStatement()); continue; }
            if (TryClassifyStateReturn(ret, body, out var isYieldReturn))
            {
                if (!isYieldReturn) { ret.ReplaceWith(new YieldBreakStatement()); continue; }
                ret.Expression = new PrimitiveExpression(true);
            }
            if (ret.Expression is not PrimitiveExpression { Value: true } || ret.Parent is not BlockStatement block)
            {
                failure = $"MoveNext has a return that cannot be paired with a yield ({ret.Expression?.GetType().Name ?? "void"})";
                return false;
            }
            var siblings = block.Statements.ToList();
            var at = siblings.IndexOf(ret);
            var stateIdx = -1;
            long state = 0;
            Statement? stateAssign = null;
            for (var si = at - 1; si >= 0; si--)
            {
                if (TryResolveStateStore(siblings[si], out state, out stateAssign))
                {
                    stateIdx = si;
                    break;
                }
            }
            var currentIdx = stateIdx < 0 ? -1 : siblings.FindLastIndex(at, s => IsFieldStore(s, StateMachineInfo.CurrentField, out _));
            Expression? fallbackYielded = null;
            Statement? fallbackStmtToRemove = null;
            Statement? fallbackStmtToRemove2 = null;
            if (stateIdx >= 0 && currentIdx < 0)
            {
                // SysV/Clang register reuse can leave `<>2__current` either as a raw `mov [...+18h], reg`
                // after an `ObjectCreateExpression` statement, or as `((MonoBehaviour)alias).m_CancellationTokenSource = expr`
                // (colliding at offset 0x18).
                for (var ci = at - 1; ci >= 0; ci--)
                {
                    if (siblings[ci] is LabelStatement or IfElseStatement or SwitchStatement or WhileStatement
                        or DoWhileStatement or ForStatement or ForeachStatement or GotoStatement or ReturnStatement)
                        break;
                    if (siblings[ci] is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: MemberReferenceExpression { MemberName: "m_CancellationTokenSource" } } ctsAssign }
                        && ctsAssign.Right is NullReferenceExpression or ObjectCreateExpression)
                    {
                        fallbackYielded = ctsAssign.Right.Detach();
                        fallbackStmtToRemove = siblings[ci];
                        break;
                    }
                    if (siblings[ci] is ExpressionStatement { Expression: InvocationExpression { Target: MemberReferenceExpression { MemberName: "Stmt" }, Arguments.Count: 1 } stmtInv }
                        && stmtInv.Arguments.Single() is PrimitiveExpression { Value: string asmText }
                        && StoresToCurrentField(asmText))
                    {
                        for (var oi = ci - 1; oi >= 0; oi--)
                        {
                            if (siblings[oi] is LabelStatement or IfElseStatement or SwitchStatement or WhileStatement
                                or DoWhileStatement or ForStatement or ForeachStatement or GotoStatement or ReturnStatement)
                                break;
                            if (siblings[oi] is ExpressionStatement { Expression: ObjectCreateExpression oce })
                            {
                                fallbackYielded = oce.Detach();
                                fallbackStmtToRemove = siblings[oi];
                                fallbackStmtToRemove2 = siblings[ci];
                                break;
                            }
                        }
                        if (fallbackYielded is not null) break;
                    }
                }
            }
            if (stateIdx < 0 || (currentIdx < 0 && fallbackYielded is null))
            {
                failure = stateIdx < 0
                    ? "return true has no preceding resume-state store in its block"
                    : "return true has no preceding current-value store in its block";
                return false;
            }
            if (!labels.TryGetValue(state, out var label))
            {
                failure = $"yield has no dispatch target for resume state {state}";
                return false;
            }

            Expression yielded;
            if (fallbackYielded is not null)
            {
                yielded = fallbackYielded;
                fallbackStmtToRemove?.Remove();
                fallbackStmtToRemove2?.Remove();
            }
            else
            {
                IsFieldStore(siblings[currentIdx], StateMachineInfo.CurrentField, out var value);
                var checkUntil = currentIdx < stateIdx ? stateIdx : at;
                var intervening = siblings.Skip(currentIdx + 1).Take(checkUntil - currentIdx - 1).Any(s => s != stateAssign);
                if (!intervening || value is PrimitiveExpression or NullReferenceExpression or IdentifierExpression)
                {
                    yielded = value!.Detach();
                    siblings[currentIdx].Remove();
                }
                else
                {
                    // Keep evaluation order: compute the yielded value where the original stored it.
                    var temp = new VariableDeclarationStatement(new PrimitiveType("object"), "current", value!.Detach());
                    siblings[currentIdx].ReplaceWith(temp);
                    yielded = new IdentifierExpression("current");
                }
            }
            if (stateAssign is not null && stateAssign.Parent == block)
            {
                var assignIdx = siblings.IndexOf(stateAssign);
                var stateVarName = stateAssign switch
                {
                    ExpressionStatement { Expression: AssignmentExpression { Left: IdentifierExpression stateVarId } } => stateVarId.Identifier,
                    VariableDeclarationStatement { Variables.Count: 1 } svd => svd.Variables.First().Name,
                    _ => null,
                };
                if (assignIdx >= 0 && stateVarName is not null
                    && !siblings.Skip(assignIdx + 1).Take(at - assignIdx - 1)
                        .Where(s => s != siblings[stateIdx] && s.Parent is not null)
                        .Any(s => s.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => id.Identifier == stateVarName)))
                {
                    ClearOrRemoveAssign(stateAssign);
                }
            }
            siblings[stateIdx].Remove();
            var yr = new YieldReturnStatement { Expression = yielded };
            ret.ReplaceWith(yr);
            block.Statements.InsertAfter(yr, new GotoStatement(label));
        }
        foreach (var s in OwnNodes<ExpressionStatement>(body).ToList())
        {
            if (StateStore(s) is not null || IsFieldStore(s, StateMachineInfo.StateField, out _))
            {
                s.Remove();
            }
            else if (s.Expression is AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression { Identifier: "_" }, Right: var discRhs }
                && (discRhs is DirectionExpression { Expression: var dirInner } ? dirInner : discRhs)
                    .DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => StateMachineInfo.IsPlumbing(id.Identifier))
                && (discRhs is DirectionExpression || ConditionTools.IsPure(discRhs)))
            {
                s.Remove();
            }
        }
        RenameLocalsShadowingParameters(body, parameters);
        var unresolvedNode = RewriteFields(body, info, parameters);
        if (unresolvedNode is null) return true;
        failure = $"iterator body still reads the state-machine field {unresolvedNode}";
        return false;
    }

    /// <summary>
    /// Renames any <c>MoveNext</c> local whose name collides with a lifted coroutine parameter
    /// (e.g. a local <c>UnityWebRequest.Result result</c> inside <c>post(Action&lt;string&gt; result, ...)</c>,
    /// which would otherwise fail with CS0136 once <c>this.result</c> becomes <c>result</c>).
    /// </summary>
    private static void RenameLocalsShadowingParameters(BlockStatement body, ISet<string> parameters)
    {
        if (parameters.Count == 0) return;
        var shadowing = OwnNodes<VariableDeclarationStatement>(body)
            .SelectMany(d => d.Variables)
            .Where(v => parameters.Contains(v.Name))
            .ToList();
        if (shadowing.Count == 0) return;

        var taken = new HashSet<string>(parameters, StringComparer.Ordinal);
        foreach (var id in OwnNodes<IdentifierExpression>(body)) taken.Add(id.Identifier);
        foreach (var vi in OwnNodes<VariableInitializer>(body)) taken.Add(vi.Name);

        foreach (var v in shadowing)
        {
            var oldName = v.Name;
            var n = 2;
            string fresh;
            do { fresh = oldName + n++; } while (!taken.Add(fresh));
            v.Name = fresh;
            foreach (var id in OwnNodes<IdentifierExpression>(body))
            {
                if (id.Identifier != oldName) continue;
                if (id.Annotation<MemberResolveResult>()?.Member is ICSharpCode.Decompiler.TypeSystem.IField) continue;
                id.Identifier = fresh;
            }
        }
    }

    public static void NormalizeBoolResultReturn(BlockStatement body)
    {
        foreach (var finalRet in OwnNodes<ReturnStatement>(body).Where(r => ExtractBoolResultId(r.Expression) is not null).ToList())
        {
            var resId = ExtractBoolResultId(finalRet.Expression)!;
            var name = resId.Identifier;
            string? returnLabel = null;
            if (finalRet.PrevSibling is LabelStatement retLbl)
            {
                returnLabel = retLbl.Label;
                InlineSharedStateTrampolinesBeforeReturn(body, retLbl, name);
                foreach (var g in OwnNodes<GotoStatement>(body).Where(g => g.Label == retLbl.Label).ToList())
                {
                    if (FindPrecedingConstAssign(g, name, out var s1, out var gv))
                    {
                        ClearOrRemoveAssign(s1);
                        g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(gv != 0)));
                    }
                    else if (g.PrevSibling is IfElseStatement gotoIf)
                    {
                        var fallback = FindPrecedingConstAssign(gotoIf, name, out var fallbackAssign, out var fv);
                        RewriteFallthroughResultAssigns(gotoIf, name);
                        if (fallback && DispatchLayout.CanFallThrough(gotoIf))
                        {
                            ClearOrRemoveAssign(fallbackAssign);
                            g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(fv != 0)));
                        }
                        else
                        {
                            // The result value on this path is not proven constant, so
                            // return exactly what the shared tail would have returned
                            // instead of inventing a value or dropping the jump.
                            g.ReplaceWith(new ReturnStatement(finalRet.Expression.Clone()));
                        }
                    }
                    else g.ReplaceWith(new ReturnStatement(finalRet.Expression.Clone()));
                }
                if (FindPrecedingConstAssign(retLbl, name, out var fallAssign, out var fv2))
                {
                    if (fallAssign is ExpressionStatement)
                        fallAssign.ReplaceWith(new ReturnStatement(new PrimitiveExpression(fv2 != 0)));
                    else
                    {
                        ClearOrRemoveAssign(fallAssign);
                        InsertBeforeStmt(retLbl, new ReturnStatement(new PrimitiveExpression(fv2 != 0)));
                    }
                }
                else if (retLbl.PrevSibling is Statement fallStmt)
                    RewriteFallthroughResultAssigns(fallStmt, name);
                if (!OwnNodes<GotoStatement>(body).Any(g => g.Label == retLbl.Label))
                    retLbl.Remove();
            }
            if (finalRet.PrevSibling is IfElseStatement prevIf)
            {
                var fallback = FindPrecedingConstAssign(prevIf, name, out var fallbackAssign, out var fv);
                RewriteFallthroughResultAssigns(prevIf, name);
                if (fallback && DispatchLayout.CanFallThrough(prevIf))
                {
                    ClearOrRemoveAssign(fallbackAssign);
                    InsertBeforeStmt(finalRet, new ReturnStatement(new PrimitiveExpression(fv != 0)));
                }
            }
            else if (finalRet.PrevSibling is SwitchStatement prevSwitch)
                RewriteSwitchBreakResultAssigns(prevSwitch, name);
            else if (FindPrecedingConstAssign(finalRet, name, out var directAssign, out var dv))
            {
                if (directAssign is ExpressionStatement)
                    directAssign.ReplaceWith(new ReturnStatement(new PrimitiveExpression(dv != 0)));
                else
                {
                    ClearOrRemoveAssign(directAssign);
                    InsertBeforeStmt(finalRet, new ReturnStatement(new PrimitiveExpression(dv != 0)));
                }
            }
            // The shared tail is only removed when no path can still reach it: no
            // surviving jump to its label and no fall-through from the preceding
            // statement. Otherwise it, and every assignment feeding it, stays.
            var labelJumpsRemain = returnLabel is not null
                && OwnNodes<GotoStatement>(body).Any(g => g.Label == returnLabel);
            if (labelJumpsRemain) continue;
            var keepProvenReturn = false;
            if (FinalReturnReachable(finalRet))
            {
                // A fall-through path may still have a proven result value: every
                // write on every path that can reach the tail is a literal, and all
                // such paths agree. Only then may the tail become a constant return;
                // otherwise it and its feeding assignments stay exactly as written.
                if (ProvenFallthroughResult(finalRet, name) is not { } proven) continue;
                finalRet.Expression = new PrimitiveExpression(proven != 0);
                keepProvenReturn = true;
            }
            // With the tail unreachable, literal assignments to the result and a
            // literal-initialized declaration are dead only when nothing else reads
            // the name. An assignment with a non-literal right side is never deleted
            // here: its evaluation may have side effects the reconstruction must keep.
            var stillRead = OwnNodes<IdentifierExpression>(body).Any(id => id.Identifier == name
                && !finalRet.Descendants.Contains(id)
                && !(id.Parent is AssignmentExpression assign && assign.Left == id));
            if (!stillRead)
            {
                foreach (var s in OwnNodes<ExpressionStatement>(body).Where(s => s.Expression is AssignmentExpression
                    {
                        Operator: AssignmentOperatorType.Assign,
                        Left: IdentifierExpression l,
                        Right: PrimitiveExpression { Value: int },
                    } && l.Identifier == name).ToList()) s.Remove();
                foreach (var d in OwnNodes<VariableDeclarationStatement>(body).Where(d => d.Variables.Count == 1
                    && d.Variables.Single().Name == name
                    && d.Variables.Single().Initializer is null or PrimitiveExpression or NullReferenceExpression).ToList()) d.Remove();
            }
            if (!keepProvenReturn)
            {
                if (finalRet.NextSibling is ThrowStatement { Expression: NullReferenceExpression } unreachableThrow)
                    unreachableThrow.Remove();
                finalRet.Remove();
            }
        }
    }

    /// <summary>
    /// The single literal value the result variable provably holds on every
    /// fall-through path into the shared return, or null when any such path is
    /// unknown or paths disagree. Jump paths into the tail have already been
    /// rewritten to their own returns, so only fall-through is evaluated here.
    /// </summary>
    private static int? ProvenFallthroughResult(ReturnStatement finalRet, string name)
    {
        if (finalRet.Parent is not BlockStatement block) return null;
        HashSet<int>? values = null; // null: unknown
        var falls = true;
        foreach (var stmt in block.Statements.TakeWhile(s => s != finalRet))
        {
            if (!falls) break;
            (falls, values) = EvalFallthrough(stmt, name, values);
        }
        return falls && values is { Count: 1 } ? values.Single() : null;
    }

    private static (bool Falls, HashSet<int>? Values) EvalFallthrough(
        Statement stmt, string name, HashSet<int>? incoming)
    {
        switch (stmt)
        {
            case ReturnStatement or GotoStatement or ThrowStatement or YieldBreakStatement
                or BreakStatement or ContinueStatement:
                return (false, null);
            case LabelStatement or EmptyStatement:
                return (true, incoming);
            case BlockStatement block:
            {
                var values = incoming;
                foreach (var inner in block.Statements)
                {
                    var (falls, next) = EvalFallthrough(inner, name, values);
                    if (!falls) return (false, null);
                    values = next;
                }
                return (true, values);
            }
            case IfElseStatement ifs:
            {
                if (WritesResult(ifs.Condition, name)) incoming = null;
                var (trueFalls, trueValues) = EvalFallthrough(ifs.TrueStatement, name, incoming);
                var (falseFalls, falseValues) = ifs.FalseStatement is null
                    ? (true, incoming)
                    : EvalFallthrough(ifs.FalseStatement, name, incoming);
                return Union(trueFalls, trueValues, falseFalls, falseValues);
            }
            case SwitchStatement sw:
            {
                if (WritesResult(sw.Expression, name)) incoming = null;
                // A break bound to this switch reaches past it with whatever value
                // held at the break; that path is not modelled, so stay unknown.
                if (sw.SwitchSections.Any(sec => GotoRules.HasUnboundBreakOrContinue(sec)))
                    return (true, null);
                var falls = false;
                HashSet<int>? values = null;
                var first = true;
                void Merge(bool sectionFalls, HashSet<int>? sectionValues)
                {
                    if (!sectionFalls) return;
                    if (first) { falls = true; values = sectionValues; first = false; }
                    else
                    {
                        var merged = Union(true, values, true, sectionValues);
                        falls = merged.Falls;
                        values = merged.Values;
                    }
                }
                if (!sw.SwitchSections.Any(sec => sec.CaseLabels.Any(label => label.Expression is null)))
                    Merge(true, incoming);
                foreach (var section in sw.SwitchSections)
                {
                    var sectionValues = incoming;
                    var sectionFalls = true;
                    foreach (var inner in section.Statements)
                    {
                        var (innerFalls, next) = EvalFallthrough(inner, name, sectionValues);
                        if (!innerFalls) { sectionFalls = false; break; }
                        sectionValues = next;
                    }
                    Merge(sectionFalls, sectionValues);
                }
                return (falls, values);
            }
            case WhileStatement or DoWhileStatement or ForStatement or ForeachStatement:
                return (true, WritesResult(stmt, name) ? null : incoming);
            case VariableDeclarationStatement decl when decl.Variables.Count == 1
                && decl.Variables.Single().Name == name:
            {
                var initializer = decl.Variables.Single().Initializer;
                return (true, initializer switch
                {
                    PrimitiveExpression { Value: int v } => [v],
                    null when decl.Type is PrimitiveType { Keyword: "int" or "long" or "byte" or "sbyte"
                        or "short" or "ushort" or "uint" or "ulong" } => [0],
                    _ => null,
                });
            }
            case ExpressionStatement { Expression: AssignmentExpression
                {
                    Operator: AssignmentOperatorType.Assign,
                    Left: IdentifierExpression lid,
                    Right: PrimitiveExpression { Value: int v },
                } } when lid.Identifier == name:
                return (true, [v]);
            default:
                return (true, WritesResult(stmt, name) ? null : incoming);
        }

        static (bool Falls, HashSet<int>? Values) Union(
            bool aFalls, HashSet<int>? a, bool bFalls, HashSet<int>? b)
        {
            if (!aFalls) return (bFalls, b);
            if (!bFalls) return (true, a);
            if (a is null || b is null) return (true, null);
            var merged = new HashSet<int>(a);
            merged.UnionWith(b);
            return (true, merged);
        }
    }

    private static bool WritesResult(AstNode node, string name) =>
        node.DescendantsAndSelf.Any(n =>
            n is AssignmentExpression { Left: IdentifierExpression w } && w.Identifier == name
            || n is DirectionExpression { Expression: IdentifierExpression d } && d.Identifier == name
            || n is UnaryOperatorExpression { Expression: IdentifierExpression u } un
                && u.Identifier == name
                && un.Operator is UnaryOperatorType.Increment or UnaryOperatorType.Decrement
                    or UnaryOperatorType.PostIncrement or UnaryOperatorType.PostDecrement);

    /// <summary>True when control can fall through from the statement before the shared
    /// result return into that return, so the return and its feeding assignments are live.</summary>
    private static bool FinalReturnReachable(ReturnStatement finalRet) =>
        finalRet.PrevSibling switch
        {
            null => true,
            LabelStatement => true,
            SwitchStatement sw => SwitchCanReachAfter(sw),
            Statement prev => DispatchLayout.CanFallThrough(prev),
            _ => true,
        };

    private static bool SwitchCanReachAfter(SwitchStatement sw)
    {
        // No default section: the switch may match nothing and fall through.
        if (!sw.SwitchSections.Any(sec => sec.CaseLabels.Any(label => label.Expression is null)))
            return true;
        foreach (var section in sw.SwitchSections)
        {
            var last = section.Statements.LastOrDefault(s => s is not LabelStatement);
            if (last is null or BreakStatement) return true;
            if (DispatchLayout.CanFallThrough(last)) return true;
            // A break bound to this switch reaches the statement after it even when
            // the section's last statement does not fall through.
            if (GotoRules.HasUnboundBreakOrContinue(section)) return true;
        }
        return false;
    }

    private static void RewriteSwitchBreakResultAssigns(SwitchStatement sw, string resultName)
    {
        foreach (var section in sw.SwitchSections)
            WalkForSwitchBreaks(section.Statements, resultName);

        static void WalkForSwitchBreaks(IEnumerable<Statement> stmts, string name)
        {
            foreach (var stmt in stmts.ToList())
            {
                switch (stmt)
                {
                    case BreakStatement brk:
                        if (FindPrecedingConstAssign(brk, name, out var s, out var v))
                        {
                            ClearOrRemoveAssign(s);
                            brk.ReplaceWith(new ReturnStatement(new PrimitiveExpression(v != 0)));
                        }
                        else if (brk.PrevSibling is IfElseStatement brkIf)
                        {
                            RewriteFallthroughResultAssigns(brkIf, name);
                            if (!DispatchLayout.CanFallThrough(brkIf))
                                brk.Remove();
                        }
                        break;
                    case BlockStatement block:
                        WalkForSwitchBreaks(block.Statements, name);
                        break;
                    case IfElseStatement ifs:
                        if (ifs.TrueStatement is not null) WalkForSwitchBreaks([ifs.TrueStatement], name);
                        if (ifs.FalseStatement is not null) WalkForSwitchBreaks([ifs.FalseStatement], name);
                        break;
                    // Do not descend into nested switches or loops whose `break` targets a different construct.
                    case SwitchStatement or WhileStatement or DoWhileStatement or ForStatement or ForeachStatement:
                        break;
                }
            }
        }
    }

    private static bool FindPrecedingConstAssign(AstNode before, string varName, out Statement assignStmt, out int value)
    {
        assignStmt = null!;
        value = 0;
        for (var cur = before.GetPrevSibling(n => n is Statement) as Statement;
             cur is not null;
             cur = cur.GetPrevSibling(n => n is Statement) as Statement)
        {
            if (cur is LabelStatement or IfElseStatement or SwitchStatement or WhileStatement or DoWhileStatement
                or ForStatement or ForeachStatement or GotoStatement or ReturnStatement or ThrowStatement
                or BreakStatement or ContinueStatement)
                return false;

            if (cur is VariableDeclarationStatement { Variables.Count: 1 } vd
                && vd.Variables.First() is { Name: var vdName, Initializer: PrimitiveExpression { Value: int dk } }
                && vdName == varName)
            {
                assignStmt = vd;
                value = dk;
                return true;
            }

            if (cur is ExpressionStatement
                {
                    Expression: AssignmentExpression
                    {
                        Operator: AssignmentOperatorType.Assign,
                        Left: IdentifierExpression lid,
                        Right: PrimitiveExpression { Value: int kv }
                    }
                } es && lid.Identifier == varName)
            {
                assignStmt = es;
                value = kv;
                return true;
            }

            if (cur.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => id.Identifier == varName))
                return false;
        }
        return false;
    }

    private static void ClearOrRemoveAssign(Statement assignStmt)
    {
        if (assignStmt is VariableDeclarationStatement vd && vd.Variables.Count == 1)
            vd.Variables.First().Initializer = null;
        else
            assignStmt.Remove();
    }

    private static void RewriteFallthroughResultAssigns(Statement stmt, string resultName)
    {
        switch (stmt)
        {
            case ExpressionStatement { Expression: AssignmentExpression { Left: IdentifierExpression lid, Right: PrimitiveExpression { Value: int pv } } } es
                when lid.Identifier == resultName:
                es.ReplaceWith(new ReturnStatement(new PrimitiveExpression(pv != 0)));
                break;
            case BlockStatement b:
                var last = b.Statements.LastOrDefault(s => s is not LabelStatement);
                if (last is not null)
                {
                    if (last is ExpressionStatement or IfElseStatement or BlockStatement)
                        RewriteFallthroughResultAssigns(last, resultName);
                    if (last.Parent == b
                        && DispatchLayout.CanFallThrough(last)
                        && last is not IfElseStatement
                        && FindPrecedingConstAssign(last, resultName, out var earlierAssign, out var epv))
                    {
                        ClearOrRemoveAssign(earlierAssign);
                        b.Statements.Add(new ReturnStatement(new PrimitiveExpression(epv != 0)));
                    }
                }
                if (b.Statements.LastOrDefault(s => s is not LabelStatement) is IfElseStatement trailingGuard
                    && trailingGuard.FalseStatement is null
                    && !DispatchLayout.CanFallThrough(trailingGuard.TrueStatement))
                {
                    var probe = (Statement)trailingGuard;
                    while (probe.GetPrevSibling(s => s is Statement) is IfElseStatement { FalseStatement: null } earlierGuard
                           && !DispatchLayout.CanFallThrough(earlierGuard.TrueStatement)
                           && !earlierGuard.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => id.Identifier == resultName))
                        probe = earlierGuard;

                    if (!trailingGuard.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => id.Identifier == resultName)
                        && FindPrecedingConstAssign(probe, resultName, out var guardAssign, out var gpv))
                    {
                        guardAssign.Remove();
                        b.Statements.Add(new ReturnStatement(new PrimitiveExpression(gpv != 0)));
                    }
                }
                break;
            case IfElseStatement ifs:
                RewriteFallthroughResultAssigns(ifs.TrueStatement, resultName);
                if (ifs.FalseStatement is not null)
                    RewriteFallthroughResultAssigns(ifs.FalseStatement, resultName);
                break;
        }
    }

    private static IdentifierExpression? ExtractBoolResultId(Expression? expr)
    {
        if (expr is BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality, Right: PrimitiveExpression { Value: 0 }, Left: var left })
            return (left is CastExpression c ? c.Expression : left) as IdentifierExpression;
        if (expr is InvocationExpression
            {
                Target: MemberReferenceExpression { MemberName: "Reinterpret", TypeArguments.Count: 1 } target,
                Arguments.Count: 1
            } inv
            && target.TypeArguments.First() is PrimitiveType { Keyword: "bool" }
            && inv.Arguments.First() is IdentifierExpression argId)
        {
            return argId;
        }
        return null;
    }

    public static void InlineSharedStateReturns(BlockStatement body)
    {
        foreach (var ret in OwnNodes<ReturnStatement>(body).ToList())
        {
            if (TryClassifyStateReturn(ret, body, out var isYieldReturn))
                ret.Expression = new PrimitiveExpression(isYieldReturn);
        }
        foreach (var lbl in OwnNodes<LabelStatement>(body).ToList())
        {
            var gotos = OwnNodes<GotoStatement>(body).Where(g => g.Label == lbl.Label).ToList();
            // Allow 0..4 pure setup statements (e.g. waitForSeconds = new WaitForSeconds(0f); waitForSeconds.m_Seconds = seconds;)
            // before `__1__state = stateVar; [__2__current = val;] return true;`.
            var setup = new List<Statement>();
            var cur = lbl.NextSibling as Statement;
            while (cur is not null && setup.Count < 4
                && cur is ExpressionStatement setupEs
                && !IsFieldStore(setupEs, StateMachineInfo.StateField, out _)
                && !IsFieldStore(setupEs, StateMachineInfo.CurrentField, out _)
                && setupEs.Expression is AssignmentExpression { Operator: AssignmentOperatorType.Assign })
            {
                setup.Add(setupEs);
                cur = cur.NextSibling as Statement;
            }
            if (cur is not ExpressionStatement s1
                || !IsFieldStore(s1, StateMachineInfo.StateField, out var rhs))
                continue;
            if (gotos.Count == 0)
            {
                if (setup.Count == 0 && DispatchLayout.CanFallThrough(lbl.PrevSibling as Statement))
                    lbl.Remove();
                continue;
            }
            ExpressionStatement? sCurrent = null;
            ReturnStatement? ret;
            if (s1.NextSibling is ExpressionStatement maybeCur && IsFieldStore(maybeCur, StateMachineInfo.CurrentField, out _))
            {
                sCurrent = maybeCur;
                ret = maybeCur.NextSibling as ReturnStatement;
            }
            else
            {
                ret = s1.NextSibling as ReturnStatement;
            }
            if (ret is not { Expression: PrimitiveExpression { Value: true } })
                continue;
            if (setup.Count > 0 && sCurrent is null)
                continue; // only allow setup prefix on full yield tails
            if (rhs is PrimitiveExpression { Value: int constKv } && constKv >= 0)
            {
                var fallsInConst = DispatchLayout.CanFallThrough(lbl.PrevSibling as Statement);
                foreach (var g in gotos)
                {
                    foreach (var st in setup) InsertBeforeStmt(g, st.Clone());
                    var stateAssign = new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression(StateMachineInfo.StateField),
                        new PrimitiveExpression(constKv)));
                    InsertBeforeStmt(g, stateAssign);
                    if (sCurrent is not null) InsertBeforeStmt(g, sCurrent.Clone());
                    g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(true)));
                }
                lbl.Remove();
                if (!fallsInConst)
                {
                    foreach (var st in setup) st.Remove();
                    s1.Remove();
                    sCurrent?.Remove();
                    ret.Remove();
                }
                continue;
            }
            if (rhs is not IdentifierExpression stateVar)
                continue;
            var pairs = new List<(Statement Assign, GotoStatement Goto, int StateVal)>(gotos.Count);
            var ok = true;
            foreach (var g in gotos)
            {
                if (FindPrecedingConstAssign(g, stateVar.Identifier, out var assign, out var kv) && kv >= 0)
                {
                    pairs.Add((assign, g, kv));
                }
                else
                {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            var fallsIn = DispatchLayout.CanFallThrough(lbl.PrevSibling as Statement);
            foreach (var (assign, g, kv) in pairs)
            {
                foreach (var st in setup) InsertBeforeStmt(g, st.Clone());
                var stateAssign = new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression(StateMachineInfo.StateField),
                    new PrimitiveExpression(kv)));
                ClearOrRemoveAssign(assign);
                InsertBeforeStmt(g, stateAssign);
                if (sCurrent is not null) InsertBeforeStmt(g, sCurrent.Clone());
                g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(true)));
            }
            lbl.Remove();
            if (!fallsIn)
            {
                foreach (var st in setup) st.Remove();
                s1.Remove();
                sCurrent?.Remove();
                ret.Remove();
            }
        }
        ExpandWhileLoopStateReturns(body);
        ExpandIfElseStateReturns(body);
    }

    private static void InsertBeforeStmt(Statement target, Statement inserted)
    {
        if (target.Parent is SwitchSection sec)
            sec.Statements.InsertBefore(target, inserted);
        else
            ((BlockStatement)target.Parent!).Statements.InsertBefore(target, inserted);
    }

    private static void InlineSharedStateTrampolinesBeforeReturn(BlockStatement body, LabelStatement retLbl, string resultName)
    {
        var trampolineExits = OwnNodes<GotoStatement>(body).Where(g => g.Label == retLbl.Label).Cast<Statement>().ToList();
        if (DispatchLayout.CanFallThrough(retLbl.PrevSibling as Statement)
            && retLbl.GetPrevSibling(n => n is Statement) is Statement fallTail)
        {
            trampolineExits.Add(fallTail);
        }

        foreach (var g in trampolineExits)
        {
            if (g.Parent is null) continue;
            var isFallthrough = g is not GotoStatement;
            var s1 = isFallthrough ? g as ExpressionStatement : g.PrevSibling as ExpressionStatement;
            if (s1 is null
                || !IsFieldStore(s1, StateMachineInfo.StateField, out var rhs)
                || rhs is not IdentifierExpression stateVar
                || s1.PrevSibling is not LabelStatement midLbl
                || DispatchLayout.CanFallThrough(midLbl.PrevSibling as Statement))
                continue;

            // Push trailing `goto midLbl;` into trailing `if/else` arms when both arms set the result.
            foreach (var mg in OwnNodes<GotoStatement>(body).Where(x => x.Label == midLbl.Label).ToList())
            {
                if (mg.PrevSibling is IfElseStatement { FalseStatement: not null, TrueStatement: BlockStatement tb, FalseStatement: BlockStatement fb } ifs
                    && DispatchLayout.CanFallThrough(tb) && DispatchLayout.CanFallThrough(fb))
                {
                    tb.Statements.Add(mg.Clone());
                    fb.Statements.Add(mg.Clone());
                    mg.Remove();
                }
            }

            var midGotos = OwnNodes<GotoStatement>(body).Where(x => x.Label == midLbl.Label).ToList();
            if (midGotos.Count == 0) continue;
            var items = new List<(GotoStatement Goto, Statement ResultAssign, int ResultVal, Statement? StateAssign, int? StateVal)>(midGotos.Count);
            var ok = true;
            foreach (var mg in midGotos)
            {
                if (!FindPrecedingConstAssign(mg, resultName, out var rAssign, out var rv))
                {
                    ok = false;
                    break;
                }
                if (FindPrecedingConstAssign(mg, stateVar.Identifier, out var sAssign, out var sv))
                    items.Add((mg, rAssign, rv, sAssign, sv));
                else
                    items.Add((mg, rAssign, rv, null, null));
            }
            if (!ok) continue;

            foreach (var (mg, rAssign, rv, sAssign, sv) in items)
            {
                if (mg.Parent is null) continue;
                var stateExpr = sv is { } k
                    ? (Expression)new PrimitiveExpression(k)
                    : new IdentifierExpression(stateVar.Identifier);
                var stateStore = new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression(StateMachineInfo.StateField), stateExpr));
                if (sAssign is not null) ClearOrRemoveAssign(sAssign);
                ClearOrRemoveAssign(rAssign);
                InsertBeforeStmt(mg, stateStore);
                mg.ReplaceWith(new ReturnStatement(new PrimitiveExpression(rv != 0)));
            }
            midLbl.Remove();
            s1.Remove();
            if (!isFallthrough)
                g.Remove();
        }
    }

    private static void ExpandWhileLoopStateReturns(BlockStatement body)
    {
        foreach (var ret in OwnNodes<ReturnStatement>(body).Where(r => r.Expression is PrimitiveExpression { Value: true }).ToList())
        {
            if (ret.Parent is null || ret.PrevSibling is not ExpressionStatement s1) continue;
            if (!IsFieldStore(s1, StateMachineInfo.StateField, out var rhs)) continue;
            if (s1.PrevSibling is not WhileStatement { Condition: PrimitiveExpression { Value: true }, EmbeddedStatement: BlockStatement wb })
                continue;
            var breaks = OwnNodes<BreakStatement>(wb)
                .Where(b => b.Ancestors.First(a => a is WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement) == wb.Parent)
                .ToList();
            if (breaks.Count == 0) continue;

            if (rhs is PrimitiveExpression { Value: int directK } && directK >= 0)
            {
                foreach (var b in breaks)
                {
                    if (b.Parent is not BlockStatement bb) continue;
                    bb.Statements.InsertBefore(b, new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression(StateMachineInfo.StateField), new PrimitiveExpression(directK))));
                    b.ReplaceWith(new ReturnStatement(new PrimitiveExpression(true)));
                }
                s1.Remove();
                ret.Remove();
            }
            else if (rhs is IdentifierExpression stateVar)
            {
                var resolved = new List<(BreakStatement Brk, Statement Assign, int K)>(breaks.Count);
                var ok = true;
                foreach (var b in breaks)
                {
                    if (FindPrecedingConstAssign(b, stateVar.Identifier, out var assign, out var kv) && kv >= 0)
                        resolved.Add((b, assign, kv));
                    else { ok = false; break; }
                }
                if (!ok) continue;
                foreach (var (b, assign, kv) in resolved)
                {
                    if (b.Parent is not BlockStatement bb) continue;
                    ClearOrRemoveAssign(assign);
                    bb.Statements.InsertBefore(b, new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression(StateMachineInfo.StateField), new PrimitiveExpression(kv))));
                    b.ReplaceWith(new ReturnStatement(new PrimitiveExpression(true)));
                }
                s1.Remove();
                ret.Remove();
            }
        }
    }

    private static void ExpandIfElseStateReturns(BlockStatement body)
    {
        foreach (var ret in OwnNodes<ReturnStatement>(body).Where(r => r.Expression is PrimitiveExpression { Value: true }).ToList())
        {
            if (ret.Parent is null || ret.PrevSibling is not ExpressionStatement s1) continue;
            if (!IsFieldStore(s1, StateMachineInfo.StateField, out var rhs)) continue;
            if (s1.PrevSibling is not IfElseStatement { FalseStatement: not null } ifs) continue;

            var leaves = new List<BlockStatement>();
            if (!CollectFallthroughBlocks(ifs, leaves) || leaves.Count == 0) continue;

            if (rhs is PrimitiveExpression { Value: int directK } && directK >= 0)
            {
                foreach (var leaf in leaves)
                {
                    leaf.Statements.Add(new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression(StateMachineInfo.StateField), new PrimitiveExpression(directK))));
                    leaf.Statements.Add(new ReturnStatement(new PrimitiveExpression(true)));
                }
                s1.Remove();
                ret.Remove();
            }
            else if (rhs is IdentifierExpression stateVar)
            {
                var resolved = new List<(BlockStatement Leaf, Statement Assign, int K)>(leaves.Count);
                var ok = true;
                foreach (var leaf in leaves)
                {
                    var lastStmt = leaf.Statements.LastOrDefault();
                    if (lastStmt is null) { ok = false; break; }
                    if (TryMatchConstAssignStmt(lastStmt, stateVar.Identifier, out var kv) && kv >= 0)
                    {
                        resolved.Add((leaf, lastStmt, kv));
                    }
                    else if (FindPrecedingConstAssign(lastStmt, stateVar.Identifier, out var assign, out kv) && kv >= 0
                        && !lastStmt.DescendantsAndSelf.OfType<IdentifierExpression>().Any(id => id.Identifier == stateVar.Identifier))
                    {
                        resolved.Add((leaf, assign, kv));
                    }
                    else
                    {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                foreach (var (leaf, assign, kv) in resolved)
                {
                    ClearOrRemoveAssign(assign);
                    leaf.Statements.Add(new ExpressionStatement(new AssignmentExpression(
                        new IdentifierExpression(StateMachineInfo.StateField), new PrimitiveExpression(kv))));
                    leaf.Statements.Add(new ReturnStatement(new PrimitiveExpression(true)));
                }
                s1.Remove();
                ret.Remove();
            }
        }

        static bool TryMatchConstAssignStmt(Statement stmt, string varName, out int value)
        {
            value = 0;
            if (stmt is ExpressionStatement
                {
                    Expression: AssignmentExpression
                    {
                        Operator: AssignmentOperatorType.Assign,
                        Left: IdentifierExpression lid,
                        Right: PrimitiveExpression { Value: int kv }
                    }
                } && lid.Identifier == varName)
            {
                value = kv;
                return true;
            }
            return false;
        }

        static bool CollectFallthroughBlocks(Statement stmt, List<BlockStatement> leaves)
        {
            switch (stmt)
            {
                case IfElseStatement ifs:
                    if (ifs.FalseStatement is null) return false;
                    return CollectFallthroughBlocks(ifs.TrueStatement, leaves)
                        && CollectFallthroughBlocks(ifs.FalseStatement, leaves);
                case BlockStatement b:
                    if (!DispatchLayout.CanFallThrough(b.Statements.LastOrDefault()))
                        return true;
                    if (b.Statements.LastOrDefault() is IfElseStatement innerIf && innerIf.FalseStatement is not null)
                        return CollectFallthroughBlocks(innerIf, leaves);
                    leaves.Add(b);
                    return true;
                default:
                    return false;
            }
        }
    }

    private static void InlineSharedReturns(BlockStatement body)
    {
        foreach (var lbl in OwnNodes<LabelStatement>(body).ToList())
        {
            if (lbl.NextSibling is not ReturnStatement { Expression: PrimitiveExpression { Value: bool } } ret) continue;
            var gotos = OwnNodes<GotoStatement>(body).Where(g => g.Label == lbl.Label).ToList();
            if (gotos.Count == 0) continue;
            var fallsIn = DispatchLayout.CanFallThrough(lbl.PrevSibling as Statement);
            foreach (var g in gotos) g.ReplaceWith(ret.Clone());
            lbl.Remove();
            if (!fallsIn) ret.Remove();
        }
        foreach (var ret in OwnNodes<ReturnStatement>(body).Where(r => r.Expression is PrimitiveExpression { Value: true }).ToList())
        {
            if (ret.PrevSibling is IfElseStatement { FalseStatement: not null } ifs
                && DispatchLayout.CanFallThrough(ifs.TrueStatement) && DispatchLayout.CanFallThrough(ifs.FalseStatement)
                && ifs.TrueStatement is BlockStatement tb && ifs.FalseStatement is BlockStatement fb)
            {
                tb.Statements.Add(ret.Clone());
                fb.Statements.Add(ret.Clone());
                ret.Remove();
            }
            else if (ret.PrevSibling is WhileStatement { Condition: PrimitiveExpression { Value: true }, EmbeddedStatement: BlockStatement wb })
            {
                var breaks = OwnNodes<BreakStatement>(wb).Where(b => b.Ancestors.First(a => a is WhileStatement or DoWhileStatement or ForStatement or ForeachStatement or SwitchStatement) == wb.Parent).ToList();
                if (breaks.Count > 0) { foreach (var b in breaks) b.ReplaceWith(ret.Clone()); ret.Remove(); }
            }
        }
        foreach (var s in OwnNodes<ExpressionStatement>(body).Where(s => IsFieldStore(s, StateMachineInfo.CurrentField, out _)).ToList())
        {
            if (s.NextSibling is not IfElseStatement ifs) continue;
            IsFieldStore(s, StateMachineInfo.CurrentField, out var currentExpr);
            var safeMove = currentExpr is PrimitiveExpression or NullReferenceExpression
                || ConditionTools.IsPure(ifs.Condition);
            if (!safeMove) continue;
            var pushedAll = true;
            foreach (var b in new[] { ifs.TrueStatement as BlockStatement, ifs.FalseStatement as BlockStatement })
            {
                if (b is null) { pushedAll = false; continue; }
                if (b.Statements.Count > 0
                    && OwnNodes<ReturnStatement>(b).Any(r => r.Expression is PrimitiveExpression { Value: true }))
                {
                    if (!OwnNodes<ExpressionStatement>(b).Any(x => IsFieldStore(x, StateMachineInfo.CurrentField, out _)))
                        b.Statements.InsertBefore(b.Statements.First(), s.Clone());
                }
                else if (DispatchLayout.CanFallThrough(b))
                {
                    pushedAll = false;
                }
            }
            if (pushedAll && ifs.FalseStatement is not null && ifs.TrueStatement is BlockStatement && ifs.FalseStatement is BlockStatement)
                s.Remove();
        }
    }

    private static AstNode? RewriteFields(BlockStatement body, StateMachineInfo info, ISet<string> parameters)
    {
        foreach (var node in body.Descendants.Where(n => n is IdentifierExpression or MemberReferenceExpression { Target: ThisReferenceExpression }).ToList())
        {
            var name = node is IdentifierExpression id ? id.Identifier : ((MemberReferenceExpression)node).MemberName;
            if (name == StateMachineInfo.ThisField)
            {
                // A captured receiver stored in a nested iterator can give a temporary the same
                // name as the outer state machine's receiver field. Its binding is still a local.
                if (node is IdentifierExpression && node.Annotation<ILVariableResolveResult>() is not null) continue;
                node.ReplaceWith(new ThisReferenceExpression());
            }
            else if (info.HoistedLocals.TryGetValue(name, out var local)) node.ReplaceWith(new IdentifierExpression(local.Name));
            else if (name.StartsWith("<>3__", StringComparison.Ordinal) && parameters.Contains(name[5..])) node.ReplaceWith(new IdentifierExpression(name[5..]));
            else if (node is MemberReferenceExpression && parameters.Contains(name)) node.ReplaceWith(new IdentifierExpression(name));
            else if (StateMachineInfo.IsPlumbing(name)) return node;
        }
        return null;
    }

    private static long? StateStore(Statement s) =>
        IsFieldStore(s, StateMachineInfo.StateField, out var v) && v is PrimitiveExpression { Value: int k } && k >= 0 ? k : null;

    private static bool TryResolveStateStore(Statement s, out long state, out Statement? constAssign)
    {
        if (StateStore(s) is { } direct)
        {
            state = direct;
            constAssign = null;
            return true;
        }
        if (IsFieldStore(s, StateMachineInfo.StateField, out var rhs)
            && rhs is IdentifierExpression stateVar
            && FindPrecedingConstAssign(s, stateVar.Identifier, out constAssign, out var kv)
            && kv >= 0)
        {
            state = kv;
            return true;
        }
        state = 0;
        constAssign = null;
        return false;
    }

    /// <summary>
    /// True when a raw native statement stores through the <c>&lt;&gt;2__current</c> slot
    /// (byte offset 0x18 of the state-machine <c>this</c>). The lifter emits the store as an
    /// opaque <c>Stmt("mov [...], reg")</c> payload; recognition keys on the parsed numeric
    /// displacement, never on substring-matching rendered C# text.
    /// </summary>
    internal static bool StoresToCurrentField(string asmText)
    {
        const int currentFieldOffset = 0x18;
        foreach (var (start, length) in MemoryOperands(asmText))
        {
            var operand = asmText.AsSpan(start, length);
            var plus = operand.IndexOf('+');
            if (plus < 0) continue;
            var digits = operand[(plus + 1)..].TrimEnd(']');
            if (digits.Length == 0) continue;
            var hex = digits.EndsWith("h", StringComparison.OrdinalIgnoreCase);
            var text = hex ? digits[..^1] : digits;
            var parsed = hex
                ? int.TryParse(text, System.Globalization.NumberStyles.HexNumber, null, out var hv) && hv == currentFieldOffset
                : int.TryParse(text, out var dv) && dv == currentFieldOffset;
            if (parsed) return true;
        }
        return false;

        static IEnumerable<(int Start, int Length)> MemoryOperands(string text)
        {
            for (var i = 0; i < text.Length; i++)
            {
                if (text[i] != '[') continue;
                var end = text.IndexOf(']', i);
                if (end < 0) yield break;
                yield return (i, end - i + 1);
                i = end;
            }
        }
    }

    /// <summary>
    /// Recognizes LLVM-merged returns such as <c>int num = __1__state; ... return num == 0;</c>:
    /// if a resume-state store (<c>__1__state = K</c>, <c>K &gt; 0</c>) precedes the return in its block, it is a
    /// <c>yield return</c>; otherwise, if an enclosing <c>if (num != 0)</c> (or <c>else</c> of <c>if (num == 0)</c>)
    /// proves <c>num != 0</c>, it is a <c>yield break</c>.
    /// </summary>
    private static bool TryClassifyStateReturn(ReturnStatement ret, BlockStatement body, out bool isYieldReturn)
    {
        isYieldReturn = false;
        if (ret.Expression is not BinaryOperatorExpression bin) return false;
        var op = bin.Operator;
        if (op is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality)) return false;

        string? stateVar = (bin.Left, bin.Right) switch
        {
            (IdentifierExpression id, PrimitiveExpression { Value: 0 }) => id.Identifier,
            (PrimitiveExpression { Value: 0 }, IdentifierExpression id) => id.Identifier,
            _ => null,
        };
        if (stateVar is null) return false;

        var initializedFromState = false;
        foreach (var decl in OwnNodes<VariableDeclarationStatement>(body))
        {
            foreach (var v in decl.Variables)
            {
                if (v.Name != stateVar) continue;
                if (v.Initializer is IdentifierExpression { Identifier: StateMachineInfo.StateField }
                    or MemberReferenceExpression { Target: ThisReferenceExpression, MemberName: StateMachineInfo.StateField })
                {
                    initializedFromState = true;
                    break;
                }
            }
            if (initializedFromState) break;
        }
        if (!initializedFromState) return false;

        if (ret.Parent is BlockStatement block)
        {
            var siblings = block.Statements.ToList();
            var at = siblings.IndexOf(ret);
            for (var si = at - 1; si >= 0; si--)
            {
                if (TryResolveStateStore(siblings[si], out var state, out _) && state > 0)
                {
                    isYieldReturn = op == BinaryOperatorType.Equality;
                    return true;
                }
            }
        }

        // Check enclosing if-condition proving stateVar != 0 (or == 0).
        for (AstNode? cur = ret.Parent; cur is not null && cur != body; cur = cur.Parent)
        {
            if (cur.Parent is IfElseStatement ifs && ifs.Condition is BinaryOperatorExpression cond)
            {
                var condMatchesVar = (cond.Left is IdentifierExpression cl && cl.Identifier == stateVar && cond.Right is PrimitiveExpression { Value: 0 })
                    || (cond.Right is IdentifierExpression cr && cr.Identifier == stateVar && cond.Left is PrimitiveExpression { Value: 0 });
                if (!condMatchesVar) continue;
                var inTrue = cur == ifs.TrueStatement;
                var varIsZero = cond.Operator == BinaryOperatorType.Equality ? inTrue : !inTrue;
                isYieldReturn = op == BinaryOperatorType.Equality ? varIsZero : !varIsZero;
                return true;
            }
        }
        return false;
    }

    private static bool IsFieldStore(Statement s, string field, out Expression? value)
    {
        value = null;
        if (s is not ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign } a }) return false;
        var target = a.Left switch
        {
            IdentifierExpression id => id.Identifier,
            MemberReferenceExpression { Target: ThisReferenceExpression } m => m.MemberName,
            _ => null,
        };
        if (target != field) return false;
        value = a.Right;
        return true;
    }

    /// <summary>All non-negative states the iterator suspends in.</summary>
    public static IReadOnlyCollection<long> ResumeStates(BlockStatement moveNext) =>
        [.. OwnNodes<ExpressionStatement>(moveNext)
            .Select(s => TryResolveStateStore(s, out var state, out _) ? (long?)state : null)
            .OfType<long>()
            .Distinct()];

    // The delegate bodies are moved with MoveNext, but their labels and returns belong to the delegate.
    private static IEnumerable<T> OwnNodes<T>(BlockStatement body) where T : AstNode =>
        body.Descendants.OfType<T>().Where(node => !node.Ancestors.TakeWhile(a => a != body)
            .Any(a => a is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement));
}
