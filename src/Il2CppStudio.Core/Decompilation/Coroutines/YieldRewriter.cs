using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;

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
            if (ret.Expression is not PrimitiveExpression { Value: true } || ret.Parent is not BlockStatement block)
            {
                failure = $"MoveNext has a return that cannot be paired with a yield ({ret.Expression.GetType().Name})";
                return false;
            }
            var siblings = block.Statements.ToList();
            var at = siblings.IndexOf(ret);
            var stateIdx = siblings.FindLastIndex(at, s => StateStore(s) is not null);
            var currentIdx = stateIdx < 0 ? -1 : siblings.FindLastIndex(stateIdx, s => IsFieldStore(s, StateMachineInfo.CurrentField, out _));
            if (stateIdx < 0 || currentIdx < 0)
            {
                failure = stateIdx < 0
                    ? "return true has no preceding resume-state store in its block"
                    : "return true has no preceding current-value store in its block";
                return false;
            }
            var state = StateStore(siblings[stateIdx])!.Value;
            if (!labels.TryGetValue(state, out var label))
            {
                failure = $"yield has no dispatch target for resume state {state}";
                return false;
            }

            IsFieldStore(siblings[currentIdx], StateMachineInfo.CurrentField, out var value);
            var intervening = siblings.Skip(currentIdx + 1).Take(stateIdx - currentIdx - 1).Any();
            Expression yielded;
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
            siblings[stateIdx].Remove();
            ret.ReplaceWith(new YieldReturnStatement { Expression = yielded });
            block.Statements.InsertAfter(block.Statements.OfType<YieldReturnStatement>().Last(), new GotoStatement(label));
        }
        foreach (var s in OwnNodes<ExpressionStatement>(body).Where(s => StateStore(s) is not null || IsFieldStore(s, StateMachineInfo.StateField, out _)).ToList())
            s.Remove();
        var unresolvedField = RewriteFields(body, info, parameters);
        if (unresolvedField is null) return true;
        failure = $"iterator body still reads the state-machine field {unresolvedField}";
        return false;
    }

    public static void NormalizeBoolResultReturn(BlockStatement body)
    {
        foreach (var finalRet in OwnNodes<ReturnStatement>(body).Where(r => r.Expression is BinaryOperatorExpression { Operator: BinaryOperatorType.InEquality, Right: PrimitiveExpression { Value: 0 } }).ToList())
        {
            var bin = (BinaryOperatorExpression)finalRet.Expression;
            var resId = (bin.Left is CastExpression c ? c.Expression : bin.Left) as IdentifierExpression;
            if (resId is null) continue;
            var name = resId.Identifier;
            if (finalRet.PrevSibling is LabelStatement retLbl)
            {
                foreach (var g in OwnNodes<GotoStatement>(body).Where(g => g.Label == retLbl.Label).ToList())
                {
                    if (g.PrevSibling is ExpressionStatement { Expression: AssignmentExpression { Left: IdentifierExpression l1, Right: PrimitiveExpression { Value: int gv } } } s1 && l1.Identifier == name)
                    {
                        s1.Remove();
                        g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(gv != 0)));
                    }
                    else if (g.PrevSibling is IfElseStatement { TrueStatement: BlockStatement gtb, FalseStatement: BlockStatement gfb })
                    {
                        foreach (var b in new[] { gtb, gfb })
                        {
                            var lastWrite = b.Statements.OfType<ExpressionStatement>().LastOrDefault(s => s.Expression is AssignmentExpression { Left: IdentifierExpression l, Right: PrimitiveExpression { Value: int } } && l.Identifier == name);
                            if (lastWrite?.Expression is AssignmentExpression { Right: PrimitiveExpression { Value: int v } })
                            {
                                if (DispatchLayout.CanFallThrough(b)) b.Statements.Add(new ReturnStatement(new PrimitiveExpression(v != 0)));
                                lastWrite.Remove();
                            }
                        }
                        g.Remove();
                    }
                    else g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(false)));
                }
                retLbl.Remove();
            }
            if (finalRet.PrevSibling is IfElseStatement { TrueStatement: BlockStatement tb, FalseStatement: BlockStatement fb })
            {
                foreach (var b in new[] { tb, fb })
                {
                    var lastWrite = b.Statements.OfType<ExpressionStatement>().LastOrDefault(s => s.Expression is AssignmentExpression { Left: IdentifierExpression l, Right: PrimitiveExpression { Value: int } } && l.Identifier == name);
                    if (lastWrite?.Expression is AssignmentExpression { Right: PrimitiveExpression { Value: int v } })
                    {
                        if (DispatchLayout.CanFallThrough(b)) b.Statements.Add(new ReturnStatement(new PrimitiveExpression(v != 0)));
                        lastWrite.Remove();
                    }
                }
            }
            foreach (var s in OwnNodes<ExpressionStatement>(body).Where(s => s.Expression is AssignmentExpression { Left: IdentifierExpression l } && l.Identifier == name).ToList()) s.Remove();
            foreach (var d in OwnNodes<VariableDeclarationStatement>(body).Where(d => d.Variables.Count == 1 && d.Variables.Single().Name == name).ToList()) d.Remove();
            finalRet.Remove();
        }
    }

    public static void InlineSharedStateReturns(BlockStatement body)
    {
        foreach (var lbl in OwnNodes<LabelStatement>(body).ToList())
        {
            if (lbl.NextSibling is not ExpressionStatement s1
                || !IsFieldStore(s1, StateMachineInfo.StateField, out var rhs)
                || rhs is not IdentifierExpression stateVar
                || s1.NextSibling is not ReturnStatement { Expression: PrimitiveExpression { Value: true } } ret)
                continue;
            var gotos = OwnNodes<GotoStatement>(body).Where(g => g.Label == lbl.Label).ToList();
            if (gotos.Count == 0) continue;
            var pairs = new List<(ExpressionStatement Assign, GotoStatement Goto, int StateVal)>(gotos.Count);
            var ok = true;
            foreach (var g in gotos)
            {
                if (g.PrevSibling is ExpressionStatement { Expression: AssignmentExpression { Operator: AssignmentOperatorType.Assign, Left: IdentifierExpression lid, Right: PrimitiveExpression { Value: int kv } } } assign
                    && lid.Identifier == stateVar.Identifier && kv >= 0)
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
                var stateAssign = new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression(StateMachineInfo.StateField),
                    new PrimitiveExpression(kv)));
                assign.ReplaceWith(stateAssign);
                g.ReplaceWith(new ReturnStatement(new PrimitiveExpression(true)));
            }
            if (!fallsIn)
            {
                lbl.Remove();
                s1.Remove();
                ret.Remove();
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
        foreach (var s in OwnNodes<ExpressionStatement>(body).Where(s => IsFieldStore(s, StateMachineInfo.CurrentField, out _)).ToList())
        {
            if (s.NextSibling is not IfElseStatement ifs) continue;
            foreach (var b in new[] { ifs.TrueStatement as BlockStatement, ifs.FalseStatement as BlockStatement })
            {
                if (b is not null
                    && b.Statements.Count > 0
                    && OwnNodes<ReturnStatement>(b).Any(r => r.Expression is PrimitiveExpression { Value: true })
                    && !OwnNodes<ExpressionStatement>(b).Any(x => IsFieldStore(x, StateMachineInfo.CurrentField, out _)))
                    b.Statements.InsertBefore(b.Statements.First(), s.Clone());
            }
        }
        foreach (var ret in OwnNodes<ReturnStatement>(body).Where(r => r.Expression is PrimitiveExpression { Value: true }).ToList())
        {
            if (ret.PrevSibling is IfElseStatement { FalseStatement.IsNull: false } ifs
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
    }

    private static string? RewriteFields(BlockStatement body, StateMachineInfo info, ISet<string> parameters)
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
            else if (StateMachineInfo.IsPlumbing(name)) return name;
        }
        return null;
    }

    private static long? StateStore(Statement s) =>
        IsFieldStore(s, StateMachineInfo.StateField, out var v) && v is PrimitiveExpression { Value: int k } && k >= 0 ? k : null;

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
        [.. moveNext.Descendants.OfType<ExpressionStatement>().Select(StateStore).OfType<long>().Distinct()];

    // The delegate bodies are moved with MoveNext, but their labels and returns belong to the delegate.
    private static IEnumerable<T> OwnNodes<T>(BlockStatement body) where T : AstNode =>
        body.Descendants.OfType<T>().Where(node => !node.Ancestors.TakeWhile(a => a != body)
            .Any(a => a is LambdaExpression or AnonymousMethodExpression or LocalFunctionDeclarationStatement));
}
