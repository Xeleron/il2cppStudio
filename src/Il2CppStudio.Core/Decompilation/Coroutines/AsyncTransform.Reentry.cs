using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.CSharp.Syntax.PatternMatching;
using ICSharpCode.Decompiler.Semantics;
using static Il2CppStudio.Core.Decompilation.Coroutines.AsyncStateMachineInfo;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

public static partial class AsyncTransform
{
    private sealed partial class AwaitPairing
    {
        private bool ResultSite(InvocationExpression call)
        {
            if (call.Target is not MemberReferenceExpression m) return false;
            if (m.MemberName is "SetResult" or "TrySetResult") return true;
            return NativeSlots(call, out var slots)
                && (MethodToken(slots[2], info.BuilderType) ?? MethodToken(slots[3], info.BuilderType))
                    is "SetResult" or "TrySetResult";
        }

        // A compiler may duplicate the entire continuation into each entry
        // arm. Factor only exact copies. A state has one entry, one normal
        // completion and zero or more later suspend-and-return opportunities.
        // AsyncDispatch and MatchAwait then have to prove every join, state
        // write, spill, reload and GetResult on the factored graph as usual.
        private string? NormalizeReentry()
        {
            var count = body.Descendants.OfType<InvocationExpression>().Count(ResultSite);
            if (count <= 1) return null;
            var region = body.Statements.OfType<TryCatchStatement>().FirstOrDefault()?.TryBlock ?? body;
            var statements = region.Statements.SkipWhile(s => s is VariableDeclarationStatement).ToList();
            TrimReturn(statements);
            var arms = new Dictionary<int, List<Statement>>();
            Expression selector;
            if (statements is [SwitchStatement sw])
            {
                selector = sw.Expression;
                foreach (var section in sw.SwitchSections)
                {
                    if (section.CaseLabels.ToArray() is not [var label]) return "result-path:shared-case";
                    var path = section.Statements.ToList();
                    if (path is [BlockStatement nested]) path = nested.Statements.ToList();
                    if (path.LastOrDefault() is BreakStatement) path.RemoveAt(path.Count - 1);
                    else if (!TrimReturn(path)) return "result-path:fallthrough";
                    var key = label.Expression is null ? -1 : info.StateNumber(label.Expression);
                    if (key is null || label.Expression is not null && key < 0) return "result-path:state";
                    if (!arms.TryAdd(key.Value, path)) return "result-path:duplicate-state";
                }
            }
            else if (statements.FirstOrDefault() is IfElseStatement { Condition: BinaryOperatorExpression
                { Operator: BinaryOperatorType.Equality or BinaryOperatorType.InEquality, Left: not null, Right: not null } test,
                TrueStatement: BlockStatement yes } branch)
            {
                var leftConstant = info.StateNumber(test.Left) == 0;
                selector = leftConstant ? test.Right : test.Left;
                if (info.StateNumber(leftConstant ? test.Left : test.Right) != 0) return "result-path:state";
                var first = yes.Statements.ToList();
                var exits = TrimReturn(first);
                List<Statement> second;
                if (branch.FalseStatement is BlockStatement no && statements.Count == 1)
                {
                    second = no.Statements.ToList();
                    TrimReturn(second);
                }
                else if (branch.FalseStatement is null && exits) second = statements.Skip(1).ToList();
                else return "result-path:fallthrough";
                var equal = test.Operator == BinaryOperatorType.Equality;
                arms[0] = equal ? first : second;
                arms[-1] = equal ? second : first;
            }
            else return "result-path:dispatch";

            if (!arms.TryGetValue(-1, out var fresh) || arms.Count < 2 || arms.Keys.Max() != arms.Count - 2)
                return "result-path:coverage";
            foreach (var arm in arms.Values)
            {
                var sites = arm.SelectMany(s => s.Descendants.OfType<InvocationExpression>()).Where(ResultSite).ToArray();
                if (sites.Length > 1) return "result-path:multiple-in-state";
                if (sites is not [var call] || call.Parent != arm.LastOrDefault()) return "result-path:terminal";
            }
            if (count != arms.Count) return "result-path:outside";
            var dispatch = new SwitchStatement { Expression = selector.Clone() };
            var joins = new Dictionary<Statement, string>();
            var previous = -1;
            for (var state = 0; state < arms.Count - 1; ++state)
            {
                var resume = arms[state];
                // Exactly three resume steps precede the common GetResult.
                var join = fresh.Count - (resume.Count - 3);
                if (resume.Count < 6 || join < 2 || join <= previous) return "result-path:order";
                for (var i = join; i < fresh.Count; i++)
                    if (!Identical(fresh[i], resume[3 + i - join])) return "result-path:divergent";
                var name = "resumeResult" + state;
                if (body.Descendants.OfType<LabelStatement>().Any(l => l.Label == name)
                    || body.Descendants.OfType<GotoStatement>().Any(g => g.Label == name)) return "result-path:label";
                previous = join;
                joins.Add(fresh[join], name);
                var target = new SwitchSection { CaseLabels = { new CaseLabel(new PrimitiveExpression(state)) } };
                foreach (var step in resume.Take(3)) target.Statements.Add(step.Detach());
                target.Statements.Add(new GotoStatement(name));
                dispatch.SwitchSections.Add(target);
            }
            if (region.Statements.Last() is ReturnStatement { Expression: null } exit) exit.Remove();
            foreach (var statement in statements) statement.Remove();
            region.Add(dispatch);
            foreach (var step in fresh)
            {
                if (joins.TryGetValue(step, out var name)) region.Add(new LabelStatement { Label = name });
                region.Add(step.Detach());
            }
            resultShape = "per-state";
            completionVariants.Add("per-state-result");
            return null;
        }

        private static bool Identical(Statement left, Statement right)
        {
            if (!left.IsMatch(right)) return false;
            return left.DescendantsAndSelf.Zip(right.DescendantsAndSelf).All(pair =>
                pair.First.GetType() == pair.Second.GetType()
                && Equals(pair.First.GetSymbol(), pair.Second.GetSymbol())
                && Equals(pair.First.Annotation<ResolveResult>()?.Type, pair.Second.Annotation<ResolveResult>()?.Type)
                && ReferenceEquals(pair.First.Annotation<ILVariableResolveResult>()?.Variable,
                    pair.Second.Annotation<ILVariableResolveResult>()?.Variable));
        }
    }
}
