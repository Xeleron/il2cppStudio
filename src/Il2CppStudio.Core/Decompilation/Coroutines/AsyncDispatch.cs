using ICSharpCode.Decompiler.CSharp.Syntax;

namespace Il2CppStudio.Core.Decompilation.Coroutines;

// Follow the fresh (-1) invocation and each resume invocation separately. The
// fast path is the source order. A resume must join that exact path at its
// GetResult, without executing an earlier await or any intervening user code.
internal sealed class AsyncDispatch(string stateField, string? alias)
{
    internal sealed record Resume(List<Statement> Steps, Statement Join);
    internal List<Statement> Fresh { get; } = [];
    internal List<Resume> Resumes { get; } = [];

    private readonly Dictionary<Statement, Statement?> next = [];
    private readonly Dictionary<Statement, Dictionary<int, Statement?>> branches = [];
    private readonly Dictionary<string, LabelStatement> labels = new(StringComparer.Ordinal);
    private readonly HashSet<int> states = [];
    private readonly HashSet<Statement> visited = [];
    private readonly HashSet<Statement> fast = [];

    internal string? Read(List<Statement> core)
    {
        if (Link(core, null, out var entry) is { } error) return error;
        if (states.Count == 0) return "dispatch";
        if (states.Max() != states.Count - 1) return "dispatch:nonsequential";
        if (Trace(entry, -1, Fresh, out _) is { } failure) return failure;
        for (var state = 0; state < states.Count; state++)
        {
            var steps = new List<Statement>();
            if (Trace(entry, state, steps, out var join) is { } problem) return problem;
            if (join is null) return "dispatch:stuck-state";
            Resumes.Add(new Resume(steps, join));
        }
        return visited.Count == next.Count ? null : "dispatch:unreachable";
    }

    private string? Trace(Statement? step, int state, List<Statement> steps, out Statement? join)
    {
        join = null;
        var path = new HashSet<Statement>();
        while (step is not null)
        {
            if (!path.Add(step)) return "dispatch:loop-carried";
            var first = visited.Add(step);
            if (branches.TryGetValue(step, out var arms))
            {
                // Dispatch is exclusively a prefix. In particular a later test
                // cannot assume the alias was refreshed by a state-field reset.
                if (steps.Count != 0) return "dispatch:nonsequential";
                step = arms.TryGetValue(state, out var target) ? target : next[step];
            }
            else if (step is GotoStatement jump)
            {
                if (string.IsNullOrEmpty(jump.Label) || !labels.TryGetValue(jump.Label, out var label)) return "dispatch:stuck-state";
                step = label;
            }
            else if (step is LabelStatement) step = next[step];
            else
            {
                if (state == -1) fast.Add(step);
                else if (fast.Contains(step))
                {
                    join = step;
                    return null;
                }
                else if (!first) return "dispatch:nonsequential";
                steps.Add(step);
                step = next[step];
            }
        }
        return null;
    }

    private bool State(Expression? e) => alias is null ? AsyncTransform.Field(e, stateField)
        : e is IdentifierExpression { TypeArguments.Count: 0 } id && id.Identifier == alias;

    private bool Test(BinaryOperatorExpression condition, out int index)
    {
        index = -1;
        if (condition.Operator is not (BinaryOperatorType.Equality or BinaryOperatorType.InEquality)) return false;
        var constant = State(condition.Left) ? condition.Right : State(condition.Right) ? condition.Left : null;
        if (constant is not PrimitiveExpression { Value: int value } || value < 0) return false;
        index = value;
        return true;
    }

    // Link only dispatch, fallthrough and explicit jumps. A completion test
    // with its entire slow block stays atomic for the protocol matcher.
    private string? Link(IEnumerable<Statement> statements, Statement? tail, out Statement? entry)
    {
        entry = tail;
        foreach (var s in statements.Reverse())
        {
            if (s is BlockStatement block)
            {
                if (Link(block.Statements, entry, out entry) is { } nested) return nested;
                continue;
            }
            next.Add(s, entry);
            switch (s)
            {
                case LabelStatement label:
                    if (!labels.TryAdd(label.Label, label)) return "dispatch:stuck-state";
                    break;
                case BreakStatement:
                    return "dispatch";
                case WhileStatement or DoWhileStatement or ForStatement or ForeachStatement:
                    return "dispatch:loop-carried";
                case IfElseStatement { Condition: BinaryOperatorExpression b } test when Test(b, out var index):
                    if (!states.Add(index)) return "dispatch:nonsequential";
                    if (Link([test.TrueStatement], entry, out var yes) is { } trueError) return trueError;
                    var no = entry;
                    if (test.FalseStatement is { } other && Link([other], entry, out no) is { } falseError) return falseError;
                    if (b.Operator == BinaryOperatorType.InEquality) (yes, no) = (no, yes);
                    branches[s] = new() { [index] = yes };
                    next[s] = no;
                    break;
                case SwitchStatement sw:
                    if (!State(sw.Expression)) return "dispatch";
                    var arms = branches[s] = [];
                    var hasDefault = false;
                    foreach (var part in sw.SwitchSections)
                    {
                        if (part.CaseLabels.Count != 1 || part.Statements.LastOrDefault() is not (BreakStatement or GotoStatement))
                            return "dispatch";
                        var body = part.Statements.Last() is BreakStatement ? part.Statements.SkipLast(1) : part.Statements;
                        if (Link(body, entry, out var target) is { } armError) return armError;
                        var label = part.CaseLabels.Single();
                        if (label.Expression is null && !hasDefault)
                        {
                            next[s] = target;
                            hasDefault = true;
                        }
                        else if (label.Expression is PrimitiveExpression { Value: int key } && key >= 0 && states.Add(key))
                            arms.Add(key, target);
                        else return "dispatch:nonsequential";
                    }
                    break;
            }
            entry = s;
        }
        return null;
    }
}
