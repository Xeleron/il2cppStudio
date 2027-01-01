using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    private sealed class Sequence
    {
        internal readonly Fixture F = new();
        internal readonly SwitchStatement Switch = new() { Expression = Id("state") };
        internal readonly List<BlockStatement> Resumes = [];
        internal readonly List<BlockStatement> Slows = [];
        internal readonly List<Statement> Results = [];
        internal readonly List<ExpressionStatement> Effects = [];
        internal readonly List<InvocationExpression> Acquires = [];
        internal const string Saved = "<saved>5__1";

        internal Sequence(int count = 2, bool mixed = true, string layout = "jumps")
        {
            var f = F;
            f.Machine.Members.Add(Field(Saved, new PrimitiveType("int")));
            f.Outer.Members.Add(new MethodDeclaration
            {
                Name = "Observe", ReturnType = new PrimitiveType("void"), Modifiers = Modifiers.Static,
                Parameters = { new ParameterDeclaration { Name = "value", Type = new PrimitiveType("int") } },
                Body = new BlockStatement(),
            });
            if (mixed)
            {
                var task = Bcl("System.Threading.Tasks.Task");
                var second = Bcl("System.Runtime.CompilerServices.TaskAwaiter");
                f.Machine.Members.Add(Field("<>u__2", second.Clone()));
                f.Move.Statements.InsertBefore(f.Guard, new VariableDeclarationStatement(second, "b"));
                f.Factory.Parameters.Add(new ParameterDeclaration { Name = "tick", Type = task.Clone() });
                f.Machine.Members.Add(Field("tick", task));
                var body = f.Factory.Body!.Statements;
                body.InsertAfter(body.ElementAt(2), Store(Member(Id("m"), "tick"), Id("tick")));
            }
            var core = new BlockStatement();
            if (layout != "nested") core.Add(Switch);
            for (int i = 0; i < count; i++)
            {
                var plain = mixed && i == 1;
                var local = plain ? "b" : "a";
                var field = plain ? "<>u__2" : "<>u__1";
                var type = Bcl("System.Runtime.CompilerServices.TaskAwaiter", !plain);
                var schedule = Call(Id("<>t__builder"), "AwaitUnsafeOnCompleted", ByRef(Id(local)), ByRef(new ThisReferenceExpression()));
                var target = (MemberReferenceExpression)schedule.Target;
                target.TypeArguments.Add(type.Clone());
                target.TypeArguments.Add(new SimpleType(f.Machine.Name));
                var slow = new BlockStatement
                {
                    Store(Id("<>1__state"), new PrimitiveExpression(i)), Store(Id(field), Id(local)),
                    new ExpressionStatement(schedule), new ReturnStatement(),
                };
                Slows.Add(slow);
                var resume = new BlockStatement
                {
                    Store(Id(local), Member(new ThisReferenceExpression(), field)),
                    Store(Id(field), new DefaultValueExpression(type)), Store(Id("<>1__state"), new PrimitiveExpression(-1)),
                };
                Resumes.Add(resume);
                var acquire = Call(Id(plain ? "tick" : "input"), "GetAwaiter");
                Acquires.Add(acquire);
                core.Add(Store(Id(local), acquire));
                core.Add(new IfElseStatement(new UnaryOperatorExpression(UnaryOperatorType.Not, Member(Id(local), "IsCompleted")), slow));
                if (layout == "nested")
                {
                    core = new BlockStatement
                    {
                        new IfElseStatement(new BinaryOperatorExpression(Id("state"), BinaryOperatorType.Equality,
                            new PrimitiveExpression(i)), resume, core),
                    };
                }
                else
                {
                    var arm = new SwitchSection { CaseLabels = { new CaseLabel(new PrimitiveExpression(i)) } };
                    Switch.SwitchSections.Add(arm);
                    if (layout == "jumps")
                    {
                        arm.Statements.Add(new GotoStatement("resume" + i));
                        core.Add(new GotoStatement("read" + i));
                        core.Add(new LabelStatement { Label = "resume" + i });
                        core.Add(resume);
                    }
                    else
                    {
                        arm.Statements.Add(resume);
                        arm.Statements.Add(new GotoStatement("read" + i));
                    }
                    core.Add(new LabelStatement { Label = "read" + i });
                }
                var result = Call(Id(local), "GetResult");
                Statement consume = plain ? new ExpressionStatement(result)
                    : Store(i == 0 ? Member(new ThisReferenceExpression(), Saved) : Id("result"), result);
                Results.Add(consume);
                core.Add(consume);
                var effect = new ExpressionStatement(new InvocationExpression(Id("Observe"), Id(i == 0 || plain ? Saved : "result")));
                Effects.Add(effect);
                core.Add(effect);
            }
            f.Guard.TryBlock = core;
            f.Complete.Arguments.Single().ReplaceWith(Id(Saved));
        }
    }

    [Theory]
    [InlineData(2, true, "jumps")]
    [InlineData(2, false, "nested")]
    [InlineData(3, true, "nested")]
    [InlineData(4, true, "inline")]
    [InlineData(5, false, "jumps")]
    public void SequentialAwaitsJoinAtEachResultAndPreserveEffectOrder(int count, bool mixed, string layout)
    {
        var sequence = new Sequence(count, mixed, layout);
        var f = sequence.F;
        var key = count == 2 ? "async:multi-await:two" : "async:multi-await:three-or-more";
        var prior = Hits(key);
        var before = Render(f.Tree);
        Assert.Equal(0, AsyncTransform.Apply(f.Tree, LanguageVersion.CSharp4));
        Assert.Equal(before, Render(f.Tree));
        Assert.Equal(1, AsyncTransform.Apply(f.Tree, LanguageVersion.CSharp5, (_, reason) => Assert.Fail(reason)));
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
        Assert.Null(f.Machine.Parent);
        var output = Render(f.Tree);
        Assert.DoesNotContain("NativeIntrinsics", output);
        Assert.DoesNotContain("GetResult", output);
        Assert.DoesNotContain("builder", output);
        Assert.DoesNotContain(f.Factory.Body!.Descendants.OfType<Identifier>(), id => id.Name == "state");
        Assert.Contains("return saved;", output);
        var ordered = f.Factory.Body.Statements.Where(s => s is ExpressionStatement).Select(s => s.ToString().Trim()).ToArray();
        Assert.Equal(2 * count, ordered.Length);
        for (var i = 0; i < count; i++)
        {
            var plain = mixed && i == 1;
            Assert.Equal(plain ? "await tick;" : (i == 0 ? "saved" : "result") + " = await input;", ordered[2 * i]);
            Assert.Equal(i == 0 || plain ? "Observe (saved);" : "Observe (result);", ordered[2 * i + 1]);
        }
        CompileFixups.Apply(f.Tree);
        NonAssignableStoreDropper.Apply(f.Tree);
        CompileFixups.ApplyLateCleanups(f.Tree);
        output = Render(f.Tree);
        Assert.DoesNotContain("NativeIntrinsics", output);
        Assert.Equal(count, f.Factory.Body.Descendants.OfType<UnaryOperatorExpression>().Count(u => u.Operator == UnaryOperatorType.Await));
        var gate = CompileGate.Check(new Dictionary<string, string> { ["Recovered.cs"] = output }, langVersion: "5");
        Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(output)));
    }

    [Theory]
    [InlineData("generic")]
    [InlineData("task")]
    [InlineData("void")]
    public void LaterReceiversMayReadHoistedValuesAndEarlierResultsOnlyInTheSameInvocation(string kind)
    {
        var seq = new Sequence(3, mixed: false, layout: "inline");
        var f = seq.F;
        var task = f.Factory.ReturnType.Clone();
        f.Outer.Members.Add(new MethodDeclaration
        {
            Name = "Next", ReturnType = task.Clone(), Modifiers = Modifiers.Static,
            Parameters =
            {
                new ParameterDeclaration { Name = "value", Type = task.Clone() },
                new ParameterDeclaration { Name = "prior", Type = new PrimitiveType("int") },
            },
            Body = new BlockStatement { new ReturnStatement(Id("value")) },
        });
        var factory = f.Factory.Body!.Statements;
        f.Factory.Parameters.Single().Name = "argument";
        ((AssignmentExpression)((ExpressionStatement)factory.ElementAt(2)).Expression).Right = Id("argument");
        ((MemberReferenceExpression)seq.Acquires[1].Target).Target =
            new InvocationExpression(Id("Next"), Id("input"), Id(Sequence.Saved));
        ((MemberReferenceExpression)seq.Acquires[2].Target).Target =
            new InvocationExpression(Id("Next"), Id("input"), Id("result"));
        if (kind != "generic")
        {
            var builder = Bcl("System.Runtime.CompilerServices.Async" + (kind == "void" ? "Void" : "Task") + "MethodBuilder");
            f.Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType = builder;
            f.Factory.Body.Descendants.OfType<TypeReferenceExpression>().Single().Type = builder.Clone();
            f.Factory.ReturnType = kind == "void" ? new PrimitiveType("void") : Bcl("System.Threading.Tasks.Task");
            f.Complete.Arguments.Clear();
        }
        var last = (ReturnStatement)factory.Last();
        if (kind == "void") last.Expression = null;
        else
        {
            factory.InsertBefore(last, new VariableDeclarationStatement(f.Factory.ReturnType.Clone(), "pending", last.Expression!.Detach()));
            last.Expression = Id("pending");
        }
        // Completion also works inside the protected region.
        foreach (var s in f.Move.Statements.SkipWhile(s => s != f.Guard).Skip(1).ToArray())
            f.Guard.TryBlock.Add(s.Detach());
        CheckFactory(f, kind == "void" ? "field" : "task-local");
        var output = Render(f.Tree);
        Assert.Contains("saved = await argument;", output);
        Assert.Contains("result = await Next(argument, saved);", output);
        Assert.Contains("result = await Next(argument, result);", output);
        Assert.Equal(2, f.Factory.Body!.Descendants.OfType<InvocationExpression>().Count(c => c.Target is IdentifierExpression { Identifier: "Next" }));
    }

    private static void CheckDecline(Fixture f, string expected)
    {
        var before = Render(f.Tree);
        var reasons = new List<string>();
        var key = "async:declined:" + expected;
        var prior = Hits(key);
        Assert.Equal(0, AsyncTransform.Apply(f.Tree, (_, reason) => reasons.Add(reason)));
        Assert.Equal(expected, Assert.Single(reasons));
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
        Assert.Equal(before, Render(f.Tree));
    }

    [Theory]
    [InlineData("duplicate", "dispatch:nonsequential")]
    [InlineData("gap", "dispatch:nonsequential")]
    [InlineData("stuck", "dispatch:stuck-state")]
    [InlineData("loop", "dispatch:loop-carried")]
    [InlineData("loop-body", "dispatch:loop-carried")]
    [InlineData("unreachable", "dispatch:unreachable")]
    [InlineData("replay", "dispatch:nonsequential")]
    [InlineData("state", "dispatch:nonsequential")]
    [InlineData("gate", "await-pairing:iscompleted")]
    [InlineData("spill", "await-pairing:getawaiter")]
    [InlineData("restore", "await-pairing:resume")]
    [InlineData("clear", "await-pairing:resume")]
    [InlineData("reset", "await-pairing:resume")]
    [InlineData("slow-effect", "await-pairing:slow-path")]
    [InlineData("resume-effect", "await-pairing:resume")]
    [InlineData("receiver", "await-pairing:builder-receiver")]
    [InlineData("schedule-type", "await-pairing:slow-path")]
    [InlineData("wrong-result", "await-pairing:getresult")]
    [InlineData("repeat", "await-pairing:getresult")]
    [InlineData("wrong-field-type", "await-pairing:getawaiter")]
    [InlineData("awaiter-escape", "await-pairing:awaiter-escapes")]
    [InlineData("field-escape", "await-pairing:awaiter-escapes")]
    [InlineData("extra-builder", "completion:extra-builder-call")]
    [InlineData("stack", "plumbing-residue")]
    [InlineData("uninitialized", "hoisted-read-before-store")]
    [InlineData("alias", "plumbing-residue")]
    [InlineData("intrinsic", "plumbing-residue")]
    [InlineData("intrinsic-unqualified", "plumbing-residue")]
    [InlineData("intrinsic-type", "plumbing-residue")]
    [InlineData("no-catch", "completion:no-setexception")]
    [InlineData("no-result", "completion:no-setresult")]
    public void SequentialProofRejectsIncompletePathsWithoutMutatingTheTree(string mutation, string expected)
    {
        var seq = new Sequence();
        var f = seq.F;
        var core = f.Guard.TryBlock;
        var arm = seq.Switch.SwitchSections.Last();
        var slow = seq.Slows[1];
        var resume = seq.Resumes[1];
        var schedule = slow.Descendants.OfType<MemberReferenceExpression>().Single();
        static AssignmentExpression Write(Statement s) => (AssignmentExpression)((ExpressionStatement)s).Expression;
        static ExpressionStatement Use(string name) => new(new InvocationExpression(Id("Observe"), Id(name)));
        switch (mutation)
        {
            case "duplicate": arm.CaseLabels.Single().Expression = new PrimitiveExpression(0); break;
            case "gap": arm.CaseLabels.Single().Expression = new PrimitiveExpression(2); break;
            case "stuck": ((GotoStatement)arm.Statements.Single()).Label = "missing"; break;
            case "loop": core.Add(new GotoStatement("read0")); break;
            case "loop-body": core.Add(new WhileStatement { Condition = Id("again"), EmbeddedStatement = new BlockStatement() }); break;
            case "unreachable": core.Statements.InsertBefore((Statement)resume.PrevSibling!, Use("lost")); break;
            case "replay": core.Statements.InsertAfter(resume, new GotoStatement("read0")); break;
            case "state": Write(slow.Statements.First()).Right = new PrimitiveExpression(0); break;
            case "gate": ((IfElseStatement)slow.Parent!).Condition = Id("ready"); break;
            case "spill": Write(slow.Statements.ElementAt(1)).Left = Id("<>u__1"); break;
            case "restore": Write(resume.Statements.First()).Right = Id("<>u__1"); break;
            case "clear": Write(resume.Statements.ElementAt(1)).Left = Id("<>u__1"); break;
            case "reset": Write(resume.Statements.Last()).Right = new PrimitiveExpression(1); break;
            case "slow-effect": slow.Add(Use("effect")); break;
            case "resume-effect": resume.Add(Use("effect")); break;
            case "receiver": schedule.Target = Id("other"); break;
            case "schedule-type": schedule.TypeArguments.First().ReplaceWith(Bcl("System.Runtime.CompilerServices.TaskAwaiter", true)); break;
            case "wrong-result": ((MemberReferenceExpression)((InvocationExpression)((ExpressionStatement)seq.Results[1]).Expression).Target).Target = Id("a"); break;
            case "repeat": core.Add(new ExpressionStatement(Call(Id("b"), "GetResult"))); break;
            case "wrong-field-type": f.Machine.Members.OfType<FieldDeclaration>().Single(d => d.Variables.Single().Name == "<>u__2")
                    .ReturnType = Bcl("Other.TaskAwaiter"); break;
            case "awaiter-escape": core.Add(Use("b")); break;
            case "field-escape": core.Add(Use("<>u__2")); break;
            case "extra-builder": core.Add(Use("<>t__builder")); break;
            case "stack": core.Statements.InsertAfter(seq.Results[0], Store(Id("result"), Id(Sequence.Saved)));
                core.Add(Use("result")); break;
            case "uninitialized": core.Statements.InsertAfter(seq.Switch, Use(Sequence.Saved)); break;
            case "alias": core.Add(Use("state")); break;
            case "intrinsic": seq.Effects[0].Expression = new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"), new PrimitiveExpression("lost")); break;
            case "intrinsic-unqualified": seq.Effects[1].Expression = new InvocationExpression(Id("AsRef"), Id("input")); break;
            case "intrinsic-type":
                f.Machine.Members.Add(Field("<residue>5__2", new SimpleType("NativeIntrinsics")));
                core.Add(Store(Id("<residue>5__2"), new NullReferenceExpression()));
                break;
            case "no-catch": f.Guard.CatchClauses.Clear(); break;
            case "no-result": f.Complete.Arguments.Clear(); break;
        }
        CheckDecline(f, expected);
    }
}
