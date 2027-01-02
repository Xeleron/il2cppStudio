using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using IL = ICSharpCode.Decompiler.IL;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    private static void RemoveHandler(Fixture f)
    {
        foreach (var s in f.Guard.TryBlock.Statements.ToArray()) f.Move.Statements.InsertBefore(f.Guard, s.Detach());
        f.Guard.Remove();
    }

    private enum Phase { Suspended = 0, Running = -1, Finished = -2 }

    [Theory]
    [InlineData("local", "copy")]
    [InlineData("hoisted", "copy")]
    [InlineData("chain", "copy")]
    [InlineData("constant", "constant")]
    [InlineData("enum", "direct")]
    [InlineData("custom-no-catch", "copy")]
    [InlineData("bcl-no-catch", "copy")]
    [InlineData("wrong-enum", "completion:result-state:value")]
    [InlineData("missing", "completion:result-state:absent")]
    [InlineData("wrong-slot", "completion:result-flow:destination")]
    [InlineData("type", "completion:result-flow:destination")]
    [InlineData("wrong-source", "completion:result-flow:source")]
    [InlineData("wrong-argument", "completion:result-flow:intervening")]
    [InlineData("uninitialized", "plumbing-residue")]
    [InlineData("extra-effect", "completion:result-flow:intervening")]
    [InlineData("wrong-state-field", "completion:result-state:binding")]
    [InlineData("wrong-factory-field", "factory-extra-statement:store")]
    public void ResultStorageFollowsTheTerminalWriteAndExactValueFlow(string shape, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var f = new Fixture();
        var custom = shape != "bcl-no-catch";
        if (custom) BindBuilder(f, pe, typeof(ForwardingBuilder));
        var terminal = (ExpressionStatement)f.Move.Statements.SkipLast(1).Last();
        var write = (AssignmentExpression)terminal.Expression;
        var call = (Statement)f.Complete.Parent!;
        var intType = new PrimitiveType("int");
        if (shape is "enum" or "wrong-enum")
        {
            var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
            var phase = compilation.FindType(typeof(Phase));
            AstType StateType()
            {
                var type = new TypeSystemAstBuilder().ConvertType(phase);
                type.AddAnnotation(new TypeResolveResult(phase));
                return type;
            }
            f.Machine.Members.OfType<FieldDeclaration>().First().ReturnType = StateType();
            ((VariableDeclarationStatement)f.Move.Statements.First()).Type = StateType();
            foreach (var a in f.Tree.Descendants.OfType<AssignmentExpression>().Where(a =>
                         a.Left is IdentifierExpression { Identifier: "<>1__state" } or MemberReferenceExpression { MemberName: "<>1__state" }))
            {
                var name = ((PrimitiveExpression)a.Right).Value switch
                {
                    -1 => "Running", -2 when a == write && shape == "wrong-enum" => "Running",
                    -2 => "Finished", _ => "Suspended",
                };
                a.Right = BoundField(new TypeReferenceExpression(StateType()), phase, name);
            }
            ((BinaryOperatorExpression)((IfElseStatement)f.Fresh.Parent!).Condition).Right =
                BoundField(new TypeReferenceExpression(StateType()), phase, "Suspended");
        }
        else if (shape == "constant")
        {
            f.Move.Statements.InsertBefore(terminal, new VariableDeclarationStatement(intType, "done", write.Right.Detach()));
            write.Right = Id("done");
        }
        else
        {
            var source = shape == "wrong-source" ? "input" : "result";
            if (shape == "hoisted")
            {
                f.Machine.Members.Add(Field("<final>5__2", intType));
                f.Move.Statements.InsertBefore(call, Store(Member(new ThisReferenceExpression(), "<final>5__2"), Id(source)));
                f.Complete.Arguments.Single().ReplaceWith(Id("<final>5__2"));
            }
            else
            {
                f.Move.Statements.InsertBefore(call, new VariableDeclarationStatement(
                    shape == "type" ? new PrimitiveType("long") : intType, "finish", Id(source)));
                if (shape == "chain") f.Move.Statements.InsertBefore(call, Store(Id("result"), Id("finish")));
                if (shape is not ("chain" or "wrong-argument")) f.Complete.Arguments.Single().ReplaceWith(Id("finish"));
            }
            if (shape == "missing") terminal.Remove();
            if (shape == "extra-effect") f.Move.Statements.InsertAfter(terminal, new ExpressionStatement(Call(Id("Other"), "Log")));
            if (shape == "uninitialized")
                f.Guard.TryBlock.Statements.Last().ReplaceWith(new ExpressionStatement(Call(Id("a"), "GetResult")));
            if (shape is "wrong-slot" or "wrong-state-field" or "wrong-factory-field")
            {
                var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
                var slot = new IL.ILVariable(IL.VariableKind.Local, compilation.FindType(typeof(int)), 0);
                var target = shape == "wrong-slot" ? f.Complete.Arguments.Single()
                    : shape == "wrong-state-field" ? write.Left : FactoryStore(f, "<>1__state").Left;
                target.AddAnnotation(new ILVariableResolveResult(slot));
            }
        }
        var unprotected = shape.EndsWith("-no-catch", StringComparison.Ordinal);
        if (unprotected) RemoveHandler(f);
        var key = $"async:result:{(custom ? "custom" : "bcl")}:{(unprotected ? "no-catch" : "protected")}:";
        if (expected.StartsWith("factory-", StringComparison.Ordinal)) CheckDecline(f, expected);
        else if (expected.Contains(':') || expected == "plumbing-residue")
            Counted(key + "declined:" + expected, () => CheckDecline(f, expected));
        else if (unprotected)
            Counted(key + "proven:" + expected, () => CheckDecline(f,
                custom ? "completion:custom:unproven-absence:await" : "completion:no-catch"));
        else Counted(key + "proven:" + expected, () => CheckFactory(f, "field"));
    }

    [Theory]
    [InlineData("if", null)]
    [InlineData("switch", null)]
    [InlineData("two-awaits", null)]
    [InlineData("unprotected", "completion:custom:unproven-absence:await")]
    [InlineData("same-state", "result-path:multiple-in-state")]
    [InlineData("duplicate-state", "result-path:duplicate-state")]
    [InlineData("missing-state", "result-path:coverage")]
    [InlineData("different-argument", "result-path:divergent")]
    [InlineData("different-binding", "result-path:divergent")]
    [InlineData("different-result-state", "result-path:divergent")]
    [InlineData("replay", "result-path:order")]
    [InlineData("wrong-restore", "await-pairing:resume")]
    [InlineData("wrong-selector", "dispatch")]
    [InlineData("fallthrough", "result-path:fallthrough")]
    public void PerStateResultsRequireEquivalentContinuations(string shape, string? expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var f = new Fixture();
        var builder = BindBuilder(f, pe, typeof(ForwardingBuilder));
        var fresh = f.Fresh;
        fresh.Add(f.Guard.TryBlock.Statements.Last().Detach());
        var second = shape is "two-awaits" or "replay";
        if (second)
        {
            foreach (var s in fresh.Statements.ToArray()) fresh.Add((Statement)s.Clone());
            var gate = (IfElseStatement)fresh.Statements.ElementAt(4);
            gate.TrueStatement.Descendants.OfType<AssignmentExpression>().First().Right = new PrimitiveExpression(1);
        }
        foreach (var s in f.Move.Statements.TakeLast(2).ToArray()) fresh.Add(s.Detach());
        BlockStatement Path(int skip)
        {
            var path = (BlockStatement)f.Resume.Clone();
            foreach (var s in fresh.Statements.Skip(skip)) path.Add((Statement)s.Clone());
            path.Add(new ReturnStatement());
            return path;
        }
        var resume = Path(2);
        var result = resume.Statements.SkipLast(1).Last();
        var success = result.Descendants.OfType<InvocationExpression>().Single();
        if (shape == "different-argument") success.Arguments.Single().ReplaceWith(new PrimitiveExpression(7));
        if (shape == "different-binding") success.AddAnnotation(new MemberResolveResult(null, builder.GetMethods(m => m.Name == "SetResult").Single()));
        if (shape == "different-result-state")
            ((AssignmentExpression)((ExpressionStatement)resume.Statements.SkipLast(2).Last()).Expression).Right = new PrimitiveExpression(-1);
        if (shape == "same-state") resume.Statements.InsertBefore(result, (Statement)result.Clone());
        if (shape == "wrong-restore") resume.Statements.First().ReplaceWith(Store(Id("a"), Id("other")));
        if (shape == "if")
            f.Guard.TryBlock = new BlockStatement
            {
                new IfElseStatement(new BinaryOperatorExpression(Id("state"), BinaryOperatorType.Equality, new PrimitiveExpression(0)),
                    resume, fresh.Detach()),
            };
        else
        {
            var sw = new SwitchStatement { Expression = Id(shape == "wrong-selector" ? "other" : "state") };
            void Arm(int? state, BlockStatement arm)
            {
                var label = state is null ? new CaseLabel() : new CaseLabel(new PrimitiveExpression(state.Value));
                var section = new SwitchSection { CaseLabels = { label } };
                foreach (var step in arm.Statements.ToArray()) section.Statements.Add(step.Detach());
                sw.SwitchSections.Add(section);
            }
            if (shape == "fallthrough") resume.Statements.Last().Remove();
            Arm(shape == "missing-state" ? 1 : 0, resume);
            if (second || shape == "duplicate-state") Arm(second ? 1 : 0, Path(shape == "two-awaits" ? 5 : 2));
            fresh.Add(new BreakStatement());
            Arm(null, fresh);
            f.Guard.TryBlock = new BlockStatement { sw };
        }
        if (shape == "unprotected") RemoveHandler(f);
        var key = "async:result:custom:" + (shape == "unprotected" ? "no-catch" : "protected");
        if (expected is null)
        {
            Counted(key + ":proven:per-state", () => CheckFactory(f, "field"));
            Assert.Equal(second ? 2 : 1, f.Factory.Body!.Descendants.OfType<UnaryOperatorExpression>()
                .Count(x => x.Operator == UnaryOperatorType.Await));
        }
        else Counted(key + (shape == "unprotected" ? ":proven:per-state" : ":declined:" + expected),
            () => CheckDecline(f, expected));
    }
}
