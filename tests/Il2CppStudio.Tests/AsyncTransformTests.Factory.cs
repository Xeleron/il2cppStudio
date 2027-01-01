using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    [Theory]
    [InlineData("split", "split-machine")]
    [InlineData("split-twice", "factory-extra-statement:store")]
    [InlineData("task", "task-local")]
    [InlineData("task-split", "task-local")]
    [InlineData("task-rewrite", "factory-extra-statement:store")]
    [InlineData("task-wrong", "factory-extra-statement:local-declaration")]
    [InlineData("task-before", "factory-extra-statement:local-declaration")]
    [InlineData("guard", "inert")]
    [InlineData("scratch", "inert")]
    [InlineData("zero", "inert")]
    [InlineData("late-zero", "factory-state-store")]
    [InlineData("condition", "factory-extra-statement:guard")]
    [InlineData("getter", "factory-extra-statement:guard")]
    [InlineData("body", "factory-extra-statement:guard")]
    [InlineData("class-init", "factory-extra-statement:class-init")]
    [InlineData("class-init-call", "factory-extra-statement:class-init")]
    [InlineData("declaration", "factory-extra-statement:local-declaration")]
    [InlineData("store", "factory-extra-statement:store")]
    [InlineData("unassigned", "factory-extra-statement:discard")]
    [InlineData("discard", "factory-extra-statement:discard")]
    [InlineData("call", "factory-extra-statement:call")]
    [InlineData("try", "factory-extra-statement:try")]
    [InlineData("return", "factory-extra-statement:return")]
    public void FactoryExtrasMustBeProvenInExecutionOrder(string mutation, string expected)
    {
        var f = new Fixture();
        var body = f.Factory.Body!.Statements;
        var machine = (VariableDeclarationStatement)body.First();
        var last = (ReturnStatement)body.Last();
        var start = body.ElementAt(body.Count - 2);
        var task = (MemberReferenceExpression)f.Task.Clone();
        var effect = Call(Id("Other"), "Work");
        var init = new ExpressionStatement(Call(Id("RuntimeHelpers"), "RunClassConstructor"));
        var flag = new VariableDeclarationStatement(new PrimitiveType("bool"), "flag", new PrimitiveExpression(false));
        var zero = Store(Member(Id("m"), "<>1__state"), new PrimitiveExpression(0));
        switch (mutation)
        {
            case "split" or "split-twice":
                var allocation = Store(Id("m"), machine.Variables.Single().Initializer!.Detach());
                body.InsertAfter(machine, allocation);
                if (mutation == "split-twice") body.InsertAfter(allocation, (Statement)allocation.Clone());
                break;
            case "task" or "task-wrong" or "task-before":
                if (mutation == "task-wrong") task.Target = Member(Id("other"), "<>t__builder");
                body.InsertBefore(mutation == "task-before" ? start : last,
                    new VariableDeclarationStatement(new SimpleType("var"), "returned", task));
                last.Expression = Id("returned");
                break;
            case "task-split" or "task-rewrite":
                body.InsertBefore(machine, new VariableDeclarationStatement(f.Factory.ReturnType.Clone(), "returned"));
                body.InsertBefore(last, Store(Id("returned"), task));
                if (mutation == "task-rewrite") body.InsertBefore(last, Store(Id("returned"), effect));
                last.Expression = Id("returned");
                break;
            case "scratch":
                body.InsertBefore(start, new VariableDeclarationStatement(new PrimitiveType("int"), "temporary"));
                body.InsertBefore(start, Store(Id("temporary"), new PrimitiveExpression(1)));
                body.InsertBefore(last, Store(Id("_"), Id("temporary")));
                break;
            case "zero": body.InsertAfter(machine, zero); break;
            case "late-zero": body.InsertBefore(start, zero); break;
            case "guard":
                body.InsertBefore(machine, flag);
                body.InsertBefore(machine, new IfElseStatement(new UnaryOperatorExpression(UnaryOperatorType.Not, Id("flag")), new BlockStatement()));
                break;
            case "condition": body.InsertBefore(start, new IfElseStatement(effect, new BlockStatement())); break;
            case "getter": body.InsertBefore(start, new IfElseStatement(Member(Id("Other"), "Ready"), new BlockStatement())); break;
            case "body": body.InsertBefore(start, new IfElseStatement(new PrimitiveExpression(true), new BlockStatement { new ExpressionStatement(effect) })); break;
            case "class-init": body.InsertBefore(start, new IfElseStatement(Id("ready"), new BlockStatement { init })); break;
            case "class-init-call": body.InsertBefore(start, init); break;
            case "declaration": body.InsertBefore(start, new VariableDeclarationStatement(new PrimitiveType("int"), "lost", effect)); break;
            case "store":
                body.InsertBefore(start, flag);
                body.InsertBefore(start, Store(Id("flag"), effect));
                break;
            case "unassigned":
                body.InsertBefore(start, new VariableDeclarationStatement(new PrimitiveType("int"), "temporary"));
                body.InsertBefore(start, Store(Id("_"), Id("temporary")));
                break;
            case "discard": body.InsertBefore(start, Store(Id("_"), effect)); break;
            case "call": body.InsertBefore(start, new ExpressionStatement(effect)); break;
            case "try": body.InsertBefore(start, new TryCatchStatement { TryBlock = new BlockStatement { new ExpressionStatement(effect) }, FinallyBlock = new BlockStatement() }); break;
            case "return": body.InsertBefore(start, new ReturnStatement(effect)); break;
        }
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("renamed", "field")]
    [InlineData("prefixed", "field")]
    [InlineData("ordered", "field")]
    [InlineData("count", "factory-parameter-copy-mismatch:count")]
    [InlineData("type", "factory-parameter-copy-mismatch:type")]
    [InlineData("outer", "factory-parameter-copy-mismatch:outer-this")]
    [InlineData("outer-type", "factory-parameter-copy-mismatch:outer-type")]
    [InlineData("same-slot", "factory-parameter-copy-mismatch:duplicate-field")]
    [InlineData("store-order", "factory-parameter-copy-mismatch:order")]
    [InlineData("field-order", "factory-parameter-copy-mismatch:order")]
    [InlineData("wrong-identity", "factory-parameter-copy-mismatch:identity")]
    [InlineData("computed", "factory-parameter-copy-mismatch:identity")]
    [InlineData("member", "factory-parameter-copy-mismatch:identity")]
    [InlineData("collision", "plumbing-residue")]
    public void RenamingNeedsThreeMatchingOrdersAndDirectParameterIdentity(string mutation, string expected)
    {
        var f = new Fixture(capture: mutation == "outer-type");
        var parameter = f.Factory.Parameters.Single();
        parameter.Name = "argument";
        var type = parameter.Type!;
        var body = f.Factory.Body!.Statements;
        var copy = body.OfType<ExpressionStatement>().Single(s => s.Expression is AssignmentExpression
            { Left: MemberReferenceExpression { MemberName: "input" } });
        var store = (AssignmentExpression)copy.Expression;
        store.Right = Id("argument");
        if (mutation is "ordered" or "store-order" or "field-order" or "same-slot" or "wrong-identity")
        {
            f.Factory.Parameters.Add(new ParameterDeclaration { Name = "second", Type = type.Clone() });
            var second = mutation switch { "field-order" => "argument", "same-slot" => "<>3__input", _ => "other" };
            f.Machine.Members.Add(Field(second, type.Clone()));
            var write = Store(Member(Id("m"), second), Id("second"));
            if (mutation == "store-order") body.InsertBefore(copy, write);
            else body.InsertAfter(copy, write);
        }
        switch (mutation)
        {
            case "prefixed":
                f.Machine.Members.OfType<FieldDeclaration>().ElementAt(3).Variables.Single().Name = "__3__previous";
                ((MemberReferenceExpression)store.Left).MemberName = "__3__previous";
                ((MemberReferenceExpression)f.Acquire.Target).Target = Member(new ThisReferenceExpression(), "__3__previous");
                break;
            case "count": f.Machine.Members.Add(Field("spare", type.Clone())); break;
            case "type": parameter.Type = Bcl("System.Threading.Tasks.Task"); break;
            case "outer": f.Factory.Modifiers &= ~Modifiers.Static; break;
            case "outer-type": f.Machine.Members.OfType<FieldDeclaration>().ElementAt(4).ReturnType = new SimpleType("Other"); break;
            case "wrong-identity": store.Right = Id("second"); break;
            case "computed": store.Right = Call(Id("Other"), "Get", Id("argument")); break;
            case "member": store.Right = Member(Id("other"), "argument"); break;
            case "collision":
                f.Guard.TryBlock.Add(new ExpressionStatement(Call(Id("Other"), "Use", Id("argument"))));
                CheckDecline(f, expected);
                return;
        }
        var key = "async:factory:copies:renamed";
        var prior = Hits(key);
        CheckFactory(f, expected);
        var success = expected == "field";
        Assert.Equal(prior + (success && ShapeCounters.Enabled ? 1 : 0), Hits(key));
        if (success) Assert.Contains("await argument", Render(f.Tree));
    }

    [Theory]
    [InlineData("bound", "field")]
    [InlineData("local", "factory-parameter-copy-mismatch:identity")]
    [InlineData("index", "factory-parameter-copy-mismatch:identity")]
    [InlineData("different", "factory-parameter-copy-mismatch:identity")]
    public void ParameterSlotsOverrideTextualMatches(string mutation, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var task = compilation.FindType(typeof(Task<int>));
        var f = new Fixture();
        var parameter = f.Factory.Parameters.Single();
        parameter.Name = "argument";
        parameter.Type!.AddAnnotation(new TypeResolveResult(task));
        var store = f.Factory.Body!.Descendants.OfType<AssignmentExpression>().Single(a => a.Left is MemberReferenceExpression { MemberName: "input" });
        store.Right = Id("argument");
        ILVariableResolveResult Slot() => new(new ICSharpCode.Decompiler.IL.ILVariable(
            mutation == "local" ? ICSharpCode.Decompiler.IL.VariableKind.Local : ICSharpCode.Decompiler.IL.VariableKind.Parameter,
            task, mutation == "index" ? 1 : 0));
        var binding = Slot();
        parameter.AddAnnotation(binding);
        store.Right.AddAnnotation(mutation == "different" ? Slot() : binding);
        CheckFactory(f, expected);
    }
}
