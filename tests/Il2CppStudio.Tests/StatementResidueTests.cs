using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

[Collection(EnvironmentSwitchCollection.Name)]
public sealed class StatementResidueTests
{
    private static InvocationExpression Call(string method) =>
        new(new MemberReferenceExpression(new IdentifierExpression("Helper"), method));

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Add(statement);
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body };
        var type = new TypeDeclaration { ClassType = ClassType.Class, Name = "Example", Members = { method } };
        return new SyntaxTree { Members = { type } };
    }

    private static string Render(SyntaxTree tree)
    {
        using var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }

    private static void AssertCompiles(SyntaxTree tree)
    {
        var output = Render(tree);
        var gate = CompileGate.Check(new Dictionary<string, string>
        {
            ["Recovered.cs"] = output, ["Native.cs"] = ProjectFileWriter.NativeShim,
            ["Support.cs"] = """
                static class Helper
                {
                    public static object Receiver() => new object();
                    public static int First() => 1;
                    public static int Second() => 2;
                    public static bool Test() => false;
                    public static bool Probe() => true;
                    public static int Property => 3;
                    public static System.Action<int> Callback() => null;
                    public static Target GetTarget() => new Target();
                }
                class Target { public void Work() { } }
                """,
        }, langVersion: "9.0");
        Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(output)));
    }

    private static long Count(string key) => ShapeCounters.Snapshot().FirstOrDefault(pair => pair.Key == key).Value;

    private static void Calls(AstNode node, params string[] expected) =>
        Assert.Equal(expected, node.Descendants.OfType<InvocationExpression>().Select(i => ((MemberReferenceExpression)i.Target).MemberName));

    [Fact]
    public void ConditionalVoidCallsRemainStatementsAndKeepLazyArguments()
    {
        static Expression Invoke() => new UnaryOperatorExpression(UnaryOperatorType.NullConditionalRewrap,
            new InvocationExpression(new MemberReferenceExpression(
                new UnaryOperatorExpression(UnaryOperatorType.NullConditional, Call("Callback")), "Invoke"), Call("First")));
        var branch = new IfElseStatement(Call("Test"), new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("_"), Invoke())));
        var tree = Tree(branch, new ExpressionStatement(new AssignmentExpression(new PrimitiveExpression(0), Invoke())));

        NonAssignableStoreDropper.Apply(tree);
        CompileFixups.Apply(tree);
        LocalDeclarationCleaner.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        AssertCompiles(tree);
        Calls(tree, "Test", "Invoke", "Callback", "First", "Invoke", "Callback", "First", "Stmt");
        Assert.IsType<ExpressionStatement>(branch.TrueStatement);
        Assert.Equal(2, Render(tree).Split("Helper.Callback()?.Invoke(Helper.First());").Length - 1);
    }

    [Fact]
    public void DelegateCreationAndConditionalPropertyReadStayInValueContext()
    {
        static Expression Create() => new ObjectCreateExpression(new MemberType(new SimpleType("System"), "Action"),
            new MemberReferenceExpression(Call("GetTarget"), "Work"));
        var property = new UnaryOperatorExpression(UnaryOperatorType.NullConditionalRewrap,
            new MemberReferenceExpression(new UnaryOperatorExpression(UnaryOperatorType.NullConditional, Call("Callback")), "Target"));
        var tree = Tree(new ExpressionStatement(Create()),
            new ExpressionStatement(new AssignmentExpression(new PrimitiveExpression(0), Create())),
            new ExpressionStatement(property));

        NonAssignableStoreDropper.Apply(tree);
        CompileFixups.Apply(tree);
        LocalDeclarationCleaner.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        AssertCompiles(tree);
        Assert.Equal(2, Render(tree).Split("new System.Action(Helper.GetTarget().Work)").Length - 1);
        Assert.Contains("Helper.Callback()?.Target", Render(tree));
        Assert.Contains("unresolved store", Render(tree));
        Assert.All(tree.Descendants.OfType<ObjectCreateExpression>(), e => Assert.IsType<VariableInitializer>(e.Parent));
    }

    [Fact]
    public void PreservesCompleteLazyExpressionsUnderTheirGuardsThroughBothPurges()
    {
        var branch = new IfElseStatement(Call("Test"), new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("_"), new BinaryOperatorExpression(Call("Test"), BinaryOperatorType.ConditionalAnd, Call("Probe")))));
        var tree = Tree(branch, new ExpressionStatement(new ConditionalExpression(Call("Test"), Call("First"), Call("Second"))),
            new ExpressionStatement(new MemberReferenceExpression(new IdentifierExpression("Helper"), "Property")));
        var before = Count("silent:discard:expression");
        CompileFixups.Apply(tree);
        LocalDeclarationCleaner.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);
        Assert.Equal(before + (ShapeCounters.Enabled ? 3 : 0), Count("silent:discard:expression"));
        Calls(Assert.IsType<BlockStatement>(branch.TrueStatement), "Test", "Probe", "Stmt");
        Calls(tree, "Test", "Test", "Probe", "Stmt", "Test", "First", "Second", "Stmt", "Stmt");
        var output = Render(tree);
        Assert.Contains("Helper.Test() && Helper.Probe()", output);
        Assert.Contains("Helper.Test() ? Helper.First() : Helper.Second()", output);
        Assert.Contains("Helper.Property", output);
        AssertCompiles(tree);
    }

    [Fact]
    public void NamedUnderscoreIsStorageAndLegalCallsStayExact()
    {
        var tree = Tree(new VariableDeclarationStatement(new PrimitiveType("int"), "_", new PrimitiveExpression(0)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("_"), Call("First"))),
            new ExpressionStatement(Call("IStructuralEquatableExample")));
        var before = Render(tree);
        CompileFixups.Apply(tree);
        Assert.Equal(before, Render(tree));
    }

    [Fact]
    public void UnspellableCallPreservesReceiverAndArguments()
    {
        var tree = Tree(new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(Call("Receiver"), "Finalize"))),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(Call("Receiver"),
                "System.Collections.IStructuralEquatable.Equals"), Call("First"), Call("Second"))));
        CompileFixups.Apply(tree);
        Calls(tree, "Receiver", "Stmt", "Receiver", "First", "Second", "Stmt");
        AssertCompiles(tree);
    }

    [Fact]
    public void NonAssignableUpdateAndStoreKeepBothSidesWithConversions()
    {
        var tree = Tree(new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, Call("First"))),
            new ExpressionStatement(new AssignmentExpression(
                new BinaryOperatorExpression(Call("First"), BinaryOperatorType.Add, new PrimitiveExpression(1)),
                new CastExpression(new PrimitiveType("byte"), Call("Second")))),
            new ExpressionStatement(new AssignmentExpression(new PrimitiveExpression(0),
                new BinaryOperatorExpression(new PrimitiveExpression(10), BinaryOperatorType.Divide, Call("Second")))));
        var before = Count("silent:nonassignable:store");
        NonAssignableStoreDropper.Apply(tree);
        NonAssignableStoreDropper.Apply(tree);
        Assert.Equal(before + (ShapeCounters.Enabled ? 2 : 0), Count("silent:nonassignable:store"));
        Calls(tree, "First", "Stmt", "First", "Second", "Stmt", "Second", "Stmt");
        Assert.Contains("(byte)Helper.Second()", Render(tree));
        Assert.Contains("10 / Helper.Second()", Render(tree));
        AssertCompiles(tree);
    }

    [Fact]
    public void BrokenIndexerStoreEvaluatesTheIndexBeforeTheValue()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IndexerExpression(new NullReferenceExpression(), Call("First")), Call("Second"))));
        CompileFixups.PurgeDiscardsAndDeadStatements(tree);
        Calls(tree, "First", "Second", "Stmt");
        AssertCompiles(tree);
    }

    [Fact]
    public void NonAssignableTuplePreservesEvaluationsAndRealTupleTargets()
    {
        var invalid = new TupleExpression { Elements = { Call("First"), new IdentifierExpression("_") } };
        var valid = new TupleExpression { Elements = { new IdentifierExpression("value"), new IdentifierExpression("_") } };
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(invalid, Call("Second"))),
            new ExpressionStatement(new AssignmentExpression(valid, new IdentifierExpression("pair"))));
        NonAssignableStoreDropper.Apply(tree);
        Calls(tree, "First", "Second", "Stmt");
        Assert.Contains("(value, _) = pair", Render(tree));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void UnrecoverableReinterpretConstructorsKeepArguments(bool isDelegate)
    {
        using var pe = new PEFile(typeof(StatementResidueTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var type = new SimpleType(isDelegate ? "Callback" : "Base");
        var first = Call("First");
        Expression second = isDelegate
            ? new InvocationExpression(new IdentifierExpression("__ldftn"), new MemberReferenceExpression(Call("Receiver"), "Action"))
            : Call("Second");
        if (isDelegate)
        {
            type.AddAnnotation(new TypeResolveResult(compilation.FindType(typeof(Action))));
            first.AddAnnotation(new ResolveResult(compilation.FindType(typeof(int))));
        }
        var receiver = NativeIntrinsicsAst.Reinterpret(type, new IdentifierExpression("slot"));
        var call = new InvocationExpression(new MemberReferenceExpression(receiver, "_ctor"), first, second);
        var tree = Tree(new VariableDeclarationStatement(new PrimitiveType("object"), "slot", Call("Receiver")), new ExpressionStatement(call));
        var reason = isDelegate ? "reinterpret-delegate-value-receiver" : "reinterpret-abstract";
        var key = $"ctor-receiver:decline={reason}:args-2plus:effect";
        var before = Count(key);
        if (!isDelegate) tree.Members.Add(new TypeDeclaration { Name = "Base", ClassType = ClassType.Class, Modifiers = Modifiers.Abstract });
        CompileFixups.Apply(tree);
        Calls(tree, "Receiver", "First", isDelegate ? "Receiver" : "Second", "Stmt");
        Assert.Equal(before + (ShapeCounters.Enabled ? 1 : 0), Count(key));
        Assert.Contains(reason, Render(tree));
        Assert.DoesNotContain("._ctor(", Render(tree));
        AssertCompiles(tree);
    }
}
