using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

[Collection(EnvironmentSwitchCollection.Name)]
public sealed partial class AsyncTransformTests
{
    private static IdentifierExpression Id(string name) => new(name);
    private static MemberReferenceExpression Member(Expression target, string name) => new(target, name);
    private static ExpressionStatement Store(Expression left, Expression right) => new(new AssignmentExpression(left, right));
    private static InvocationExpression Call(Expression receiver, string name, params Expression[] args) =>
        new(Member(receiver, name), args);
    private static FieldDeclaration Field(string name, AstType type) => new()
    {
        ReturnType = type, Variables = { new VariableInitializer(name) },
    };

    private static AstType Bcl(string name, bool generic = false)
    {
        var parts = name.Split('.');
        AstType type = new SimpleType(parts[0]);
        foreach (var part in parts.Skip(1)) type = new MemberType(type, part);
        if (generic) ((MemberType)type).TypeArguments.Add(new PrimitiveType("int"));
        return type;
    }

    private sealed class Fixture
    {
        internal readonly SyntaxTree Tree = new();
        internal readonly TypeDeclaration Outer = new() { Name = "Owner", ClassType = ClassType.Class };
        internal readonly TypeDeclaration Machine;
        internal readonly MethodDeclaration Factory;
        internal readonly BlockStatement Fresh;
        internal readonly BlockStatement Resume;
        internal readonly BlockStatement Slow;
        internal readonly TryCatchStatement Guard;
        internal readonly BlockStatement Move;
        internal readonly InvocationExpression Schedule;
        internal readonly InvocationExpression Acquire;
        internal readonly InvocationExpression Complete;
        internal AstType BuilderType => Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType.Clone();
        internal MemberReferenceExpression Start => Factory.Body!.Descendants.OfType<MemberReferenceExpression>()
            .Single(m => m.MemberName == "Start");
        internal MemberReferenceExpression Task => Factory.Body!.Descendants.OfType<MemberReferenceExpression>()
            .Single(m => m.MemberName == "Task");

        internal Fixture(string kind = "generic", bool localBuilder = false, bool capture = false, bool sanitized = false)
        {
            bool generic = kind is "generic" or "custom", isVoid = kind == "void"; bool custom = kind == "custom";
            var machine = sanitized ? "_Run_d__1" : "<Run>d__1";
            var prefix = sanitized ? "__" : "<>";
            var state = prefix + "1__state";
            var builder = prefix + "t__builder";
            var spill = prefix + "u__1";
            var self = prefix + "4__this";
            AstType TaskType() => custom ? Bcl("Other.CustomTask", true) : Bcl("System.Threading.Tasks.Task", generic);
            AstType Builder() => custom ? Bcl("Other.CustomBuilder", true) : Bcl("System.Runtime.CompilerServices.Async" + (isVoid ? "Void" : "Task") + "MethodBuilder", generic);
            AstType Awaiter() => custom ? Bcl("Other.CustomAwaiter", true) : Bcl("System.Runtime.CompilerServices.TaskAwaiter", generic);
            Expression BuilderUse() => localBuilder ? Id("b") : Member(Id("m"), builder);
            ExpressionStatement State(int n) => Store(Id(state), new PrimitiveExpression(n));
            var create = Call(new TypeReferenceExpression(Builder()), "Create");
            var factory = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType(machine), "m", new DefaultValueExpression(new SimpleType(machine))),
            };
            if (localBuilder) factory.Add(new VariableDeclarationStatement(Builder(), "b", create));
            factory.Add(Store(Member(Id("m"), builder), localBuilder ? Id("b") : create));
            if (capture) factory.Add(Store(Member(Id("m"), self), new ThisReferenceExpression()));
            factory.Add(Store(Member(Id("m"), "input"), Id("input")));
            factory.Add(Store(Member(Id("m"), state), new PrimitiveExpression(-1)));
            factory.Add(new ExpressionStatement(Call(BuilderUse(), "Start", new DirectionExpression(FieldDirection.Ref, Id("m")))));
            factory.Add(isVoid ? new ReturnStatement() : new ReturnStatement(Member(BuilderUse(), "Task")));
            Factory = new MethodDeclaration
            {
                Name = "Run", ReturnType = isVoid ? new PrimitiveType("void") : TaskType(),
                Modifiers = capture ? Modifiers.Public : Modifiers.Public | Modifiers.Static,
                Parameters = { new ParameterDeclaration { Name = "input", Type = TaskType() } }, Body = factory,
            };
            Schedule = Call(Id(builder), localBuilder ? "AwaitOnCompleted" : "AwaitUnsafeOnCompleted",
                new DirectionExpression(FieldDirection.Ref, Id("a")),
                new DirectionExpression(FieldDirection.Ref, new ThisReferenceExpression()));
            Slow = new BlockStatement
            {
                State(0), Store(Id(spill), Id("a")), new ExpressionStatement(Schedule), new ReturnStatement(),
            };
            Acquire = Call(capture ? Call(Id(self), "Fetch", Id("input")) : Id("input"), "GetAwaiter");
            Fresh = new BlockStatement();
            if (capture) Fresh.Add(Store(Id("<result>5__1"), new PrimitiveExpression(7)));
            Fresh.Add(Store(Id("a"), Acquire));
            Fresh.Add(new IfElseStatement(new UnaryOperatorExpression(UnaryOperatorType.Not, Member(Id("a"), "IsCompleted")), Slow));
            Resume = new BlockStatement
            {
                Store(Id("a"), Id(spill)), Store(Id(spill), new DefaultValueExpression(Awaiter())), State(-1),
            };
            var result = Call(Id("a"), "GetResult");
            var core = new BlockStatement
            {
                new IfElseStatement(new BinaryOperatorExpression(Id("state"), BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
                    Fresh, Resume),
                generic ? Store(Id("result"), result) : new ExpressionStatement(result),
            };
            Guard = new TryCatchStatement
            {
                TryBlock = core,
                CatchClauses =
                {
                    new CatchClause
                    {
                        Type = Bcl("System.Exception"), VariableName = "ex",
                        Body = new BlockStatement
                        {
                            State(-2), new ExpressionStatement(Call(Id(builder), "SetException", Id("ex"))), new ReturnStatement(),
                        },
                    },
                },
            };
            Complete = Call(Id(builder), "SetResult");
            if (generic) Complete.Arguments.Add(capture
                ? new BinaryOperatorExpression(Id("result"), BinaryOperatorType.Add, Id("<result>5__1")) : Id("result"));
            Move = new BlockStatement
            {
                new VariableDeclarationStatement(new PrimitiveType("int"), "state", Id(state)),
                new VariableDeclarationStatement(Awaiter(), "a"),
            };
            if (generic) Move.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "result"));
            Move.Add(Guard);
            // A computed result must still be inside the protected region.
            var completion = localBuilder || capture ? core : Move;
            completion.Add(State(-2));
            completion.Add(new ExpressionStatement(Complete));
            Machine = new TypeDeclaration
            {
                Name = machine, ClassType = ClassType.Struct,
                BaseTypes = { Bcl("System.Runtime.CompilerServices.IAsyncStateMachine") },
                Members =
                {
                    Field(state, new PrimitiveType("int")), Field(builder, Builder()), Field(spill, Awaiter()), Field("input", TaskType()),
                    new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("void"), Body = Move },
                    new MethodDeclaration { Name = "SetStateMachine", ReturnType = new PrimitiveType("void"),
                        Parameters = { new ParameterDeclaration { Name = "machine", Type = Bcl("System.Runtime.CompilerServices.IAsyncStateMachine") } },
                        Body = new BlockStatement() },
                },
            };
            if (capture)
            {
                Machine.Members.Add(Field(self, new SimpleType("Owner")));
                Machine.Members.Add(Field("<result>5__1", new PrimitiveType("int")));
                Outer.Members.Add(new MethodDeclaration
                {
                    Name = "Fetch", ReturnType = TaskType(), Parameters = { new ParameterDeclaration { Name = "value", Type = TaskType() } },
                    Body = new BlockStatement { new ReturnStatement(Id("value")) },
                });
            }
            Outer.Members.Add(Machine);
            Outer.Members.Add(Factory);
            Tree.Members.Add(Outer);
        }
    }

    private static string Render(SyntaxTree tree)
    {
        using var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }

    private static long Hits(string key) => ShapeCounters.Snapshot().FirstOrDefault(p => p.Key == key).Value;

    private static ComposedType RefType(AstType type) => new() { HasRefSpecifier = true, BaseType = type };
    private static DirectionExpression ByRef(Expression slot) => new(FieldDirection.Ref, slot);
    private static InvocationExpression UnsafeAs(Expression slot, AstType from, AstType to)
    {
        var cast = Member(new TypeReferenceExpression(Bcl("System.Runtime.CompilerServices.Unsafe")), "As");
        cast.TypeArguments.Add(from);
        cast.TypeArguments.Add(to);
        return new InvocationExpression(cast, ByRef(slot));
    }

    private static void CheckFactory(Fixture f, string expected)
    {
        static long Proofs() => ShapeCounters.Snapshot()
            .Where(p => p.Key.StartsWith("async:factory:proven:", StringComparison.Ordinal)).Sum(p => p.Value);
        var before = Render(f.Tree);
        var proofs = Proofs();
        var declines = expected.StartsWith("factory-", StringComparison.Ordinal);
        var key = (declines ? "async:declined:" : "async:factory:proven:") + expected;
        var prior = Hits(key);
        var reasons = new List<string>();
        var count = AsyncTransform.Apply(f.Tree, (_, reason) => reasons.Add(reason));
        if (declines)
        {
            Assert.Equal(expected, Assert.Single(reasons));
            Assert.Equal(0, count);
            Assert.Equal(before, Render(f.Tree));
        }
        else
        {
            Assert.Empty(reasons);
            Assert.Equal(1, count);
            Assert.Null(f.Machine.Parent);
            var output = Render(f.Tree);
            Assert.DoesNotContain("NativeIntrinsics", output);
            Assert.DoesNotContain("Unsafe.As", output);
            Assert.DoesNotContain("builder", output);
            Assert.Contains("await ", output);
            var gate = CompileGate.Check(new Dictionary<string, string> { ["Recovered.cs"] = output }, langVersion: "5");
            Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(output)));
        }
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
        Assert.Equal(proofs + (ShapeCounters.Enabled && !declines ? 1 : 0), Proofs());
    }

    [Theory]
    [InlineData("before-field", "local-chain")]
    [InlineData("before-machine", "local-chain")]
    [InlineData("from-field", "local-chain")]
    [InlineData("reload-field", "local-chain")]
    [InlineData("split-local", "local-chain")]
    [InlineData("unassigned", "factory-builder-local")]
    [InlineData("stale-store", "factory-builder-store")]
    [InlineData("stale-start", "factory-start-receiver")]
    [InlineData("stale-task", "factory-task-return")]
    [InlineData("other-task", "factory-task-return")]
    [InlineData("new-create", "factory-builder-create")]
    [InlineData("shadow", "factory-builder-local")]
    [InlineData("rebind", "factory-builder-local")]
    [InlineData("wrong-type", "factory-builder-local")]
    public void BuilderCopiesFormOneChainWithOneFinalReceiver(string shape, string expected)
    {
        var f = new Fixture(localBuilder: shape != "from-field");
        var body = f.Factory.Body!.Statements;
        var store = body.OfType<ExpressionStatement>().First();
        var reload = shape is "from-field" or "reload-field";
        var source = reload ? (Expression)Member(Id("m"), "<>t__builder") : Id("b");
        var first = new VariableDeclarationStatement(new SimpleType("var"), "first", source);
        var last = new VariableDeclarationStatement(f.BuilderType, "last", Id("first"));
        if (reload) body.InsertAfter(store, first);
        else
        {
            body.InsertBefore(store, first);
            ((AssignmentExpression)store.Expression).Right = Id("last");
        }
        body.InsertAfter(first, last);
        f.Start.Target = Id("last");
        f.Task.Target = Id("last");

        switch (shape)
        {
            case "before-machine":
                var machine = body.First().Detach();
                body.InsertBefore(store, machine);
                break;
            case "split-local":
                last.Variables.Single().Initializer = new DefaultValueExpression(f.BuilderType);
                body.InsertAfter(last, Store(Id("last"), Id("first")));
                break;
            case "unassigned":
                body.InsertAfter(last, new VariableDeclarationStatement(f.BuilderType, "unused"));
                break;
            case "stale-store": ((AssignmentExpression)store.Expression).Right = Id("b"); break;
            case "stale-start": f.Start.Target = Id("first"); break;
            case "stale-task": f.Task.Target = Id("first"); break;
            case "other-task": f.Task.Target = Member(Id("m"), "<>t__builder"); break;
            case "new-create": last.Variables.Single().Initializer = Call(new TypeReferenceExpression(f.BuilderType), "Create"); break;
            case "shadow": first.Variables.Single().Name = "input"; break;
            case "rebind": body.InsertAfter(last, Store(Id("last"), Id("b"))); break;
            case "wrong-type": last.Type = Bcl("Other.Builder"); break;
        }
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("stored-field", "stored-field")]
    [InlineData("local-field", "local-field")]
    [InlineData("owner-qualified", "field")]
    [InlineData("this-in-machine", "field")]
    [InlineData("this-in-factory", "factory-start-receiver")]
    public void BuilderFieldMustBelongToTheAllocatedMachine(string shape, string expected)
    {
        var f = new Fixture(localBuilder: shape == "stored-field", sanitized: true);
        var body = f.Factory.Body!.Statements;
        var builder = Member(Id("m"), "__t__builder");
        switch (shape)
        {
            case "stored-field":
                f.Start.Target = builder;
                f.Task.Target = builder.Clone();
                break;
            case "local-field":
                body.InsertAfter(body.ElementAt(1), new VariableDeclarationStatement(f.BuilderType, "b", builder));
                f.Start.Target = Id("b");
                f.Task.Target = Id("b");
                break;
            case "owner-qualified":
                var owner = new MemberType(new SimpleType(f.Outer.Name), f.Machine.Name);
                var declaration = (VariableDeclarationStatement)body.First();
                declaration.Type = owner;
                declaration.Variables.Single().Initializer = new DefaultValueExpression(owner.Clone());
                f.Start.TypeArguments.Add(owner.Clone());
                break;
            case "this-in-machine":
                foreach (var id in f.Move.Descendants.OfType<IdentifierExpression>().Where(i => i.Identifier == "__t__builder").ToArray())
                    id.ReplaceWith(Member(new ThisReferenceExpression(), id.Identifier));
                break;
            case "this-in-factory":
                f.Start.Target = Id("__t__builder");
                f.Task.Target = Id("__t__builder");
                break;
        }
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("field", "ref-alias")]
    [InlineData("local", "ref-alias")]
    [InlineData("wrapped", "unsafe-as")]
    [InlineData("machine", "machine-ref")]
    [InlineData("value-copy", "factory-task-return")]
    [InlineData("readonly", "factory-builder-local")]
    [InlineData("unbound", "factory-builder-local")]
    [InlineData("this", "factory-start-receiver")]
    [InlineData("outer-member", "factory-start-receiver")]
    public void ReferenceAliasesPreserveStorageAndOuterThisIsDistinct(string shape, string expected)
    {
        var f = new Fixture(localBuilder: shape == "local", capture: true);
        var body = f.Factory.Body!.Statements;
        var start = body.ElementAt(body.Count - 2);
        if (shape == "machine")
        {
            body.InsertAfter(body.First(), new VariableDeclarationStatement(RefType(new SimpleType(f.Machine.Name)),
                "alias", ByRef(Id("m"))));
            ((MemberReferenceExpression)f.Start.Target).Target = Id("alias");
            ((MemberReferenceExpression)((AssignmentExpression)body.OfType<ExpressionStatement>().First().Expression).Left)
                .Target = Id("alias");
        }
        else if (shape is "this" or "outer-member")
        {
            Expression owner = new ThisReferenceExpression();
            if (shape == "outer-member") owner = Member(owner, "m");
            f.Start.Target = Member(owner, "<>t__builder");
            f.Task.Target = f.Start.Target.Clone();
        }
        else
        {
            var type = RefType(f.BuilderType);
            type.HasReadOnlySpecifier = shape == "readonly";
            var slot = shape == "unbound" ? Id("other") : f.Start.Target.Clone();
            if (shape == "wrapped") slot = UnsafeAs(slot, f.BuilderType, f.BuilderType);
            var first = new VariableDeclarationStatement(type, "r", ByRef(slot));
            var next = shape == "value-copy"
                ? new VariableDeclarationStatement(f.BuilderType, "s", Id("r"))
                : new VariableDeclarationStatement(RefType(new SimpleType("var")), "s", ByRef(Id("r")));
            body.InsertBefore(start, first);
            body.InsertBefore(start, next);
            f.Start.Target = Id("s");
        }
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("field", "unsafe-as")]
    [InlineData("local", "unsafe-as")]
    [InlineData("task-only", "unsafe-as")]
    [InlineData("start-only", "unsafe-as")]
    [InlineData("foreign", "factory-start-receiver")]
    [InlineData("unresolved", "factory-start-receiver")]
    [InlineData("source", "factory-start-receiver")]
    [InlineData("destination", "factory-start-receiver")]
    [InlineData("direction", "factory-start-receiver")]
    [InlineData("extra-arg", "factory-start-receiver")]
    [InlineData("effect", "factory-start-receiver")]
    [InlineData("other-field", "factory-task-return")]
    [InlineData("split", "factory-task-return")]
    [InlineData("unproven-path", "factory-start-receiver")]
    public void UnsafeAsRequiresRuntimeIdentityAndExactStorage(string shape, string expected)
    {
        var f = new Fixture(localBuilder: shape is "local" or "split", sanitized: true);
        var start = UnsafeAs(f.Start.Target.Clone(), f.BuilderType, f.BuilderType);
        var task = UnsafeAs(f.Task.Target.Clone(), f.BuilderType, f.BuilderType);
        var method = (MemberReferenceExpression)start.Target;
        var reference = (DirectionExpression)start.Arguments.Single();
        switch (shape)
        {
            case "foreign": method.Target = new TypeReferenceExpression(Bcl("Other.Unsafe")); break;
            case "unresolved": method.Target = Id("Unsafe"); break;
            case "source": method.TypeArguments.First().ReplaceWith(Bcl("Other.Builder")); break;
            case "destination": method.TypeArguments.Last().ReplaceWith(Bcl("Other.Builder")); break;
            case "direction": reference.ReplaceWith(reference.Expression.Clone()); break;
            case "extra-arg": start.Arguments.Add(Call(Id("Other"), "Work")); break;
            case "effect": reference.Expression = Call(Id("Other"), "Work"); break;
            case "other-field": ((DirectionExpression)task.Arguments.Single()).Expression = Member(Id("other"), "__t__builder"); break;
            case "split": ((DirectionExpression)task.Arguments.Single()).Expression = Member(Id("m"), "__t__builder"); break;
            case "unproven-path": reference.Expression = Member(reference.Expression.Clone(), "inner"); break;
        }
        if (shape != "task-only") f.Start.Target = start;
        if (shape != "start-only") f.Task.Target = task;
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("first", "unsafe-as")]
    [InlineData("slot", "factory-start-receiver")]
    public void InteriorReferenceRequiresOffsetZero(string fieldName, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var builder = compilation.FindType(typeof(SecondFieldHolderFixture));
        var field = builder.GetFields(x => x.Name == fieldName).Single();
        var f = new Fixture();
        var type = new SimpleType(builder.Name);
        type.AddAnnotation(new TypeResolveResult(builder));
        f.Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType = type;
        f.Factory.Body!.Descendants.OfType<TypeReferenceExpression>().Single().Type = type.Clone();
        var part = Member(f.Start.Target.Clone(), fieldName);
        part.AddAnnotation(new MemberResolveResult(null, field));
        var source = new TypeSystemAstBuilder().ConvertType(field.ReturnType);
        source.AddAnnotation(new TypeResolveResult(field.ReturnType));
        f.Start.Target = UnsafeAs(part, source, type.Clone());
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("defaults", "inert")]
    [InlineData("discards", "inert")]
    [InlineData("unknown-field", "factory-extra-statement:store")]
    [InlineData("wrong-default", "factory-extra-statement:store")]
    [InlineData("volatile", "factory-extra-statement:discard")]
    [InlineData("late-default", "factory-extra-statement:store")]
    [InlineData("reset-builder", "factory-builder-store")]
    [InlineData("reset-state", "factory-state-store")]
    [InlineData("reset-copy", "factory-copy-store")]
    [InlineData("effect", "factory-extra-statement:discard")]
    [InlineData("shadowed", "factory-extra-statement:discard")]
    [InlineData("property", "factory-extra-statement:discard")]
    [InlineData("other-root", "factory-extra-statement:discard")]
    public void OnlyInertDiscardsAndFreshFieldDefaultsAreRedundant(string shape, string expected)
    {
        var f = new Fixture();
        var body = f.Factory.Body!.Statements;
        var start = body.ElementAt(body.Count - 2);
        Expression Slot(string name) => Member(Id("m"), name);
        ExpressionStatement Clear(string name, AstType? type = null) =>
            Store(Slot(name), type is null ? new DefaultValueExpression() : new DefaultValueExpression(type));
        ExpressionStatement Discard(Expression value) => Store(Id("_"), value);
        switch (shape)
        {
            case "defaults":
                body.InsertAfter(body.First(), Clear("<>t__builder", f.BuilderType));
                body.InsertAfter(body.First(), Clear("<>1__state", new PrimitiveType("int")));
                body.InsertBefore(start, Clear("<>u__1"));
                break;
            case "discards":
                body.InsertBefore(body.First(), Discard(Id("input")));
                body.InsertBefore(start, Discard(Id("m")));
                body.InsertBefore(start, Discard(Slot("<>1__state")));
                body.InsertBefore(start, Discard(ByRef(Slot("<>t__builder"))));
                break;
            case "unknown-field": body.InsertBefore(start, Clear("unknown")); break;
            case "wrong-default": body.InsertBefore(start, Clear("<>u__1", new PrimitiveType("int"))); break;
            case "volatile":
                f.Machine.Members.OfType<FieldDeclaration>().First().Modifiers |= Modifiers.Volatile;
                body.InsertAfter(body.First(), Discard(Slot("<>1__state")));
                break;
            case "late-default": body.InsertAfter(start, Clear("<>u__1")); break;
            case "reset-builder": body.InsertBefore(start, Clear("<>t__builder")); break;
            case "reset-state": body.InsertBefore(start, Clear("<>1__state")); break;
            case "reset-copy": body.InsertBefore(start, Clear("input")); break;
            case "effect": body.InsertBefore(start, Discard(Call(Id("Other"), "Work"))); break;
            case "shadowed":
                f.Outer.Members.Add(Field("_", new PrimitiveType("object")));
                body.InsertBefore(start, Discard(Id("m")));
                break;
            case "property": body.InsertBefore(start, Discard(Member(Slot("<>t__builder"), "Task"))); break;
            case "other-root": body.InsertBefore(start, Discard(Member(Id("other"), "<>t__builder"))); break;
        }
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("permuted", "field")]
    [InlineData("duplicate", "factory-copy-store")]
    [InlineData("wrong", "factory-copy-store")]
    [InlineData("missing-this", "factory-copy-store")]
    [InlineData("wrong-this", "factory-copy-store")]
    [InlineData("duplicate-parameter", "factory-parameter-copy-mismatch:parameter-name")]
    public void CopiesAreAnExactUnorderedMappingIncludingOuterThis(string shape, string expected)
    {
        var f = new Fixture(capture: true);
        var body = f.Factory.Body!.Statements;
        var capture = body.ElementAt(2);
        var type = f.Factory.Parameters.Single().Type!;
        f.Factory.Parameters.Add(new ParameterDeclaration { Name = "other", Type = type.Clone() });
        f.Machine.Members.Add(Field("<>3__other", type.Clone()));
        var store = Store(Member(Id("m"), "<>3__other"), Id(shape == "wrong" ? "input" : "other"));
        body.InsertAfter(body.First(), store);
        body.InsertAfter(store, body.ElementAt(5).Detach());
        switch (shape)
        {
            case "duplicate": body.InsertAfter(store, (Statement)store.Clone()); break;
            case "missing-this": capture.Remove(); break;
            case "wrong-this": ((AssignmentExpression)((ExpressionStatement)capture).Expression).Right = Id("other"); break;
            case "duplicate-parameter": f.Factory.Parameters.Last().Name = "input"; break;
        }
        CheckFactory(f, expected);
    }

    [Theory]
    [InlineData("generic", false, false)]
    [InlineData("generic", true, true)]
    [InlineData("task", true, false)]
    [InlineData("void", false, false)]
    [InlineData("custom", true, false)]
    public void RebuildsOneAwaitAndCompiles(string kind, bool localBuilder, bool capture)
    {
        var f = new Fixture(kind, localBuilder, capture, sanitized: kind == "task");
        var reasons = new List<string>();
        var prior = Hits("async:applied");
        Assert.Equal(1, AsyncTransform.Apply(f.Tree, (_, reason) => reasons.Add(reason)));
        Assert.Empty(reasons);
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits("async:applied"));
        Assert.Null(f.Machine.Parent);
        var output = Render(f.Tree);
        Assert.Contains("async ", output);
        Assert.Single(f.Factory.Body!.Descendants.OfType<UnaryOperatorExpression>(), u => u.Operator == UnaryOperatorType.Await);
        Assert.DoesNotContain("NativeIntrinsics", output);
        Assert.DoesNotContain("GetResult", output);
        Assert.DoesNotContain("builder", output);
        Assert.Contains(capture ? "await Fetch(input)" : "await input", output);
        if (capture)
        {
            Assert.Contains("return result + result2;", output);
            Assert.Single(f.Factory.Body.Descendants.OfType<InvocationExpression>());
        }
        CompileFixups.Apply(f.Tree);
        NonAssignableStoreDropper.Apply(f.Tree);
        CompileFixups.ApplyLateCleanups(f.Tree);
        output = Render(f.Tree);
        Assert.DoesNotContain("NativeIntrinsics", output);
        Assert.Contains("await ", output);
        if (kind != "custom")
        {
            var gate = CompileGate.Check(new Dictionary<string, string> { ["Recovered.cs"] = output }, langVersion: "5");
            Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(output)));
        }
    }

    [Fact]
    public void ClassFactoryAndResolvedGenericTaskProtocol()
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var f = new Fixture();
        f.Machine.ClassType = ClassType.Class;
        f.Factory.Body!.Descendants.OfType<DefaultValueExpression>().Single().ReplaceWith(
            new ObjectCreateExpression(new SimpleType(f.Machine.Name)));
        var awaiter = compilation.FindType(typeof(System.Runtime.CompilerServices.TaskAwaiter<int>));
        var builder = compilation.FindType(typeof(System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int>));
        var task = compilation.FindType(typeof(Task<int>));
        var fields = f.Machine.Members.OfType<FieldDeclaration>().ToArray();
        fields[1].ReturnType.AddAnnotation(new TypeResolveResult(builder));
        fields[2].ReturnType.AddAnnotation(new TypeResolveResult(awaiter));
        f.Factory.ReturnType.AddAnnotation(new TypeResolveResult(task));
        f.Acquire.AddAnnotation(new ResolveResult(awaiter));
        ((MemberReferenceExpression)f.Acquire.Target).Target.AddAnnotation(new ResolveResult(task));
        var reasons = new List<string>();
        Assert.Equal(0, AsyncTransform.Apply(f.Tree, LanguageVersion.CSharp4, (_, reason) => reasons.Add(reason)));
        Assert.Equal("langversion", Assert.Single(reasons));
        reasons.Clear();
        var count = AsyncTransform.Apply(f.Tree, LanguageVersion.CSharp5, (_, reason) => reasons.Add(reason));
        Assert.Empty(reasons);
        Assert.Equal(1, count);
        Assert.Contains("await input", Render(f.Tree));
    }

    [Fact]
    public void SwitchDispatchOnTheStateFieldResumesOnlyOnZero()
    {
        var f = new Fixture();
        f.Move.Statements.First().Remove();
        var dispatch = new SwitchStatement { Expression = Member(new ThisReferenceExpression(), "<>1__state") };
        foreach (var block in new[] { f.Resume, f.Fresh })
        {
            var section = new SwitchSection();
            section.CaseLabels.Add(block == f.Resume ? new CaseLabel(new PrimitiveExpression(0)) : new CaseLabel());
            foreach (var st in block.Statements.ToArray()) section.Statements.Add(st.Detach());
            section.Statements.Add(new BreakStatement());
            dispatch.SwitchSections.Add(section);
        }
        f.Guard.TryBlock.Statements.First().ReplaceWith(dispatch);
        Assert.Equal(1, AsyncTransform.Apply(f.Tree));
        Assert.Contains("await input", Render(f.Tree));
    }

    [Theory]
    [InlineData("valid", null)]
    [InlineData("different-builder", "factory-task-return")]
    [InlineData("extra-store", "factory-extra-statement:store")]
    [InlineData("missing-catch", "completion:no-setexception")]
    [InlineData("residue", "plumbing-residue")]
    public void BuilderBeforeDefaultStructStillRequiresTheFullProtocol(string shape, string? decline)
    {
        var f = new Fixture(localBuilder: true);
        var factory = f.Factory.Body!.Statements;
        factory.InsertBefore(factory.First(), factory.ElementAt(1).Detach());
        if (shape == "different-builder")
            f.Factory.Body.Descendants.OfType<MemberReferenceExpression>().Single(m => m.MemberName == "Start")
                .Target = Member(Id("m"), "<>t__builder");
        if (shape == "extra-store")
            factory.InsertBefore(factory.Last(), Store(Member(Id("m"), "<>u__1"), new DefaultValueExpression()));
        if (shape == "missing-catch") f.Guard.CatchClauses.Clear();
        if (shape == "residue")
            f.Fresh.Statements.InsertBefore(f.Fresh.Statements.First(), new ExpressionStatement(
                new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"), new PrimitiveExpression("lost"))));

        var before = Render(f.Tree);
        var reasons = new List<string>();
        var proven = Hits("async:factory:proven:builder-first");
        var applied = AsyncTransform.Apply(f.Tree, (_, reason) => reasons.Add(reason));
        Assert.Equal(proven + (ShapeCounters.Enabled && shape is "valid" or "missing-catch" or "residue" ? 1 : 0),
            Hits("async:factory:proven:builder-first"));
        if (decline is not null)
        {
            Assert.Equal(decline, Assert.Single(reasons));
            Assert.Equal(0, applied);
            Assert.Equal(before, Render(f.Tree));
            return;
        }
        Assert.Equal(1, applied);
        Assert.Empty(reasons);
        var output = Render(f.Tree);
        Assert.Contains("await input", output);
        Assert.DoesNotContain("NativeIntrinsics", output);
        var gate = CompileGate.Check(new Dictionary<string, string> { ["Recovered.cs"] = output }, langVersion: "9.0");
        Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(output)));
    }

    [Fact]
    public void CountsMissingCatchEvenWhenTheBuilderReceiverAlreadyBlocksReconstruction()
    {
        var f = new Fixture();
        f.Machine.Members.OfType<MethodDeclaration>().Last().Body!.Add(new ExpressionStatement(
            Call(Call(Id("Unsafe"), "As", Id("<>t__builder")), "SetStateMachine", Id("machine"))));
        f.Guard.CatchClauses.Clear();
        var before = Render(f.Tree);
        var candidates = Hits("async:candidate");
        var receivers = Hits("async:declined:set-state-machine:receiver");
        var missing = Hits("async:bcl-builder:no-catch");
        var increment = ShapeCounters.Enabled ? 1 : 0;
        Assert.Equal(0, AsyncTransform.Apply(f.Tree));
        Assert.Equal(candidates + increment, Hits("async:candidate"));
        Assert.Equal(receivers + increment, Hits("async:declined:set-state-machine:receiver"));
        Assert.Equal(missing + increment, Hits("async:bcl-builder:no-catch"));
        Assert.Equal(before, Render(f.Tree));
    }

    [Theory]
    [InlineData("unsafe-as-builder", true)]
    [InlineData("unsafe-as-core", true)]
    [InlineData("unsafe-as-other", false)]
    [InlineData("native-identity", true)]
    [InlineData("native-zero-identity", false)]
    [InlineData("native-wrong-builder", false)]
    [InlineData("native-wrong-operand", false)]
    public void SetStateMachinePlumbingRequiresReceiverAndIdentityProof(string shape, bool applies)
    {
        var custom = shape.StartsWith("native", StringComparison.Ordinal);
        var f = new Fixture(custom ? "custom" : "generic", localBuilder: true);
        var set = f.Machine.Members.OfType<MethodDeclaration>().Last();
        Expression UnsafeAs(AstType destination, Expression reference)
        {
            var member = Member(Id("Unsafe"), "As");
            member.TypeArguments.Add(new SimpleType("object"));
            member.TypeArguments.Add(destination);
            return new InvocationExpression(member, new DirectionExpression(FieldDirection.Ref, reference));
        }
        Expression Intrinsic(string name, params Expression[] args) =>
            Call(Id("NativeIntrinsics"), name, args);
        Expression Reinterpret(Expression value)
        {
            var member = Member(Id("NativeIntrinsics"), "Reinterpret");
            member.TypeArguments.Add(new PrimitiveType("long"));
            return new InvocationExpression(member, value);
        }
        var builderField = "<>t__builder";
        set.Body = new BlockStatement
        {
            new ExpressionStatement(shape switch
            {
                "unsafe-as-builder" => Call(UnsafeAs(
                    Bcl("System.Runtime.CompilerServices.AsyncTaskMethodBuilder", true),
                    Member(Member(Id(builderField), "m_coreState"), "m_stateMachine")), "SetStateMachine", Id("machine")),
                "unsafe-as-core" => Call(UnsafeAs(
                    Bcl("System.Runtime.CompilerServices.AsyncMethodBuilderCore"),
                    Member(Member(Id(builderField), "m_coreState"), "m_stateMachine")), "SetStateMachine", Id("machine")),
                "unsafe-as-other" => Call(UnsafeAs(
                    Bcl("Other.Builder"),
                    Member(Member(Id(builderField), "m_coreState"), "m_stateMachine")), "SetStateMachine", Id("machine")),
                _ => Intrinsic("CallNative", new PrimitiveExpression("sub_0"),
                    Reinterpret(Member(Id(builderField), "runner")),
                    Reinterpret(Id(shape == "native-wrong-operand" ? "other" : "machine")),
                    shape == "native-zero-identity"
                        ? new PrimitiveExpression(0L)
                        : Intrinsic("Asm", new PrimitiveExpression(
                            (shape == "native-wrong-builder" ? "Other.OtherBuilder<int>" : "Other.CustomBuilder<int>")
                            + "::SetStateMachine_RuntimeMethod")),
                    new PrimitiveExpression(0L)),
            }),
        };
        var before = Render(f.Tree);
        var reasons = new List<string>();
        Assert.Equal(applies ? 1 : 0, AsyncTransform.Apply(f.Tree, (_, reason) => reasons.Add(reason)));
        if (applies)
        {
            Assert.Empty(reasons);
            Assert.Contains("await input", Render(f.Tree));
        }
        else
        {
            Assert.StartsWith("set-state-machine:", Assert.Single(reasons));
            Assert.Equal(before, Render(f.Tree));
        }
    }

    [Theory]
    [InlineData("iterator", null)]
    [InlineData("interface", "machine-shape:interface")]
    [InlineData("set-machine", "set-state-machine:body")]
    [InlineData("builder", "factory-builder-create")]
    [InlineData("awaiter", "await-pairing:getawaiter")]
    [InlineData("no-awaiter", "awaiter-field:none")]
    [InlineData("multiple", "awaiter-field:unused")]
    [InlineData("index", "awaiter-field:wrong-index")]
    [InlineData("awaiter-type", "awaiter-field:type")]
    [InlineData("missing", "factory-not-found")]
    [InlineData("signature", "factory-signature")]
    [InlineData("declaration", "factory-machine-allocation")]
    [InlineData("extra", "factory-extra-statement:call")]
    [InlineData("copy", "factory-copy-store")]
    [InlineData("copy-type", "factory-parameter-copy-mismatch:type")]
    [InlineData("parameter", "factory-parameter-copy-mismatch:identity")]
    [InlineData("no-start", "factory-start-call")]
    [InlineData("wrong-start", "factory-start-arg")]
    [InlineData("start-receiver", "factory-start-receiver")]
    [InlineData("duplicate-create", "factory-builder-store")]
    [InlineData("local", "factory-builder-local")]
    [InlineData("factory-state", "factory-state-store")]
    [InlineData("return", "factory-task-return")]
    [InlineData("return-type", "builder-return-mismatch")]
    [InlineData("state", "dispatch")]
    [InlineData("second-state", "dispatch")]
    [InlineData("get", "await-pairing:getawaiter")]
    [InlineData("wrong-task", "await-pairing:getawaiter")]
    [InlineData("awaiter-initializer", "await-pairing:getawaiter")]
    [InlineData("configured", "await-pairing:getawaiter")]
    [InlineData("gate", "await-pairing:iscompleted")]
    [InlineData("builder-receiver", "await-pairing:builder-receiver")]
    [InlineData("slow", "await-pairing:slow-path")]
    [InlineData("resume", "await-pairing:resume")]
    [InlineData("escape", "await-pairing:awaiter-escapes")]
    [InlineData("twice", "await-pairing:getresult")]
    [InlineData("exception", "completion:no-setexception")]
    [InlineData("catch", "completion:no-setexception")]
    [InlineData("result", "completion:no-setresult")]
    [InlineData("result-type", "completion:partial")]
    [InlineData("awaiter-escape", "await-pairing:awaiter-escapes")]
    [InlineData("partial", "completion:partial")]
    [InlineData("outside-effect", "completion:partial")]
    [InlineData("wrong-exception", "completion:no-setexception")]
    [InlineData("extra-builder", "completion:extra-builder-call")]
    [InlineData("read", "hoisted-read-before-store")]
    [InlineData("residue", "plumbing-residue")]
    [InlineData("this", "plumbing-residue")]
    [InlineData("language", "langversion")]
    public void IncompleteProofPreservesEntireTree(string mutation, string? expected)
    {
        var f = new Fixture(localBuilder: mutation == "read", capture: mutation == "read");
        var factory = f.Factory.Body!.Statements;
        var core = f.Guard.TryBlock;
        var fields = f.Machine.Members.OfType<FieldDeclaration>().ToArray();
        var gate = (IfElseStatement)f.Fresh.Statements.Last();
        switch (mutation)
        {
            case "iterator": f.Machine.Members.Add(Field("<>2__current", new PrimitiveType("object"))); break;
            case "interface": f.Machine.BaseTypes.Clear(); break;
            case "set-machine": f.Machine.Members.OfType<MethodDeclaration>().Last().Body!.Add(new ExpressionStatement(Call(Id("Other"), "Work"))); break;
            case "builder": fields[1].ReturnType = Bcl("Other.AsyncTaskMethodBuilder", true); break;
            case "awaiter": fields[2].ReturnType = Bcl("Other.TaskAwaiter", true); break;
            case "no-awaiter": fields[2].Remove(); break;
            case "multiple": f.Machine.Members.Add(Field("<>u__2", fields[2].ReturnType.Clone())); break;
            case "index": fields[2].Variables.Single().Name = "__u__2"; break;
            case "awaiter-type": fields[2].ReturnType = new PrimitiveType("int"); break;
            case "missing": f.Factory.Name = "Gone"; break;
            case "signature": f.Factory.Parameters.Single().ParameterModifier = ReferenceKind.Ref; break;
            case "declaration": ((VariableDeclarationStatement)factory.First()).Type = new SimpleType("Other"); break;
            case "extra": factory.InsertBefore(factory.Last(), new ExpressionStatement(Call(Id("Other"), "Work"))); break;
            case "copy": factory.ElementAt(2).Remove(); break;
            case "copy-type": f.Factory.Parameters.Single().Type = new PrimitiveType("int"); break;
            case "parameter": f.Factory.Parameters.Single().Name = "other"; break;
            case "no-start": factory.ElementAt(4).Remove(); break;
            case "wrong-start": factory.SelectMany(s => s.Descendants).OfType<DirectionExpression>().Single().Expression = Id("other"); break;
            case "start-receiver": f.Factory.Body.Descendants.OfType<MemberReferenceExpression>().Single(m => m.MemberName == "Start")
                .Target = Id("other"); break;
            case "duplicate-create": factory.InsertAfter(factory.First(), (Statement)factory.ElementAt(1).Clone()); break;
            case "local": factory.InsertAfter(factory.ElementAt(1), new VariableDeclarationStatement(
                fields[1].ReturnType.Clone(), "b", Id("other"))); break;
            case "factory-state": factory.ElementAt(3).Remove(); break;
            case "return": ((ReturnStatement)factory.Last()).Expression = Id("input"); break;
            case "return-type": ((MemberType)f.Factory.ReturnType).TypeArguments.Single().ReplaceWith(new PrimitiveType("long")); break;
            case "state": ((AssignmentExpression)((ExpressionStatement)f.Slow.Statements.First()).Expression).Right = Id("next"); break;
            case "second-state": f.Slow.Add(Store(Id("<>1__state"), new PrimitiveExpression(1))); break;
            case "get": f.Acquire.Arguments.Add(Id("arg")); break;
            case "wrong-task":
                fields[3].ReturnType = Bcl("System.Threading.Tasks.Task");
                f.Factory.Parameters.Single().Type = Bcl("System.Threading.Tasks.Task");
                break;
            case "awaiter-initializer":
                var declaration = (VariableDeclarationStatement)f.Move.Statements.ElementAt(1);
                declaration.Variables.Single().Initializer = Call(Id("Other"), "Work");
                f.Fresh.Statements.InsertBefore(f.Fresh.Statements.First(), declaration.Detach());
                break;
            case "configured": ((MemberReferenceExpression)f.Acquire.Target).Target = Call(Id("input"), "ConfigureAwait", new PrimitiveExpression(false)); break;
            case "gate": gate.Condition = Id("completed"); break;
            case "builder-receiver": ((MemberReferenceExpression)f.Schedule.Target).Target = Call(Id("Unsafe"), "As", Id("<>t__builder")); break;
            case "slow": f.Schedule.Arguments.First().ReplaceWith(Id("a")); break;
            case "resume": f.Resume.Statements.First().Remove(); break;
            case "escape": core.Add(new ExpressionStatement(Call(Id("Other"), "Save", Id("<>u__1")))); break;
            case "twice": core.Add(new ExpressionStatement(Call(Id("a"), "GetResult"))); break;
            case "exception": f.Guard.CatchClauses.Clear(); break;
            case "catch": f.Guard.CatchClauses.Single().Body.Add(new ExpressionStatement(Call(Id("Other"), "Work"))); break;
            case "result": f.Complete.Arguments.Clear(); break;
            case "result-type": f.Complete.Arguments.Single().ReplaceWith(Id("input")); break;
            case "awaiter-escape": core.Add(new ExpressionStatement(Call(Id("Other"), "Save", Id("a")))); break;
            case "outside-effect": f.Complete.Arguments.Single().ReplaceWith(Call(Id("Other"), "Work")); break;
            case "wrong-exception": f.Guard.CatchClauses.Single().Body.Descendants.OfType<InvocationExpression>().Single()
                .Arguments.Single().ReplaceWith(Id("other")); break;
            case "partial": core.Add(new ReturnStatement()); break;
            case "extra-builder": core.Add(new ExpressionStatement(Call(Id("<>t__builder"), "Work"))); break;
            case "read": f.Fresh.Statements.First().Remove(); break;
            case "residue": core.Add(new ExpressionStatement(new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"), new PrimitiveExpression("lost")))); break;
            case "this": core.Add(new ExpressionStatement(Call(new ThisReferenceExpression(), "Work"))); break;
            case "language": break;
            default: throw new ArgumentOutOfRangeException(nameof(mutation));
        }
        var before = Render(f.Tree);
        var reasons = new List<string>();
        var key = "async:declined:" + expected;
        var prior = Hits(key);
        Assert.Equal(0, AsyncTransform.Apply(f.Tree, AstWalk.ScanFlags(f.Tree), (_, reason) => reasons.Add(reason),
            allowAsyncSyntax: mutation != "language"));
        if (expected is null) Assert.Empty(reasons);
        else Assert.Equal(expected, Assert.Single(reasons));
        Assert.Equal(prior + (expected is not null && ShapeCounters.Enabled ? 1 : 0), Hits(key));
        Assert.Equal(before, Render(f.Tree));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void KeepsReferencedMachineWithoutChangingCallSites(bool external)
    {
        var f = new Fixture();
        var references = new HashSet<string>();
        if (external) references.Add("Owner/<Run>d__1");
        else f.Outer.Members.Add(new MethodDeclaration
        {
            Name = "Create", ReturnType = new PrimitiveType("object"),
            Body = new BlockStatement { new ReturnStatement(new ObjectCreateExpression(new SimpleType(f.Machine.Name))) },
        });
        var reasons = new List<string>();
        Assert.Equal(1, AsyncTransform.Apply(f.Tree, AstWalk.ScanFlags(f.Tree), (_, r) => reasons.Add(r), references));
        Assert.Contains("retained", Assert.Single(reasons));
        Assert.Same(f.Outer, f.Machine.Parent);
        Assert.True(f.Factory.Modifiers.HasFlag(Modifiers.Async));
    }

    [Fact]
    public void SwitchLeavesMachineAlone()
    {
        var f = new Fixture();
        var before = Render(f.Tree);
        var old = Environment.GetEnvironmentVariable(EnvSwitches.NoAsyncReconstruction);
        try
        {
            Environment.SetEnvironmentVariable(EnvSwitches.NoAsyncReconstruction, "1");
            Assert.Equal(0, AsyncTransform.Apply(f.Tree, (_, _) => Assert.Fail("Unexpected report")));
            Assert.Equal(before, Render(f.Tree));
        }
        finally { Environment.SetEnvironmentVariable(EnvSwitches.NoAsyncReconstruction, old); }
    }
}
