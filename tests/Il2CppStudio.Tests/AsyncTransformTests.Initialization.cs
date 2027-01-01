using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    private static AssignmentExpression FactoryStore(Fixture f, string field) =>
        f.Factory.Body!.Descendants.OfType<AssignmentExpression>().Single(s =>
            s.Left is MemberReferenceExpression target && target.MemberName == field);

    private static void Counted(string key, Action test)
    {
        var prior = Hits(key);
        test();
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
    }

    [Theory]
    [InlineData("duplicate", "duplicate-state")]
    [InlineData("clear", "awaiter-clear")]
    [InlineData("default", "hoisted-default")]
    [InlineData("typed", "hoisted-default")]
    [InlineData("literal", "hoisted-literal")]
    [InlineData("unused", "hoisted-literal")]
    public void FreshWritesPreserveLocalInitializers(string form, string variant)
    {
        var f = new Fixture(capture: true);
        var body = f.Factory.Body!.Statements;
        var start = body.ElementAt(body.Count - 2);
        var field = form switch { "duplicate" => "<>1__state", "clear" => "<>u__1", _ => "<result>5__1" };
        Expression value = form switch
        {
            "duplicate" => new PrimitiveExpression(-1),
            "literal" or "unused" => new PrimitiveExpression(19),
            "typed" => new DefaultValueExpression(new PrimitiveType("int")),
            _ => new DefaultValueExpression(),
        };
        body.InsertBefore(start, Store(Member(Id("m"), field), value));
        f.Fresh.Statements.First().Remove();
        if (form is "duplicate" or "clear" or "unused") f.Complete.Arguments.Single().ReplaceWith(Id("result"));
        Counted("async:factory:variant:" + variant, () => CheckFactory(f, form == "clear" ? "inert" : "field"));
        if (field == "<result>5__1")
        {
            var output = Render(f.Tree);
            Assert.Contains(variant == "hoisted-default" ? "int result2 = default(int);" : "int result2 = 19;", output);
            if (form != "unused") Assert.Contains("return result + result2;", output);
        }
    }

    [Theory]
    [InlineData("late", "store", "awaiter", "default")]
    [InlineData("state", "store", "state", "literal")]
    [InlineData("copy", "store", "copy", "parameter")]
    [InlineData("outer", "store", "outer", "this")]
    [InlineData("builder", "store", "builder", "create")]
    [InlineData("unknown", "store", "unknown", "literal")]
    [InlineData("read", "store", "hoisted", "member")]
    [InlineData("overwrite", "store", "hoisted", "literal")]
    [InlineData("mismatch", "store", "hoisted", "default")]
    [InlineData("effect", "store", "hoisted", "call")]
    [InlineData("scratch", "store", "local-alias", "call")]
    [InlineData("local", "local-declaration", "local-alias", "member")]
    [InlineData("discard", "discard", "discard", "call")]
    public void ExtraStatementBreakdownIsDiagnosticOnly(string form, string kind, string destination, string rhs)
    {
        var f = new Fixture(capture: true);
        var body = f.Factory.Body!.Statements;
        var start = body.ElementAt(body.Count - 2);
        var last = body.Last();
        Expression Slot(string field) => Member(Id("m"), field);
        Expression Saved() => Slot("<result>5__1");
        var effect = Call(Id("Other"), "Work");
        switch (form)
        {
            case "late": body.InsertBefore(last, Store(Slot("<>u__1"), new DefaultValueExpression())); break;
            case "state": body.InsertBefore(last, Store(Slot("<>1__state"), new PrimitiveExpression(-1))); break;
            case "copy": body.InsertBefore(last, Store(Slot("input"), Id("input"))); break;
            case "outer": body.InsertBefore(last, Store(Slot("<>4__this"), new ThisReferenceExpression())); break;
            case "builder": body.InsertBefore(last, Store(Slot("<>t__builder"), Call(new TypeReferenceExpression(f.BuilderType), "Create"))); break;
            case "unknown": body.InsertBefore(start, Store(Slot("spare"), new PrimitiveExpression(1))); break;
            case "read": body.InsertBefore(start, Store(Saved(), Member(Id("x"), "P"))); break;
            case "overwrite":
                body.InsertBefore(start, Store(Saved(), new PrimitiveExpression(2)));
                body.InsertBefore(start, Store(Saved(), new PrimitiveExpression(3)));
                break;
            case "mismatch": body.InsertBefore(start, Store(Saved(), new DefaultValueExpression(new PrimitiveType("long")))); break;
            case "effect": body.InsertBefore(start, Store(Saved(), effect)); break;
            case "scratch":
                body.InsertBefore(start, new VariableDeclarationStatement(new PrimitiveType("int"), "v"));
                body.InsertBefore(start, Store(Id("v"), effect));
                break;
            case "local": body.InsertBefore(start, new VariableDeclarationStatement(new SimpleType("var"), "v", Member(Id("x"), "P"))); break;
            case "discard": body.InsertBefore(start, Store(Id("_"), effect)); break;
        }
        var prefix = "async:factory:extra:" + kind;
        Counted(prefix + ":destination:" + destination, () =>
            Counted(prefix + ":rhs:" + rhs, () =>
                Counted(prefix + ":pair:" + destination + ":" + rhs, () =>
                    CheckDecline(f, "factory-extra-statement:" + kind))));
    }

    [Theory]
    [InlineData("chain", "inert")]
    [InlineData("split", "inert")]
    [InlineData("renamed", "inert")]
    [InlineData("effect", "factory-extra-statement:local-declaration")]
    [InlineData("mismatch", "factory-extra-statement:local-declaration")]
    [InlineData("shadow", "factory-extra-statement:local-declaration")]
    [InlineData("unassigned", "factory-copy-store")]
    [InlineData("wrong", "factory-copy-store")]
    [InlineData("reassigned", "factory-copy-store")]
    [InlineData("replaced", "factory-extra-statement:store")]
    public void ValueAliasesRetainTheActualParameterSlot(string form, string expected)
    {
        var f = new Fixture();
        var body = f.Factory.Body!.Statements;
        var store = FactoryStore(f, "input");
        var before = (Statement)store.Parent!;
        var parameter = f.Factory.Parameters.Single();
        var type = parameter.Type!;
        if (form == "renamed") parameter.Name = "argument";
        if (form is "wrong" or "reassigned")
        {
            f.Machine.Members.Add(Field("second", type.Clone()));
            f.Factory.Parameters.Add(new ParameterDeclaration { Name = "second", Type = type.Clone() });
            body.InsertBefore(before, Store(Member(Id("m"), "second"), Id("second")));
        }
        var source = Id(form == "wrong" ? "second" : parameter.Name!);
        body.InsertBefore(before, new VariableDeclarationStatement(form == "mismatch" ? new PrimitiveType("object") : type.Clone(),
            form == "shadow" ? "input" : "v", form == "effect" ? Call(Id("Other"), "Read", source) : source));
        body.InsertBefore(before, new VariableDeclarationStatement(form is "split" or "unassigned" ? type.Clone() : new SimpleType("var"),
            "w", form is "split" or "unassigned" ? null : Id("v")));
        if (form == "split") body.InsertBefore(before, Store(Id("w"), Id("v")));
        if (form == "reassigned") body.InsertBefore(before, Store(Id("w"), Id("second")));
        if (form == "replaced") body.InsertBefore(before, Store(Id("w"), Call(Id("Other"), "Read")));
        store.Right = Id("w");
        if (expected == "inert") Counted("async:factory:variant:parameter-alias", () => CheckFactory(f, expected));
        else CheckDecline(f, expected);
    }

    [Theory]
    [InlineData("missing")]
    [InlineData("extra")]
    [InlineData("hoisted-not-copy")]
    public void ParameterCountIsClassifiedWithoutGuessing(string reason)
    {
        var f = new Fixture();
        var type = f.Factory.Parameters.Single().Type!;
        if (reason == "extra") f.Machine.Members.Add(Field("other", type.Clone()));
        else if (reason == "missing") f.Factory.Parameters.Add(new ParameterDeclaration { Name = "absent", Type = type.Clone() });
        else f.Machine.Members.OfType<FieldDeclaration>().ElementAt(3).Variables.Single().Name = "<input>5__1";
        Counted("async:factory:copies:count:" + reason, () => CheckDecline(f, "factory-parameter-copy-mismatch:count"));
    }

    [Theory]
    [InlineData("qualified", "field")]
    [InlineData("renamed", "field")]
    [InlineData("alias", "inert")]
    [InlineData("unsafe", "inert")]
    [InlineData("left", "field")]
    [InlineData("foreign", "factory-copy-store")]
    [InlineData("wrong", "factory-parameter-copy-mismatch:outer-type")]
    [InlineData("ambiguous", "factory-parameter-copy-mismatch:outer-this")]
    [InlineData("unknown", "factory-copy-store")]
    [InlineData("nonzero", "factory-copy-store")]
    public void CaptureRequiresEnclosingTypeAndInstanceIdentity(string form, string expected)
    {
        var f = new Fixture(capture: true);
        var field = f.Machine.Members.OfType<FieldDeclaration>().ElementAt(4);
        var store = FactoryStore(f, "<>4__this");
        if (form is "renamed" or "ambiguous" or "unknown")
        {
            field.Variables.Single().Name = "self";
            ((MemberReferenceExpression)store.Left).MemberName = "self";
            f.Move.Descendants.OfType<IdentifierExpression>().Single(i => i.Identifier == "<>4__this").Identifier = "self";
            if (form == "ambiguous") f.Machine.Members.Add(Field("other", field.ReturnType.Clone()));
            if (form == "unknown") store.Right = Id("someone");
        }
        if (form is "qualified" or "wrong")
        {
            f.Outer.Remove();
            f.Tree.Members.Add(new NamespaceDeclaration("Example") { Members = { f.Outer } });
            field.ReturnType = Bcl(form == "qualified" ? "Example.Owner" : "Elsewhere.Owner");
        }
        if (form is "alias" or "unsafe" or "nonzero" or "foreign")
        {
            var before = (Statement)store.Parent!;
            var body = f.Factory.Body!.Statements;
            body.InsertBefore(before, new VariableDeclarationStatement(new SimpleType("var"), "instance", new ThisReferenceExpression()));
            body.InsertBefore(before, new VariableDeclarationStatement(field.ReturnType.Clone(), "copy", Id("instance")));
            if (form == "alias") store.Right = Id("copy");
            else
            {
                var cast = UnsafeAs(form == "nonzero" ? Member(Id("copy"), "part") : Id("copy"),
                    field.ReturnType.Clone(), field.ReturnType.Clone());
                if (form == "foreign") ((MemberReferenceExpression)cast.Target).Target = new TypeReferenceExpression(Bcl("Other.Unsafe"));
                store.Right = cast;
            }
        }
        if (form == "left") store.Left = UnsafeAs(store.Left.Clone(), field.ReturnType.Clone(), field.ReturnType.Clone());
        CheckFactory(f, expected);
    }

    private struct RunnerBuilder
    {
        public object? runner;
        public RunnerBuilder() { runner = null; }
    }

    [Theory]
    [InlineData("fresh", "field")]
    [InlineData("late", "factory-extra-statement:store")]
    [InlineData("unresolved", "factory-extra-statement:store")]
    [InlineData("foreign", "factory-extra-statement:store")]
    [InlineData("effect", "factory-extra-statement:store")]
    public void RunnerClearMustBeOverwrittenByTheProvenBuilderWrite(string form, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var builder = compilation.FindType(typeof(RunnerBuilder));
        var f = new Fixture();
        var type = new SimpleType(builder.Name);
        type.AddAnnotation(new TypeResolveResult(builder));
        f.Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType = type;
        f.Factory.Body!.Descendants.OfType<TypeReferenceExpression>().Single().Type = type.Clone();
        var write = FactoryStore(f, "<>t__builder");
        var access = Member(write.Left.Clone(), "runner");
        if (form != "unresolved") access.AddAnnotation(new MemberResolveResult(null,
            form == "foreign" ? compilation.FindType(typeof(SecondFieldHolderFixture)).GetFields().First() : builder.GetFields().Single()));
        var clear = Store(access, form == "effect" ? Call(Id("Other"), "Create") : new NullReferenceExpression());
        var body = f.Factory.Body.Statements;
        if (form == "late") body.InsertAfter((Statement)write.Parent!, clear);
        else body.InsertBefore((Statement)write.Parent!, clear);
        CheckFactory(f, expected);
    }
}
