using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Diagnostics;
using IL = ICSharpCode.Decompiler.IL;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    private static InvocationExpression FailCall(Fixture f) =>
        f.Guard.CatchClauses.Single().Body.Descendants.OfType<InvocationExpression>().Single();

    private static void WrapCompletion(Fixture f, BlockStatement? cleanup = null)
    {
        var scope = new BlockStatement();
        foreach (var s in f.Move.Statements.SkipWhile(s => s != f.Guard).ToArray()) scope.Add(s.Detach());
        f.Move.Add(cleanup is null ? scope : new TryCatchStatement { TryBlock = scope, FinallyBlock = cleanup });
    }

    [Theory]
    [InlineData("block", "generic")]
    [InlineData("empty-finally", "task")]
    [InlineData("awaiter-local-finally", "generic")]
    [InlineData("awaiter-local-finally", "void")]
    [InlineData("shared-return", "task")]
    [InlineData("unsafe-as-builder", "generic")]
    [InlineData("exception-local", "task")]
    [InlineData("catch-all", "void")]
    [InlineData("result-in-try", "generic")]
    public void ProtectedCompletionAccountsForBothExits(string variant, string kind)
    {
        var f = new Fixture(kind, localBuilder: variant == "result-in-try");
        var handler = f.Guard.CatchClauses.Single();
        var statements = handler.Body.Statements;
        var call = FailCall(f);
        switch (variant)
        {
            case "block": WrapCompletion(f); break;
            case "empty-finally": WrapCompletion(f, new BlockStatement()); break;
            case "awaiter-local-finally":
                var cleanup = new BlockStatement { Store(Id("a"), new DefaultValueExpression()) };
                if (kind == "void") f.Guard.FinallyBlock = cleanup;
                else WrapCompletion(f, cleanup);
                break;
            case "shared-return":
                statements.Last().ReplaceWith(new GotoStatement("done"));
                f.Slow.Statements.Last().ReplaceWith(new GotoStatement("done"));
                f.Move.Add(new LabelStatement { Label = "done" });
                f.Move.Add(new ReturnStatement());
                break;
            case "unsafe-as-builder":
                foreach (var target in new[] { (MemberReferenceExpression)call.Target, (MemberReferenceExpression)f.Complete.Target })
                    target.Target = UnsafeAs(target.Target.Clone(), f.BuilderType, f.BuilderType);
                break;
            case "exception-local":
                statements.InsertBefore(statements.First(), new VariableDeclarationStatement(Bcl("System.Exception"), "copy", Id("ex")));
                call.Arguments.Single().ReplaceWith(Id("copy"));
                break;
            case "catch-all": handler.Type = null; break;
            case "result-in-try": statements.Last().Remove(); break;
        }
        var key = "async:completion:variant:" + variant;
        var prior = Hits(key);
        CheckFactory(f, variant == "result-in-try" ? "local-create" : "field");
        Assert.Equal(prior + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
        Assert.DoesNotContain("catch", Render(f.Tree));
    }

    [Theory]
    [InlineData("no-region", "completion:no-catch")]
    [InlineData("detached", "completion:unprotected-setexception")]
    [InlineData("conditional", "completion:nested-catch")]
    [InlineData("sibling", "completion:multiple-handlers")]
    [InlineData("filter", "completion:catch-filter")]
    [InlineData("subtype", "completion:catch-binding")]
    [InlineData("shadow", "completion:catch-binding")]
    [InlineData("unbound", "completion:catch-binding")]
    [InlineData("effect", "completion:no-setexception")]
    [InlineData("rethrow", "completion:no-setexception")]
    [InlineData("state", "completion:catch-state")]
    [InlineData("receiver", "completion:catch-builder")]
    [InlineData("foreign-as", "completion:catch-builder")]
    [InlineData("copy", "completion:catch-alias")]
    [InlineData("escape", "completion:catch-alias")]
    [InlineData("transformed", "completion:no-setexception")]
    [InlineData("fallthrough", "completion:catch-fallthrough")]
    [InlineData("wrong-label", "completion:no-setexception")]
    [InlineData("outside", "completion:partial")]
    [InlineData("finally-call", "completion:finally")]
    [InlineData("finally-spill", "completion:finally")]
    [InlineData("finally-result", "completion:finally-local")]
    [InlineData("finally-extra", "completion:finally")]
    [InlineData("wrapper-effect", "completion:prefix")]
    [InlineData("not-ready", "await-pairing:resume")]
    public void IncompleteExceptionProtocolIsNeverHidden(string mutation, string expected)
    {
        var f = new Fixture();
        var handler = f.Guard.CatchClauses.Single();
        var statements = handler.Body.Statements;
        var call = FailCall(f);
        var target = (MemberReferenceExpression)call.Target;
        var effect = new ExpressionStatement(Call(Id("Other"), "Observe", Id("ex")));
        switch (mutation)
        {
            case "no-region":
            case "detached":
                foreach (var s in f.Guard.TryBlock.Statements.ToArray()) f.Move.Statements.InsertBefore(f.Guard, s.Detach());
                f.Guard.Remove();
                if (mutation == "detached") f.Move.Add(handler.Body.Detach());
                break;
            case "conditional": f.Guard.ReplaceWith(new IfElseStatement(Id("condition"), (Statement)f.Guard.Clone())); break;
            case "sibling": f.Guard.CatchClauses.Add((CatchClause)handler.Clone()); break;
            case "filter": handler.Condition = Id("condition"); break;
            case "subtype": handler.Type = Bcl("System.ArgumentException"); break;
            case "shadow": handler.VariableName = "<>t__builder"; break;
            case "unbound": handler.Type = null; handler.VariableName = ""; break;
            case "effect": statements.InsertBefore(statements.Last(), effect); break;
            case "rethrow": statements.Last().ReplaceWith(new ThrowStatement()); break;
            case "state": ((AssignmentExpression)((ExpressionStatement)statements.First()).Expression).Right = new PrimitiveExpression(-1); break;
            case "receiver": target.Target = Member(Id("other"), "<>t__builder"); break;
            case "foreign-as": target.Target = UnsafeAs(target.Target.Clone(), f.BuilderType, Bcl("Other.Builder")); break;
            case "copy":
            case "escape":
                statements.InsertBefore(statements.First(), new VariableDeclarationStatement(Bcl("System.Exception"), "copy",
                    mutation == "copy" ? Call(Id("Other"), "Wrap", Id("ex")) : Id("ex")));
                call.Arguments.Single().ReplaceWith(Id("copy"));
                if (mutation == "escape") f.Fresh.Add(new ExpressionStatement(Call(Id("Other"), "Use", Id("copy"))));
                break;
            case "transformed": call.Arguments.Single().ReplaceWith(Call(Id("Other"), "Wrap", Id("ex"))); break;
            case "fallthrough": statements.Last().Remove(); break;
            case "wrong-label":
                statements.Last().ReplaceWith(new GotoStatement("other"));
                f.Move.Add(new LabelStatement { Label = "done" });
                f.Move.Add(new ReturnStatement());
                break;
            case "outside": WrapCompletion(f); f.Complete.Arguments.Single().ReplaceWith(Call(Id("Other"), "Get")); break;
            case "finally-call": WrapCompletion(f, new BlockStatement { effect }); break;
            case "finally-spill": WrapCompletion(f, new BlockStatement { Store(Id("<>u__1"), new DefaultValueExpression()) }); break;
            case "finally-result": f.Guard.FinallyBlock = new BlockStatement { Store(Id("result"), new DefaultValueExpression()) }; break;
            case "finally-extra": WrapCompletion(f, new BlockStatement { Store(Id("a"), new DefaultValueExpression()), effect }); break;
            case "wrapper-effect": WrapCompletion(f); f.Move.Statements.InsertBefore(f.Move.Statements.Last(), effect); break;
            case "not-ready": WrapCompletion(f); f.Resume.Statements.First().Remove(); break;
        }
        CheckDecline(f, expected);
    }

    [Theory]
    [InlineData("bound", null)]
    [InlineData("wrong-slot", "completion:no-setexception")]
    [InlineData("wrong-kind", "completion:no-setexception")]
    [InlineData("wrong-builder-slot", "completion:catch-builder")]
    [InlineData("wrong-method", "completion:catch-builder")]
    public void ResolvedCatchIdentitiesOverrideSpelling(string variant, string? decline)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var exception = compilation.FindType(typeof(Exception));
        var builder = compilation.FindType(typeof(System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int>));
        var f = new Fixture();
        var call = FailCall(f);
        var handler = f.Guard.CatchClauses.Single();
        ILVariableResolveResult Slot() => new(new IL.ILVariable(
            variant == "wrong-kind" ? IL.VariableKind.Local : IL.VariableKind.ExceptionLocal, exception, 0));
        var binding = Slot();
        handler.AddAnnotation(binding);
        call.Arguments.Single().AddAnnotation(variant == "wrong-slot" ? Slot() : binding);
        f.Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType.AddAnnotation(new TypeResolveResult(builder));
        var owner = variant == "wrong-method" ? compilation.FindType(typeof(System.Runtime.CompilerServices.AsyncVoidMethodBuilder)) : builder;
        call.AddAnnotation(new MemberResolveResult(null, owner.GetMethods(m => m.Name == "SetException" && !m.IsStatic && m.Parameters.Count == 1).Single()));
        if (variant == "wrong-builder-slot")
            ((MemberReferenceExpression)call.Target).Target.AddAnnotation(new ILVariableResolveResult(new IL.ILVariable(IL.VariableKind.Local, builder, 0)));
        if (decline is null) CheckFactory(f, "field");
        else CheckDecline(f, decline);
    }

    private struct CompletionFixture
    {
        public int __1__state;
        public System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int> __t__builder;

        public void MoveNext()
        {
            try { Console.WriteLine(__1__state); }
            catch (Exception error)
            {
                __1__state = -2;
                __t__builder.SetException(error);
                return;
            }
            __1__state = -2;
            __t__builder.SetResult(1);
        }
    }

    [Fact]
    public void DecompiledCatchRetainsTheBuilderAndExceptionBindings()
    {
        using var pe = new PEFile(typeof(CompletionFixture).Assembly.Location);
        var settings = DecompilerService.CreateSettings();
        var compilation = new DecompilerTypeSystem(pe,
            new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"), settings);
        var owner = compilation.FindType(typeof(CompletionFixture)).GetDefinition()!;
        var tree = new CSharpDecompiler(compilation, settings).Decompile([owner.MetadataToken]);
        var guard = tree.Descendants.OfType<TryCatchStatement>().Single();
        var f = new Fixture(sanitized: true);
        foreach (var field in f.Machine.Members.OfType<FieldDeclaration>().Take(2))
        {
            var variable = field.Variables.Single();
            var binding = owner.Fields.Single(m => m.Name == variable.Name);
            field.ReturnType.AddAnnotation(new TypeResolveResult(binding.ReturnType));
            variable.AddAnnotation(new MemberResolveResult(null, binding));
        }
        f.Guard.CatchClauses.Single().ReplaceWith(guard.CatchClauses.Single().Detach());
        CheckFactory(f, "field");
    }

    [Theory]
    [InlineData("nested", "bcl")]
    [InlineData("result-only", "bcl")]
    [InlineData("neither", "custom")]
    [InlineData("unprotected-setexception", "bcl")]
    public void MissingTopLevelCatchIsClassifiedBeforeFactoryProof(string shape, string kind)
    {
        var f = new Fixture(kind == "bcl" ? "generic" : "custom", localBuilder: shape == "neither");
        if (shape == "nested") WrapCompletion(f);
        else
        {
            f.Guard.Remove();
            if (shape == "unprotected-setexception") f.Move.Add(f.Guard.CatchClauses.Single().Body.Detach());
        }
        f.Factory.Name = "Missing";
        var key = "async:no-catch:" + kind + ":" + shape;
        var before = Hits(key);
        CheckDecline(f, "factory-not-found");
        Assert.Equal(before + (ShapeCounters.Enabled ? 1 : 0), Hits(key));
    }
}
