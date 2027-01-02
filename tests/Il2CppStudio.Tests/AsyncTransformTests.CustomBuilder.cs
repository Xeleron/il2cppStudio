using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    private struct ForwardingBuilder
    {
        public int first;
        public int second;
        public bool flag;
        public static ForwardingBuilder Create() => default;
        public void Start<T>(ref T machine) { }
        public Task<int> Task => System.Threading.Tasks.Task.FromResult(first);
        public void AwaitUnsafeOnCompleted<T, TMachine>(ref T awaiter, ref TMachine machine) { }
        public void SetResult(int result) => TrySetResult(result);
        public void SetException(Exception error) => TrySetException(error);
        public bool TrySetResult(int result) => result == first;
        public bool TrySetException(Exception error) => error != null;
        public ForwardingBuilder() { first = second = 0; flag = false; }
    }

    private static class SyntheticOwner
    {
        public static Task<int> Run(Task<int> input)
        {
            _Run_d__1 machine = default;
            machine.__t__builder.first = 0;
            machine.__t__builder = ForwardingBuilder.Create();
            machine.input = input;
            machine.__1__state = -1;
            machine.__t__builder.Start(ref machine);
            return machine.__t__builder.Task;
        }

        private struct _Run_d__1 : System.Runtime.CompilerServices.IAsyncStateMachine
        {
            public int __1__state;
            public ForwardingBuilder __t__builder;
            public System.Runtime.CompilerServices.TaskAwaiter<int> __u__1;
            public Task<int> input;

            public void SetStateMachine(System.Runtime.CompilerServices.IAsyncStateMachine stateMachine) { }

            public void MoveNext()
            {
                int state = __1__state;
                int result;
                try
                {
                    System.Runtime.CompilerServices.TaskAwaiter<int> awaiter;
                    if (state != 0)
                    {
                        awaiter = input.GetAwaiter();
                        if (!awaiter.IsCompleted)
                        {
                            __1__state = 0;
                            __u__1 = awaiter;
                            __t__builder.AwaitUnsafeOnCompleted(ref awaiter, ref this);
                            return;
                        }
                    }
                    else
                    {
                        awaiter = __u__1;
                        __u__1 = default;
                        __1__state = -1;
                    }
                    result = awaiter.GetResult();
                }
                catch (Exception error)
                {
                    __1__state = -2;
                    __t__builder.TrySetException(error);
                    return;
                }
                __1__state = -2;
                __t__builder.TrySetResult(result);
            }
        }
    }

    [Fact]
    public void DecompiledCustomBuilderPreservesBothCompletionBindings()
    {
        using var pe = new PEFile(typeof(SyntheticOwner).Assembly.Location);
        var settings = DecompilerService.CreateSettings();
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"), settings);
        var owner = compilation.FindType(typeof(SyntheticOwner)).GetDefinition()!;
        var tree = new CSharpDecompiler(compilation, settings).Decompile([owner.MetadataToken]);
        var reasons = new List<string>();
        var count = AsyncTransform.Apply(tree, (_, reason) => reasons.Add(reason));
        Assert.True(count == 1, string.Join("\n", reasons.Append(Render(tree))));
        var method = tree.Descendants.OfType<MethodDeclaration>().Single(m => m.Name == "Run");
        Assert.True(method.Modifiers.HasFlag(Modifiers.Async));
        Assert.Contains("await input", method.Body!.ToString());
        Assert.DoesNotContain("__t__builder", method.Body.ToString());
    }

    private struct DifferentBuilder
    {
        public void Start<T>(T machine) { }
        public void SetResult(int result) => TrySetResult(result + 1);
        public bool TrySetResult(int result) => result == 0;
        public void SetException(Exception error) { }
    }

    private static IType BindBuilder(Fixture f, PEFile pe, Type runtimeType)
    {
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var builder = compilation.FindType(runtimeType);
        var type = new TypeSystemAstBuilder().ConvertType(builder);
        type.AddAnnotation(new TypeResolveResult(builder));
        f.Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType = type;
        f.Factory.Body!.Descendants.OfType<TypeReferenceExpression>().Single().Type = type.Clone();
        foreach (var decl in f.Factory.Body!.Descendants.OfType<VariableDeclarationStatement>()
                     .Where(d => d.Variables.Any(v => v.Name == "b")))
            decl.Type = type.Clone();
        return builder;
    }

    private static MemberReferenceExpression BoundField(Expression root, IType owner, string name)
    {
        var member = Member(root, name);
        member.AddAnnotation(new MemberResolveResult(null, owner.GetFields(x => x.Name == name).Single()));
        return member;
    }

    [Theory]
    [InlineData("symbol", "custom-symbol")]
    [InlineData("try", "try-result")]
    [InlineData("try-exception", "try-exception")]
    [InlineData("unsafe", "unsafe-as-builder")]
    [InlineData("unsafe-interior", "unsafe-as-builder")]
    [InlineData("native-interior", "native-interior")]
    [InlineData("native-try", "try-result")]
    [InlineData("native-result", "native-result")]
    [InlineData("native-exception", "native-exception")]
    [InlineData("alias", "exception-local")]
    [InlineData("scope", "block")]
    [InlineData("unsafe-other", "completion:builder-receiver")]
    [InlineData("unsafe-offset", "completion:builder-receiver")]
    [InlineData("native-offset", "completion:builder-receiver")]
    [InlineData("native-foreign", "completion:native-method")]
    [InlineData("native-receiver", "completion:builder-receiver")]
    [InlineData("native-zero", "completion:native-zero-identity")]
    [InlineData("native-effect", "completion:native-operands")]
    [InlineData("native-other", "completion:native-method")]
    [InlineData("native-unknown", "completion:native-argument")]
    [InlineData("native-binding", "completion:no-setexception")]
    [InlineData("native-residue", "plumbing-residue")]
    [InlineData("try-wrong", "completion:try-forwarder")]
    [InlineData("try-unbound", "completion:builder-method")]
    [InlineData("wrong-method", "completion:builder-method")]
    [InlineData("wrong-arity", "completion:result-arity")]
    [InlineData("missing-catch", "completion:custom:unproven-absence:await")]
    [InlineData("missing-both", "completion:custom:missing-leg:result")]
    public void CustomCompletionRequiresProtectedBuilderCalls(string shape, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var f = new Fixture();
        var builder = BindBuilder(f, pe, shape == "try-wrong" ? typeof(DifferentBuilder) : typeof(ForwardingBuilder));
        var exception = shape is "try-exception" or "native-exception" or "native-binding";
        var call = exception ? FailCall(f) : f.Complete;
        var member = (MemberReferenceExpression)call.Target;
        if (shape.StartsWith("try", StringComparison.Ordinal) || shape == "native-try")
            member.MemberName = "Try" + member.MemberName;
        if (shape.StartsWith("native", StringComparison.Ordinal))
        {
            var name = shape == "native-foreign" ? "Foreign." + builder.Name : builder.FullName;
            var operation = shape == "native-other" ? "SetResultExtra" : member.MemberName;
            Expression root = shape == "native-receiver" ? Member(Id("other"), "<>t__builder") : member.Target.Clone();
            if (shape is "native-offset" or "native-interior")
                root = BoundField(root, builder, shape == "native-offset" ? "second" : "first");
            var native = NativeSet(root, name + "::" + operation + "_RuntimeMethod",
                shape == "native-binding" ? Id("other") : call.Arguments.Single().Clone());
            if (shape == "native-zero") native.Arguments.ElementAt(3).ReplaceWith(new PrimitiveExpression(0L));
            if (shape == "native-effect") native.Arguments.Last().ReplaceWith(Call(Id("Other"), "Observe"));
            if (shape == "native-unknown") native.Arguments.ElementAt(2).ReplaceWith(Id("result"));
            if (shape == "native-residue") f.Fresh.Statements.InsertBefore(f.Fresh.Statements.First(),
                new ExpressionStatement(new InvocationExpression(NativeIntrinsicsAst.Member("Stmt"), new PrimitiveExpression("lost"))));
            call.ReplaceWith(native);
        }
        else
        {
            if (shape != "try-unbound")
            {
                var name = shape == "wrong-method" ? "SetException" : member.MemberName;
                call.AddAnnotation(new MemberResolveResult(null, builder.GetMethods(x => x.Name == name).Single()));
            }
            if (shape.StartsWith("unsafe", StringComparison.Ordinal))
            {
                Expression root = member.Target.Clone();
                var from = f.BuilderType;
                if (shape is "unsafe-interior" or "unsafe-offset")
                {
                    root = BoundField(root, builder, shape == "unsafe-offset" ? "second" : "first");
                    from = new PrimitiveType("int");
                    from.AddAnnotation(new TypeResolveResult(((IField)root.GetSymbol()!).ReturnType));
                }
                member.Target = UnsafeAs(root, from, shape == "unsafe-other" ? Bcl("Other.Builder") : f.BuilderType);
            }
            if (shape == "alias")
            {
                var handler = f.Guard.CatchClauses.Single().Body.Statements;
                handler.InsertBefore(handler.First(), new VariableDeclarationStatement(Bcl("System.Exception"), "copy", Id("ex")));
                FailCall(f).Arguments.Single().ReplaceWith(Id("copy"));
            }
            if (shape == "scope") WrapCompletion(f);
            if (shape == "wrong-arity") f.Complete.Arguments.Clear();
            if (shape is "missing-catch" or "missing-both")
            {
                foreach (var s in f.Guard.TryBlock.Statements.ToArray()) f.Move.Statements.InsertBefore(f.Guard, s.Detach());
                f.Guard.Remove();
                if (shape == "missing-both") f.Complete.Parent!.Remove();
            }
        }
        if (expected.Contains(':') || expected == "plumbing-residue") CheckDecline(f, expected);
        else Counted("async:completion:variant:" + expected, () => CheckFactory(f, "field"));
    }

    [Theory]
    [InlineData("await", "unproven-absence:await")]
    [InlineData("bare", "missing-leg:exception")]
    [InlineData("throw", "unproven-absence:throw")]
    [InlineData("native", "unproven-absence:native")]
    [InlineData("cancel", "contradictory-leg:unprotected-cancellation")]
    [InlineData("foreign-cancel", "unproven-absence:failure-receiver")]
    [InlineData("native-cancel", "contradictory-leg:unprotected-cancellation")]
    [InlineData("exception", "contradictory-leg:unprotected-exception")]
    [InlineData("duplicate", "contradictory-leg:multiple-results")]
    [InlineData("no-state", "missing-leg:result-state")]
    [InlineData("state", "contradictory-leg:result-state")]
    [InlineData("wrong-field", "missing-leg:result-receiver")]
    [InlineData("arity", "contradictory-leg:result-arity")]
    public void UnprotectedCustomCompletionIsPartitionedBeforeFactoryProof(string mutation, string observation)
    {
        var f = new Fixture("custom");
        var success = (Statement)f.Complete.Parent!;
        var state = f.Move.Statements.SkipLast(1).Last();
        if (mutation != "bare")
            foreach (var s in f.Guard.TryBlock.Statements.ToArray()) f.Move.Statements.InsertBefore(f.Guard, s.Detach());
        f.Guard.Remove();
        switch (mutation)
        {
            case "cancel": f.Move.Add(new ExpressionStatement(Call(Id("<>t__builder"), "TrySetCanceled"))); break;
            case "foreign-cancel": f.Move.Add(new ExpressionStatement(Call(Id("other"), "TrySetCanceled"))); break;
            case "exception": f.Move.Add(new ExpressionStatement(Call(Id("<>t__builder"), "TrySetException", Id("ex")))); break;
            case "throw": f.Move.Add(new ThrowStatement { Expression = Id("ex") }); break;
            case "native":
            case "native-cancel":
                var call = NativeSet(Id("<>t__builder"), "Other.CustomBuilder<int>::SetCanceled_MethodInfo", Id("token"));
                if (mutation == "native") call.Arguments.ElementAt(3).ReplaceWith(new PrimitiveExpression(0L));
                f.Move.Add(new ExpressionStatement(call));
                break;
            case "duplicate": f.Move.Add((Statement)success.Clone()); break;
            case "no-state": state.Remove(); break;
            case "state": state.ReplaceWith(Store(Id("<>1__state"), new PrimitiveExpression(-1))); break;
            case "wrong-field": ((MemberReferenceExpression)f.Complete.Target).Target = Id("other"); break;
            case "arity": f.Complete.Arguments.Clear(); break;
        }
        var final = mutation == "wrong-field" ? "contradictory-leg:builder-receiver" : observation;
        Counted("async:no-catch:custom:result-only:" + observation, () => CheckDecline(f, "completion:custom:" + final));
        f.Factory.Name = "Missing";
        Counted("async:no-catch:custom:result-only:" + observation, () => CheckDecline(f, "factory-not-found"));
    }

    [Theory]
    [InlineData("direct", "SetResult:unbound:field")]
    [InlineData("interior", "TrySetResult:unbound:interior")]
    [InlineData("native", "SetResult:native:field")]
    [InlineData("empty", "none")]
    public void MissingExceptionEvidenceIsCountedBeforeEarlierBlockers(string form, string detail)
    {
        var f = new Fixture("custom");
        f.Guard.Remove();
        var target = (MemberReferenceExpression)f.Complete.Target;
        if (form == "interior")
        {
            target.MemberName = "TrySetResult";
            target.Target = Member(Id("<>t__builder"), "core");
        }
        if (form == "native") f.Complete.ReplaceWith(NativeSet(target.Target.Clone(),
            "Other.CustomBuilder<int>::SetResult_MethodInfo", Id("result")));
        if (form == "empty") f.Complete.Parent!.Remove();
        f.Factory.Name = "Missing";
        Counted("async:no-catch:custom:call:" + detail, () => CheckDecline(f, "factory-not-found"));
    }

    [Theory]
    [InlineData("field", "native-start")]
    [InlineData("local", "native-start")]
    [InlineData("interior", "native-start-interior")]
    [InlineData("wrong-slot", "factory-start-native:operands")]
    [InlineData("wrong-machine", "factory-start-native:machine")]
    [InlineData("by-value", "factory-start-native:signature")]
    [InlineData("wrong-builder", "factory-start-receiver")]
    [InlineData("offset", "factory-start-receiver")]
    [InlineData("trailing", "factory-start-native:operands")]
    [InlineData("different-task", "factory-task-return")]
    [InlineData("wrong-owner", "native-other")]
    [InlineData("no-token", "native-no-marker")]
    [InlineData("other-method", "native-builder")]
    [InlineData("duplicate", "native-builder")]
    [InlineData("await", "AwaitOnCompleted")]
    [InlineData("effect", "other")]
    public void NativeStartRequiresTheClosedMethodAndOriginalStorage(string shape, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var local = shape is "local" or "different-task";
        var f = new Fixture(localBuilder: local);
        var builder = BindBuilder(f, pe, shape == "by-value" ? typeof(DifferentBuilder) : typeof(ForwardingBuilder));
        var start = (InvocationExpression)f.Start.Parent!;
        var receiver = shape == "wrong-builder" ? Id("other") : f.Start.Target.Clone();
        if (shape is "offset" or "interior")
            receiver = BoundField(receiver, builder, shape == "offset" ? "second" : "first");
        if (shape == "different-task") f.Task.Target = Member(Id("m"), "<>t__builder");
        var owner = shape == "wrong-owner" ? "Other.Builder" : builder.FullName;
        var name = shape == "other-method" ? "Other" : "Start";
        var machine = shape == "wrong-machine" ? "Other.<Run>d__1" : "Owner.<Run>d__1";
        var native = NativeSet(receiver, $"{owner}::{name}<{machine}>_RuntimeMethod", Id(shape == "wrong-slot" ? "b" : "m"));
        if (shape == "no-token") native.Arguments.ElementAt(3).ReplaceWith(new PrimitiveExpression(0L));
        if (shape == "trailing") native.Arguments.Last().ReplaceWith(Call(Id("Other"), "Observe"));
        if (shape == "duplicate") f.Factory.Body!.Statements.InsertBefore(f.Factory.Body.Statements.Last(), new ExpressionStatement(native));
        else if (shape is "await" or "effect") start.ReplaceWith(Call(Id("Other"), shape == "await" ? "AwaitOnCompleted" : "Run"));
        else start.ReplaceWith(native);
        if (expected.StartsWith("factory-", StringComparison.Ordinal)) CheckDecline(f, expected);
        else if (expected.StartsWith("native-start", StringComparison.Ordinal))
            Counted("async:factory:variant:" + expected, () => CheckFactory(f, local ? "local-create" : "field"));
        else Counted("async:factory:extra:call:callee:" + expected, () => CheckDecline(f, "factory-extra-statement:call"));
    }

    [Theory]
    [InlineData("zero", "builder-clear-literal")]
    [InlineData("false", "builder-clear-literal")]
    [InlineData("bound-owner", "builder-clear-resolved")]
    [InlineData("nested", "builder-clear-nested")]
    [InlineData("typed", "builder-field-clear")]
    [InlineData("later", "after-write")]
    [InlineData("started", "after-start")]
    [InlineData("different-width", "literal-type")]
    [InlineData("one", "nonzero")]
    [InlineData("null", "null-value-type")]
    [InlineData("wrong-default", "default-type")]
    [InlineData("no-field", "missing-symbol")]
    [InlineData("unbound", "missing-symbol")]
    [InlineData("property", "field-identity")]
    [InlineData("indirect", "indirect")]
    public void InteriorClearsRequireFreshTypedStorage(string shape, string expected)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var f = new Fixture();
        var builder = BindBuilder(f, pe, shape switch
        {
            "nested" => typeof(NestedBuilder),
            "indirect" => typeof(RunnerBuilder),
            _ => typeof(ForwardingBuilder),
        });
        var whole = FactoryStore(f, "<>t__builder");
        var root = whole.Left.Clone();
        if (shape == "nested")
        {
            root = BoundField(root, builder, "inner");
            builder = ((IField)root.GetSymbol()!).ReturnType;
        }
        if (shape == "indirect") root = BoundField(root, builder, "runner");
        if (shape is "bound-owner" or "no-field") root.AddAnnotation(new ResolveResult(builder));
        var field = shape is "unbound" or "bound-owner" or "no-field" or "property"
            ? Member(root, shape == "no-field" ? "missing" : "first")
            : BoundField(root, builder, shape switch { "false" => "flag", "indirect" => "runner", _ => "first" });
        if (shape == "property") field.AddAnnotation(new MemberResolveResult(null, builder.GetMethods(m => m.Name == "Create").Single()));
        Expression value = shape switch
        {
            "false" => new PrimitiveExpression(false),
            "one" => new PrimitiveExpression(1),
            "null" => new NullReferenceExpression(),
            "different-width" => new PrimitiveExpression(0L),
            "wrong-default" => new DefaultValueExpression(new PrimitiveType("long")),
            "typed" => new DefaultValueExpression(new PrimitiveType("int")),
            "nested" => new DefaultValueExpression(),
            _ => new PrimitiveExpression(0),
        };
        var clear = Store(field, value);
        var statements = f.Factory.Body!.Statements;
        if (shape == "later") statements.InsertAfter((Statement)whole.Parent!, clear);
        else statements.InsertBefore(shape == "started" ? statements.Last() : (Statement)whole.Parent!, clear);
        if (expected.StartsWith("builder-", StringComparison.Ordinal))
            Counted("async:factory:variant:" + expected, () => CheckFactory(f, "field"));
        else Counted("async:factory:clear:declined:" + expected, () => CheckDecline(f, "factory-extra-statement:store"));
    }
}
