using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

public sealed partial class AsyncTransformTests
{
    private const string BuilderIdentity = "System.Runtime.CompilerServices.AsyncTaskMethodBuilder<int>";

    private static InvocationExpression NativeSet(Expression receiver, string name, Expression? argument = null) =>
        new(NativeIntrinsicsAst.Member("CallNative"), new PrimitiveExpression("sub_0"),
            NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), receiver),
            NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), argument ?? Id("machine")),
            new InvocationExpression(NativeIntrinsicsAst.Member("Asm"), new PrimitiveExpression(name)),
            new PrimitiveExpression(0L));

    [Theory]
    [InlineData("runtime", "native-identity")]
    [InlineData("method-info", "native-identity")]
    [InlineData("bare", "native-identity")]
    [InlineData("zero", "native-zero-identity")]
    [InlineData("int-zero", "native-zero-identity")]
    [InlineData("wrong", "native-wrong-identity")]
    [InlineData("suffix", "native-wrong-identity")]
    [InlineData("type-argument", "native-wrong-identity")]
    [InlineData("namespace", "native-wrong-identity")]
    [InlineData("prefix", "native-wrong-identity")]
    [InlineData("property", "native-operands")]
    [InlineData("receiver", "native-operands")]
    [InlineData("other", "native-operands")]
    [InlineData("wrong-parameter", "native-operands")]
    [InlineData("unbound-path", "native-operands")]
    [InlineData("effect", "native-operands")]
    [InlineData("foreign", "call")]
    [InlineData("store", "store")]
    [InlineData("many", "multiple-statements")]
    public void SetStateMachineClassifiesFailuresAndChecksWholeIdentity(string form, string detail)
    {
        var f = new Fixture();
        var set = f.Machine.Members.OfType<MethodDeclaration>().Last();
        var body = set.Body!;
        var name = form switch
        {
            "bare" => BuilderIdentity + "::SetStateMachine",
            "method-info" => "global::" + BuilderIdentity + "::SetStateMachine_MethodInfo",
            "wrong" => BuilderIdentity + "::Other_RuntimeMethod",
            "prefix" => BuilderIdentity + "::SetStateMachineLater_RuntimeMethod",
            "suffix" => BuilderIdentity + "::SetStateMachine_RuntimeMethod_2",
            "namespace" => "Other.AsyncTaskMethodBuilder<int>::SetStateMachine_RuntimeMethod",
            "type-argument" => BuilderIdentity.Replace("<int>", "<long>") + "::SetStateMachine_RuntimeMethod",
            _ => BuilderIdentity + "::SetStateMachine_RuntimeMethod",
        };
        Expression receiver = Member(new ThisReferenceExpression(), "<>t__builder");
        if (form == "other") receiver = Member(Id("different"), "<>t__builder");
        if (form == "receiver") receiver = Call(Id("Other"), "Get");
        if (form == "property") receiver = Member(receiver, "Task");
        if (form == "unbound-path") receiver = Member(Member(receiver, "other"), "runner");
        var call = NativeSet(receiver, name, form == "wrong-parameter" ? Id("input") : null);
        if (form == "foreign") ((MemberReferenceExpression)call.Target).Target = Member(Id("NativeIntrinsics"), "Other");
        if (form == "effect") call.Arguments.Last().ReplaceWith(Call(Id("Other"), "Work"));
        if (form == "zero") call.Arguments.ElementAt(3).ReplaceWith(new PrimitiveExpression(0L));
        if (form == "int-zero") call.Arguments.ElementAt(3).ReplaceWith(new PrimitiveExpression(0));
        if (form != "store") body.Add(new ExpressionStatement(call));
        if (form is "store" or "many") body.Add(Store(Id("target"), new PrimitiveExpression(5)));
        body.Add(new ReturnStatement());
        if (detail == "native-identity")
            Counted("async:set-state-machine:proven:" + detail, () => CheckFactory(f, "field"));
        else Counted("async:set-state-machine:body:" + detail, () => CheckDecline(f, "set-state-machine:body"));
    }

    [Theory]
    [InlineData("core", true)]
    [InlineData("nested", true)]
    [InlineData("leaf", true)]
    [InlineData("foreign", false)]
    [InlineData("method", false)]
    [InlineData("unbound", true)]
    [InlineData("source", true)]
    [InlineData("wrong-field", true)]
    [InlineData("argument", false)]
    public void CoreReinterpretationHasAClosedReceiverPath(string form, bool valid)
    {
        var f = new Fixture();
        var set = f.Machine.Members.OfType<MethodDeclaration>().Last();
        Expression builder = Member(new ThisReferenceExpression(), "<>t__builder");
        if (form != "core") builder = Member(builder, "m_builder");
        Expression slot = Member(builder, form == "wrong-field" ? "other" : "m_coreState");
        if (form == "leaf") slot = Member(slot, "m_stateMachine");
        var core = Bcl("System.Runtime.CompilerServices.AsyncMethodBuilderCore");
        var from = form == "source" ? new PrimitiveType("int") : form == "leaf" ? set.Parameters.Single().Type!.Clone() : core.Clone();
        var cast = UnsafeAs(slot, from, core);
        var method = (MemberReferenceExpression)cast.Target;
        if (form == "foreign") method.Target = new TypeReferenceExpression(Bcl("Other.Unsafe"));
        if (form == "unbound") method.Target = Id("Unsafe");
        if (form == "method") method.MemberName = "Other";
        set.Body!.Add(new ExpressionStatement(Call(cast, "SetStateMachine", Id(form == "argument" ? "other" : "machine"))));
        if (valid) Counted("async:set-state-machine:proven:unsafe-as-core", () => CheckFactory(f, "field"));
        else CheckDecline(f, "set-state-machine:receiver");
    }

    private struct NestedBuilder
    {
        public SecondFieldHolderFixture inner;
        public NestedBuilder() { inner = new(); }
    }

    [Theory]
    [InlineData("first", true)]
    [InlineData("slot", false)]
    public void NativeNestedReceiverRequiresEveryOffset(string name, bool valid)
    {
        using var pe = new PEFile(typeof(AsyncTransformTests).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var builder = compilation.FindType(typeof(NestedBuilder));
        var f = new Fixture();
        var type = new SimpleType(builder.Name);
        type.AddAnnotation(new TypeResolveResult(builder));
        f.Machine.Members.OfType<FieldDeclaration>().ElementAt(1).ReturnType = type;
        f.Factory.Body!.Descendants.OfType<TypeReferenceExpression>().Single().Type = type.Clone();
        var inner = builder.GetFields(x => x.Name == "inner").Single();
        var part = Member(Id("<>t__builder"), inner.Name);
        part.AddAnnotation(new MemberResolveResult(null, inner));
        var leaf = Member(part, name);
        leaf.AddAnnotation(new MemberResolveResult(null, inner.ReturnType.GetFields(x => x.Name == name).Single()));
        var set = f.Machine.Members.OfType<MethodDeclaration>().Last();
        set.Body!.Add(new ExpressionStatement(NativeSet(leaf, builder.FullName + "::SetStateMachine_RuntimeMethod")));
        if (valid) Counted("async:set-state-machine:proven:native-nested", () => CheckFactory(f, "field"));
        else CheckDecline(f, "set-state-machine:body");
    }
}
