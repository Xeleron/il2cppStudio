using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

/// <summary>The single construction point for <c>Il2CppStudio.Native.NativeIntrinsics</c> references.</summary>
public sealed class NativeIntrinsicsAstTests
{
    [Fact]
    public void TypeReferenceUsesTheFullyQualifiedNativeIntrinsicsType()
    {
        var tree = Tree(new ExpressionStatement(NativeIntrinsicsAst.TypeReference()));

        Assert.Contains("Il2CppStudio.Native.NativeIntrinsics;", Render(tree));
    }

    [Fact]
    public void MemberWithoutTypeArgumentHasNoTypeArguments()
    {
        var member = NativeIntrinsicsAst.Member("CallNative");

        Assert.Equal("Il2CppStudio.Native.NativeIntrinsics", member.Target.ToString());
        Assert.Equal("CallNative", member.MemberName);
        Assert.Empty(member.TypeArguments);
    }

    [Fact]
    public void ReinterpretBuildsAnInvocationWithTypeArgumentAndArgument()
    {
        var argument = new IdentifierExpression("source");
        var invocation = NativeIntrinsicsAst.Reinterpret(new PrimitiveType("long"), argument);

        var target = Assert.IsType<MemberReferenceExpression>(invocation.Target);
        Assert.Equal("Il2CppStudio.Native.NativeIntrinsics", target.Target.ToString());
        Assert.Equal("Reinterpret", target.MemberName);
        Assert.Single(target.TypeArguments);
        Assert.Equal("long", target.TypeArguments.Single().ToString());
        Assert.Same(argument, invocation.Arguments.Single());
    }

    [Fact]
    public void ReinterpretReferenceMatchesReinterpretMemberTarget()
    {
        var reference = NativeIntrinsicsAst.ReinterpretReference(new SimpleType("Vector3"));
        var invocation = NativeIntrinsicsAst.Reinterpret(new SimpleType("Vector3"), new IdentifierExpression("value"));

        var target = Assert.IsType<MemberReferenceExpression>(invocation.Target);
        Assert.Equal(reference.ToString(), target.ToString());
    }

    [Fact]
    public void ReinterpretReferenceOnPreservesTheExistingTarget()
    {
        // Rebuilds of an already-emitted intrinsic keep the incoming node's target (here a
        // short identifier) instead of canonicalizing to the fully qualified type.
        var target = new IdentifierExpression("NativeIntrinsics");
        var reference = NativeIntrinsicsAst.ReinterpretReferenceOn(target, new SimpleType("nint"));

        Assert.Same(target, reference.Target);
        Assert.Equal("Reinterpret", reference.MemberName);
        Assert.Equal("nint", reference.TypeArguments.Single().ToString());
    }

    [Fact]
    public void AsRefAndAsPointerUseTheSameQualifiedTargetShape()
    {
        var asRef = NativeIntrinsicsAst.AsRef(new SimpleType("Vector3"), new IdentifierExpression("value"));
        var asPointer = NativeIntrinsicsAst.AsPointer(new SimpleType("Vector3"), new IdentifierExpression("value"));

        var refTarget = Assert.IsType<MemberReferenceExpression>(asRef.Target);
        var pointerTarget = Assert.IsType<MemberReferenceExpression>(asPointer.Target);
        Assert.Equal("Il2CppStudio.Native.NativeIntrinsics", refTarget.Target.ToString());
        Assert.Equal("AsRef", refTarget.MemberName);
        Assert.Equal("Vector3", refTarget.TypeArguments.Single().ToString());
        Assert.Equal("AsPointer", pointerTarget.MemberName);
        Assert.Equal("Vector3", pointerTarget.TypeArguments.Single().ToString());
        Assert.Single(asRef.Arguments);
        Assert.Single(asPointer.Arguments);
    }

    private static SyntaxTree Tree(Statement statement)
    {
        var body = new BlockStatement();
        body.Statements.Add(statement);
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = body,
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }
}
