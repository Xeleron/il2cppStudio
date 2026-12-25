using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Coroutines;

namespace Il2CppStudio.Tests;

/// <summary>
/// Adjacent single-use temp inlining: an effectful initializer may move into the
/// immediately following statement only when nothing observable is evaluated
/// before the use, and the declared type is preserved with a cast.
/// </summary>
public sealed class CompactnessTransformTests
{
    private static InvocationExpression Call(string name, params Expression[] args) =>
        new(new IdentifierExpression(name), args);

    [Fact]
    public void AdjacentCallTemp_InlinesIntoReturn_WithDeclaredTypeCast()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("long"), "value", Call("Compute")),
            new ReturnStatement(Call("Use", new IdentifierExpression("value"))),
        };

        Assert.True(TempInliner.Run(body));

        var rendered = body.ToString();
        Assert.Contains("return Use ((long)Compute ());", rendered);
        Assert.DoesNotContain("long value", rendered);
    }

    [Fact]
    public void AdjacentVarTemp_InlinesWithoutCast()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new SimpleType("var"), "value", Call("Compute")),
            new ExpressionStatement(Call("Use", new IdentifierExpression("value"))),
        };

        Assert.True(TempInliner.Run(body));
        Assert.Contains("Use (Compute ());", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_AfterPlainLocalArgument_Inlines()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", Call("Compute")),
            new ExpressionStatement(Call("Use",
                new IdentifierExpression("other"), new IdentifierExpression("value"))),
        };

        Assert.True(TempInliner.Run(body));
        Assert.Contains("Use (other, (int)Compute ());", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_AfterMemberReadArgument_Declines()
    {
        // The member read is evaluated before the use; moving the call after it
        // could let the call observe or change what the read returns.
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", Call("Compute")),
            new ExpressionStatement(Call("Use",
                new MemberReferenceExpression(new IdentifierExpression("widget"), "Value"),
                new IdentifierExpression("value"))),
        };

        TempInliner.Run(body);

        var rendered = body.ToString();
        Assert.Contains("int value = Compute ();", rendered);
        Assert.Contains("Use (widget.Value, value);", rendered);
    }

    [Fact]
    public void AdjacentTemp_AfterCallArgument_Declines()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", Call("Compute")),
            new ExpressionStatement(Call("Use", Call("First"), new IdentifierExpression("value"))),
        };

        TempInliner.Run(body);
        Assert.Contains("int value = Compute ();", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_UnderShortCircuit_Declines()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("bool"), "value", Call("Compute")),
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("ready"),
                    BinaryOperatorType.ConditionalAnd, new IdentifierExpression("value")),
                new BlockStatement()),
        };

        TempInliner.Run(body);
        Assert.Contains("bool value = Compute ();", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_InNestedBlock_Declines()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", Call("Compute")),
            new IfElseStatement(new IdentifierExpression("ready"), new BlockStatement
            {
                new ExpressionStatement(Call("Use", new IdentifierExpression("value"))),
            }),
        };

        TempInliner.Run(body);
        Assert.Contains("int value = Compute ();", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_CompoundAssignmentTarget_Declines()
    {
        // total is read before the right-hand side runs.
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", Call("Compute")),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("total"), AssignmentOperatorType.Add,
                new IdentifierExpression("value"))),
        };

        TempInliner.Run(body);
        Assert.Contains("int value = Compute ();", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_AssignmentInitializer_Declines()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value",
                new AssignmentExpression(new IdentifierExpression("total"),
                    AssignmentOperatorType.Assign, Call("Compute"))),
            new ExpressionStatement(Call("Use", new IdentifierExpression("value"))),
        };

        TempInliner.Run(body);
        Assert.Contains("int value = total = Compute ();", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_MultiUse_Declines()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", Call("Compute")),
            new ExpressionStatement(Call("Use", new IdentifierExpression("value"),
                new IdentifierExpression("value"))),
        };

        TempInliner.Run(body);
        Assert.Contains("int value = Compute ();", body.ToString());
    }

    [Fact]
    public void AdjacentTemp_AsMemberTarget_InlinesParenthesized()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new SimpleType("Widget"), "value", Call("Create")),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("value"), "Run"))),
        };

        Assert.True(TempInliner.Run(body));
        Assert.Contains("((Widget)Create ()).Run ();", body.ToString());
    }
}
