using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Adjacent single-use temp inlining: an effectful initializer may move into the
/// immediately following statement only when nothing observable is evaluated
/// before the use, and the declared type is preserved with a cast. Also the
/// printed-output compaction: token annotations trail their declaration line,
/// blank lines collapse, and residue comments keep their own lines.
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

    [Fact]
    public void TokenAnnotations_TrailDeclarationLine_ResidueStaysOwnLine()
    {
        const string code =
            "// Token: 0x02000004 RID: 4\n" +
            "public class Widget\n" +
            "{\n" +
            "\t// Token: 0x04000002 RID: 2 Offset: 0x20\n" +
            "\tpublic int Count;\n" +
            "\n" +
            "\t// Token: 0x0600000B RID: 11 RVA: 0x00001000 File Offset: 0x00000400\n" +
            "\t[Marker]\n" +
            "\tpublic void Run()\n" +
            "\t{\n" +
            "\t\t// Il2CppStudio: unrecovered native return value.\n" +
            "\t\treturn;\n" +
            "\t}\n" +
            "}\n";
        var compacted = OutputScrubber.Scrub(code, "Synthetic.dll", null);
        Assert.Contains("public class Widget // Token: 0x02000004 RID: 4\n", compacted);
        Assert.Contains("\tpublic int Count; // Token: 0x04000002 RID: 2 Offset: 0x20\n", compacted);
        Assert.Contains("\tpublic void Run() // Token: 0x0600000B RID: 11 RVA: 0x00001000 File Offset: 0x00000400\n", compacted);
        Assert.Contains("\t\t// Il2CppStudio: unrecovered native return value.\n", compacted);
        Assert.DoesNotContain("\n// Token:", compacted);
        Assert.DoesNotContain("\n\t// Token:", compacted);
    }

    [Fact]
    public void TokenAnnotation_WithoutDeclarationTarget_IsKept()
    {
        const string code = "class Widget\n{\n\t// Token: 0x0600000B RID: 11\n}\n";
        var compacted = OutputScrubber.Scrub(code, "Synthetic.dll", null);
        Assert.Contains("// Token: 0x0600000B RID: 11", compacted);
    }

    [Fact]
    public void BlankLines_CollapseToOne_NoneAfterOpenOrBeforeCloseBrace()
    {
        const string code =
            "class Widget\n{\n\n\n\tint Count;\n\n\n\n\tint Size;\n\n}\n\n\n";
        var compacted = OutputScrubber.Scrub(code, "Synthetic.dll", null);
        Assert.Equal("class Widget\n{\n\tint Count;\n\n\tint Size;\n}\n", compacted);
    }

    [Fact]
    public void MultilineLiteralContent_IsNeverCompacted()
    {
        const string code =
            "class Widget\n{\n\tstring Text = @\"first\n\n\n// Token: 0x0600000B RID: 11\nlast\";\n}\n";
        var compacted = OutputScrubber.Scrub(code, "Synthetic.dll", null);
        Assert.Equal(code, compacted);
    }

    [Fact]
    public void TokenAnnotation_SkipsAttributeWithBracketInString_JoinsExistingComment()
    {
        const string code =
            "class Widget\n{\n" +
            "\t// Token: 0x0600000B RID: 11 RVA: 0x00001000 File Offset: 0x00000400\n" +
            "\t[Marker(\"[\")]\n" +
            "\tpublic void Run() // entry point\n" +
            "\t{\n\t}\n}\n";
        var compacted = OutputScrubber.Scrub(code, "Synthetic.dll", null);
        Assert.Contains(
            "\tpublic void Run() // entry point | Token: 0x0600000B RID: 11 RVA: 0x00001000 File Offset: 0x00000400\n",
            compacted);
        Assert.DoesNotContain("\n\t// Token:", compacted);
    }

    [Fact]
    public void DiffNormalize_StripsTrailingTokenAnnotation()
    {
        const string source =
            "public class Widget // Token: 0x02000004 RID: 4\n{\n\tpublic int Count; // note | Token: 0x04000002 RID: 2 Offset: 0x20\n}\n";
        var normalized = InteropExport.DiffNormalize(source);
        Assert.DoesNotContain("Token:", normalized);
        Assert.Contains("public class Widget\n", normalized);
        Assert.Contains("public int Count; // note\n", normalized);
    }
}
