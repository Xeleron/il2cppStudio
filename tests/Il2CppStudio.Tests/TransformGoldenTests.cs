using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;

namespace Il2CppStudio.Tests;

/// <summary>
/// Golden pairs for the syntax-only transforms this branch added: one shape the pass must rewrite, and the nearest
/// shape it must leave alone. Each pass is also run twice, because a rewrite that matches its own output would keep
/// growing the tree.
/// </summary>
public sealed class TransformGoldenTests
{
    [Fact]
    public void OutlinedCallPreservesAnExplicitCastToItsParameterType()
    {
        static InvocationExpression Read(Expression count) =>
            new(new MemberReferenceExpression(new IdentifierExpression("stream"), "Read"), count);

        var type = new TypeDeclaration { Name = "Reader", ClassType = ClassType.Class };
        type.Members.Add(new FieldDeclaration
        {
            ReturnType = new SimpleType("Stream"),
            Variables = { new VariableInitializer("stream") },
        });
        type.Members.Add(new MethodDeclaration
        {
            Name = "ReadCount",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("int"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "count" } },
            Body = new BlockStatement { Statements = { new ReturnStatement(Read(new IdentifierExpression("count"))) } },
        });
        var converted = new CastExpression(new PrimitiveType("int"), new IdentifierExpression("size"));
        type.Members.Add(new MethodDeclaration
        {
            Name = "ReadNext",
            Modifiers = Modifiers.Public,
            ReturnType = new PrimitiveType("int"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("uint"), Name = "size" } },
            Body = new BlockStatement
            {
                Statements = { new ReturnStatement(new BinaryOperatorExpression(Read(converted), BinaryOperatorType.Add, new PrimitiveExpression(1))) },
            },
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        Assert.True(InlinedCallReconstructor.Apply(tree));

        Assert.Contains("ReadCount((int)size) + 1", Render(tree));
    }

    [Fact]
    public void AnonymousMethodBecomesALambda()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("handler"), AssignmentOperatorType.Assign,
            Anonymous(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "result" }))));

        AnonymousMethodToLambda.Apply(tree);

        var output = Render(tree);
        Assert.Contains("result =>", output);
        Assert.DoesNotContain("delegate", output);
        Assert.DoesNotContain("int result", output);
    }

    [Fact]
    public void AnonymousMethodPassedAsArgumentKeepsItsParameterTypes()
    {
        // `Send<Res>(packet, result => …)` could no longer infer `Res` from the argument.
        var tree = Tree(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Send"),
            Anonymous(new ParameterDeclaration { Type = new SimpleType("Res"), Name = "result" }))));

        AnonymousMethodToLambda.Apply(tree);

        Assert.Contains("(Res result) =>", Render(tree));
    }

    [Fact]
    public void ParameterlessAnonymousMethodStays()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("handler"), AssignmentOperatorType.Assign, Anonymous())));

        AnonymousMethodToLambda.Apply(tree);

        Assert.Contains("delegate", Render(tree));
    }

    [Fact]
    public void DefaultValueOfAPrimitiveBecomesALiteral()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("count"), AssignmentOperatorType.Assign,
            new DefaultValueExpression(new PrimitiveType("int")))));

        DefaultValueLiterals.Apply(tree);

        Assert.Equal(Golden("count = 0;"), Render(tree));
    }

    [Fact]
    public void DefaultObjectKeepsItsDefaultWhenAMemberIsReadThroughIt()
    {
        // `null.ToString()` is CS0023; `default(object).ToString()` is legal.
        var tree = Tree(new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new DefaultValueExpression(new PrimitiveType("object")), "ToString"))));

        DefaultValueLiterals.Apply(tree);

        Assert.Equal(Golden("default(object).ToString();"), Render(tree));
    }

    [Fact]
    public void DefaultStringBecomesNullOnlyWhereTheTypeIsFixed()
    {
        var assigned = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("text"), AssignmentOperatorType.Assign,
            new DefaultValueExpression(new PrimitiveType("string")))));
        var passed = Tree(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"),
            new DefaultValueExpression(new PrimitiveType("string")))));

        DefaultValueLiterals.Apply(assigned);
        DefaultValueLiterals.Apply(passed);

        Assert.Equal(Golden("text = null;"), Render(assigned));
        Assert.Equal(Golden("Use(default(string));"), Render(passed));
    }

    [Fact]
    public void DefaultStructKeepsItsDefault()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            new DefaultValueExpression(new SimpleType("Vector3")))));

        DefaultValueLiterals.Apply(tree);

        Assert.Equal(Golden("value = default(Vector3);"), Render(tree));
    }

    [Fact]
    public void BridgeCastThroughObjectIsUnwrapped()
    {
        var bridge = new CastExpression(new SimpleType("Box", new SimpleType("object")),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")));

        var rewritten = BridgeCastRecovery.Apply(TreeWith(bridge));

        Assert.Equal(1, rewritten);
    }

    [Fact]
    public void ConcreteInstantiationIsNotABridge()
    {
        var cast = new CastExpression(new SimpleType("Box", new SimpleType("Item")),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")));

        Assert.Equal(0, BridgeCastRecovery.Apply(TreeWith(cast)));
    }

    [Fact]
    public void CompositeOperandOfABridgeKeepsItsParentheses()
    {
        var bridge = new CastExpression(new SimpleType("Box", new SimpleType("object")),
            new CastExpression(new PrimitiveType("object"), new BinaryOperatorExpression(
                new IdentifierExpression("a"), BinaryOperatorType.Add, new IdentifierExpression("b"))));

        var tree = TreeWith(bridge);
        BridgeCastRecovery.Apply(tree);

        // Exact golden: the bridge cast is gone and the composite operand keeps its parentheses.
        Assert.Equal(Golden("(a + b);"), Render(tree));
    }

    [Fact]
    public void LiteralComparisonFolds()
    {
        var tree = Tree(new ExpressionStatement(new BinaryOperatorExpression(
            new PrimitiveExpression(1), BinaryOperatorType.Equality, new PrimitiveExpression(0))));

        LiteralComparisonFolder.Apply(tree);

        Assert.Equal(Golden("false;"), Render(tree));
    }

    [Fact]
    public void ConditionalOnLiteralKeepsTheValueArmOnly()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            new ConditionalExpression(new PrimitiveExpression(false),
                new IdentifierExpression("a"), new IdentifierExpression("b")))));

        LiteralComparisonFolder.Apply(tree);

        Assert.Equal(Golden("value = b;"), Render(tree));
    }

    [Fact]
    public void ReadBeforeDeclarationHoistsTheDeclaration()
    {
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"),
            new IdentifierExpression("x"))));
        body.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "x", new PrimitiveExpression(5)));

        var tree = TreeWithBody(body);
        var repaired = LocalHoistRepair.Apply(tree);

        Assert.Equal(1, repaired);
        var output = Render(tree);
        Assert.True(output.IndexOf("int x", StringComparison.Ordinal) < output.IndexOf("Use(x)", StringComparison.Ordinal));
        Assert.Contains("x = 5;", output);
    }

    [Fact]
    public void DeclaredBeforeUseIsLeftAlone()
    {
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "x", new PrimitiveExpression(5)));
        body.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"),
            new IdentifierExpression("x"))));

        Assert.Equal(0, LocalHoistRepair.Apply(TreeWithBody(body)));
    }

    [Fact]
    public void ExplicitImplementationIsFlattenedWhenNothingCollides()
    {
        var property = new PropertyDeclaration
        {
            ReturnType = new SimpleType("Action"),
            Name = "ClickAction",
            PrivateImplementationType = new SimpleType("global::A.B.IWidget"),
            Getter = new Accessor { Body = new BlockStatement() },
        };
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.BaseTypes.Add(new SimpleType("IWidget"));
        type.Members.Add(property);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        ExplicitInterfaceFlattening.Apply(tree);

        var output = Render(tree);
        Assert.Contains("public Action ClickAction", output);
        Assert.DoesNotContain("A.B.IWidget.ClickAction", output);
    }

    [Fact]
    public void ExplicitImplementationStaysWhenTheTypeAlreadyDeclaresTheName()
    {
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.BaseTypes.Add(new SimpleType("IWidget"));
        type.Members.Add(new FieldDeclaration { ReturnType = new SimpleType("Action"), Variables = { new VariableInitializer("ClickAction") } });
        type.Members.Add(new PropertyDeclaration
        {
            ReturnType = new SimpleType("Action"),
            Name = "ClickAction",
            PrivateImplementationType = new SimpleType("global::A.B.IWidget"),
            Getter = new Accessor { Body = new BlockStatement() },
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        ExplicitInterfaceFlattening.Apply(tree);

        Assert.Contains("ClickAction", Render(tree));
        Assert.Contains("IWidget.ClickAction", Render(tree));
    }

    [Fact]
    public void MetadataNamedMethodBecomesAnExplicitImplementation()
    {
        var method = new MethodDeclaration
        {
            Name = "System.Collections.IEnumerator.MoveNext",
            ReturnType = new PrimitiveType("bool"),
            Modifiers = Modifiers.Public,
            Body = new BlockStatement(),
        };
        var type = new TypeDeclaration { Name = "Cursor", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        ExplicitImplementationFixer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("System.Collections.IEnumerator.MoveNext()", output);
        Assert.DoesNotContain("public", output);
    }

    [Fact]
    public void AccessToAMetadataNamedMemberIsQualified()
    {
        var access = new MemberReferenceExpression(new IdentifierExpression("items"),
            "System.Collections.ICollection.Count");
        var tree = Tree(new ExpressionStatement(access));

        ExplicitImplementationFixer.Apply(tree);

        Assert.Contains("(global::System.Collections.ICollection)items).Count", Render(tree));
    }

    [Fact]
    public void StructLambdaCopiesThisIntoALocal()
    {
        var lambda = new LambdaExpression();
        lambda.Body = new BlockStatement { Statements = { new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new ThisReferenceExpression(), "Refresh"))) } };
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("callback"), "Invoke"), lambda)));
        var type = new TypeDeclaration { Name = "Panel", ClassType = ClassType.Struct };
        type.Members.Add(new MethodDeclaration { Name = "Bind", ReturnType = new PrimitiveType("void"), Body = body });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        StructLambdaThisCopier.Apply(tree);

        var output = Render(tree);
        Assert.Contains("var self = this;", output);
        Assert.Contains("self.Refresh()", output);
    }

    [Fact]
    public void ClassLambdaKeepsThis()
    {
        var lambda = new LambdaExpression();
        lambda.Body = new BlockStatement { Statements = { new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new ThisReferenceExpression(), "Refresh"))) } };
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("callback"), "Invoke"), lambda)));
        var type = new TypeDeclaration { Name = "Panel", ClassType = ClassType.Class };
        type.Members.Add(new MethodDeclaration { Name = "Bind", ReturnType = new PrimitiveType("void"), Body = body });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        StructLambdaThisCopier.Apply(tree);

        Assert.Contains("this.Refresh()", Render(tree));
    }

    [Fact]
    public void EveryPassIsIdempotent()
    {
        var passes = new (string Name, Action<SyntaxTree> Apply, Func<SyntaxTree> Tree)[]
        {
            ("AnonymousMethodToLambda", AnonymousMethodToLambda.Apply, () => Tree(new ExpressionStatement(
                new AssignmentExpression(new IdentifierExpression("handler"), AssignmentOperatorType.Assign,
                    Anonymous(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "result" }))))),
            ("DefaultValueLiterals", DefaultValueLiterals.Apply, () => Tree(new VariableDeclarationStatement(
                new PrimitiveType("int"), "count", new DefaultValueExpression(new PrimitiveType("int"))))),
            ("BridgeCastRecovery", tree => BridgeCastRecovery.Apply(tree), () => TreeWith(new CastExpression(
                new SimpleType("Box", new SimpleType("object")),
                new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value"))))),
            ("LiteralComparisonFolder", LiteralComparisonFolder.Apply, () => Tree(new ExpressionStatement(
                new BinaryOperatorExpression(new PrimitiveExpression(1), BinaryOperatorType.Equality,
                    new PrimitiveExpression(0))))),
            ("LocalHoistRepair", tree => LocalHoistRepair.Apply(tree), () =>
            {
                var body = new BlockStatement();
                body.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"),
                    new IdentifierExpression("x"))));
                body.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "x", new PrimitiveExpression(5)));
                return TreeWithBody(body);
            }),
            ("ExplicitInterfaceFlattening", ExplicitInterfaceFlattening.Apply, () =>
            {
                var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
                type.BaseTypes.Add(new SimpleType("IWidget"));
                type.Members.Add(new PropertyDeclaration
                {
                    ReturnType = new SimpleType("Action"),
                    Name = "ClickAction",
                    PrivateImplementationType = new SimpleType("global::A.B.IWidget"),
                    Getter = new Accessor { Body = new BlockStatement() },
                });
                var tree = new SyntaxTree();
                tree.Members.Add(type);
                return tree;
            }),
            ("ExplicitImplementationFixer", ExplicitImplementationFixer.Apply, () => Tree(new ExpressionStatement(
                new MemberReferenceExpression(new IdentifierExpression("items"), "System.Collections.ICollection.Count")))),
            ("StructLambdaThisCopier", StructLambdaThisCopier.Apply, () =>
            {
                var lambda = new LambdaExpression();
                lambda.Body = new BlockStatement { Statements = { new ExpressionStatement(new InvocationExpression(
                    new MemberReferenceExpression(new ThisReferenceExpression(), "Refresh"))) } };
                var body = new BlockStatement();
                body.Statements.Add(new ExpressionStatement(new InvocationExpression(
                    new MemberReferenceExpression(new IdentifierExpression("callback"), "Invoke"), lambda)));
                var type = new TypeDeclaration { Name = "Panel", ClassType = ClassType.Struct };
                type.Members.Add(new MethodDeclaration { Name = "Bind", ReturnType = new PrimitiveType("void"), Body = body });
                var tree = new SyntaxTree();
                tree.Members.Add(type);
                return tree;
            }),
            ("CompileFixups", CompileFixups.Apply, () => Tree(new VariableDeclarationStatement(
                new PrimitiveType("int"), "count", new DefaultValueExpression(new PrimitiveType("int"))))),
        };

        foreach (var (name, apply, factory) in passes)
        {
            var tree = factory();
            apply(tree);
            var once = Render(tree);
            apply(tree);
            Assert.True(once == Render(tree), name + " changed its own output on a second run");
        }
    }

    private static AnonymousMethodExpression Anonymous(params ParameterDeclaration[] parameters)
    {
        var method = new AnonymousMethodExpression { Body = new BlockStatement() };
        foreach (var parameter in parameters) method.Parameters.Add(parameter);
        return method;
    }

    private static SyntaxTree TreeWith(Expression expression) => Tree(new ExpressionStatement(expression));

    private static SyntaxTree TreeWithBody(BlockStatement body)
    {
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body });
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
        return TreeWithBody(body);
    }

    /// <summary>The exact Allman rendering of a single statement inside Target.Run.</summary>
    private static string Golden(string statement) =>
        "class Target\n{\n\tvoid Run()\n\t{\n\t\t" + statement + "\n\t}\n}\n";

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        // The output visitor uses Environment.NewLine; goldens are LF on every platform.
        return writer.ToString().Replace("\r\n", "\n");
    }
}
