using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Coroutines;

namespace Il2CppStudio.Tests;

public sealed class CoroutineTransformTests
{
    [Fact]
    public void Reconstructs_SwitchWithTrailingStateReturn_LikeAfterFollow()
    {
        var tree = new SyntaxTree();

        var smType = new TypeDeclaration
        {
            Name = "<afterFollow>d__115",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("<>1__state") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("object"),
                    Variables = { new VariableInitializer("<>2__current") },
                },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(
                            new PrimitiveType("int"),
                            "num",
                            new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new InvocationExpression(
                                            new MemberReferenceExpression(new IdentifierExpression("Debug"), "Log"),
                                            new PrimitiveExpression("Now Move On!!"))),
                                        new BreakStatement(),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>2__current"),
                                            new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(8f)))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(1))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new BinaryOperatorExpression(
                            new IdentifierExpression("num"),
                            BinaryOperatorType.Equality,
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };

        var outer = new TypeDeclaration
        {
            Name = "AIfollow",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "afterFollow",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(
                            new SimpleType("<afterFollow>d__115"),
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };

        tree.Members.Add(outer);

        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.Equal(1, rebuilt);
        Assert.Empty(reasons);

        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        var output = sw.ToString();
        Assert.Empty(outer.Members.OfType<TypeDeclaration>());
        Assert.Contains("yield return new WaitForSeconds(8f);", output);
        Assert.Contains("Debug.Log(\"Now Move On!!\");", output);
        Assert.DoesNotContain("class <afterFollow>d__115", output);
    }

    private static (TypeDeclaration Outer, MethodDeclaration Factory) FactorySite(bool withDeadLocal)
    {
        var factory = new MethodDeclaration
        {
            Name = "LeaveProc",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement(),
        };
        var body = new BlockStatement();
        if (withDeadLocal)
            body.Statements.Add(new VariableDeclarationStatement(new SimpleType("LifecycleManager"), "instance",
                new MemberReferenceExpression(new IdentifierExpression("NonMonoSingleton"), "Instance")));
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("<LeaveProc>d__145"), "d",
            new ObjectCreateExpression(new SimpleType("<LeaveProc>d__145"), new PrimitiveExpression(0))));
        body.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("d"), "<>1__state"),
            AssignmentOperatorType.Assign, new PrimitiveExpression(0))));
        body.Statements.Add(new ExpressionStatement(new InvocationExpression(
            new IdentifierExpression("StartCoroutine"), new IdentifierExpression("d"))));
        var outer = new TypeDeclaration { Name = "LifecycleManager", ClassType = ClassType.Class };
        outer.Members.Add(factory);
        outer.Members.Add(new MethodDeclaration
        {
            Name = "LeaveRoom",
            Modifiers = Modifiers.Static,
            ReturnType = new PrimitiveType("void"),
            Body = body,
        });
        return (outer, factory);
    }

    private static string RenderTree(SyntaxTree tree)
    {
        using var sw = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(sw, FormattingOptionsFactory.CreateAllman()));
        return sw.ToString();
    }

    [Fact]
    public void FactoryCallSites_RecoversReceiverFromDeadLocal()
    {
        // The compiler elides the <>4__this store when MoveNext never reads it; the singleton
        // load survives as a dead local and becomes the folded call's receiver.
        var (outer, factory) = FactorySite(withDeadLocal: true);
        var tree = new SyntaxTree();
        tree.Members.Add(outer);

        var collapsed = FactoryCallSites.Collapse(outer, "<LeaveProc>d__145", factory);

        Assert.Equal(1, collapsed);
        Assert.Contains("instance.LeaveProc()", RenderTree(tree));
    }

    [Fact]
    public void FactoryCallSites_SkipsStaticSiteWithoutRecoverableReceiver()
    {
        // No store and no dead local: inventing a default receiver would be wrong, so the raw
        // state-machine construction stands (and keeps the machine class referenced).
        var (outer, factory) = FactorySite(withDeadLocal: false);
        var tree = new SyntaxTree();
        tree.Members.Add(outer);

        var collapsed = FactoryCallSites.Collapse(outer, "<LeaveProc>d__145", factory);

        Assert.Equal(0, collapsed);
        Assert.Contains("new <LeaveProc>d__145(0)", RenderTree(tree));
    }

    [Fact]
    public void SelectFactory_MatchesExplicitInterfaceImplementationByTrailingSegment()
    {
        // The machine is named after the full interface method (dashes), the factory's
        // AST name is the dotted explicit form: trailing segments must meet.
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<App-UI-Widgets-IWidget-Close>d__36",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("<>1__state") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("object"),
                    Variables = { new VariableInitializer("<>2__current") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("float"),
                    Variables = { new VariableInitializer("time") },
                },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(
                            new PrimitiveType("int"),
                            "num",
                            new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new InvocationExpression(
                                            new MemberReferenceExpression(new IdentifierExpression("Debug"), "Log"),
                                            new PrimitiveExpression("Now Move On!!"))),
                                        new BreakStatement(),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>2__current"),
                                            new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(8f)))),
                                        new ExpressionStatement(new AssignmentExpression(
                                            new IdentifierExpression("<>1__state"),
                                            new PrimitiveExpression(1))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new BinaryOperatorExpression(
                            new IdentifierExpression("num"),
                            BinaryOperatorType.Equality,
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "App.UI.Widgets.IWidget.Close",
                    ReturnType = new SimpleType("IEnumerator"),
                    Parameters =
                    {
                        new ParameterDeclaration { Type = new PrimitiveType("float"), Name = "time" },
                    },
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(
                            new SimpleType("<App-UI-Widgets-IWidget-Close>d__36"),
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };
        tree.Members.Add(outer);

        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        Assert.Contains("yield return", RenderTree(tree));
    }

    [Fact]
    public void Reconstructs_SwitchWithLeadingZeroDecl_And_SharedStateVarWithDeadLoad()
    {
        var smType = new TypeDeclaration
        {
            Name = "<BootAnimation>d__1",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("float"), Variables = { new VariableInitializer("<height>5__2") } },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new PrimitiveType("int"), "num", new IdentifierExpression("<>1__state")),
                        new IfElseStatement(
                            new BinaryOperatorExpression(
                                new CastExpression(new PrimitiveType("uint"), new IdentifierExpression("num")),
                                BinaryOperatorType.LessThanOrEqual,
                                new PrimitiveExpression(2u)),
                            new BlockStatement
                            {
                                new VariableDeclarationStatement(new PrimitiveType("float"), "num2", new PrimitiveExpression(0f)),
                                new SwitchStatement
                                {
                                    Expression = new IdentifierExpression("num"),
                                    SwitchSections =
                                    {
                                        new SwitchSection
                                        {
                                            CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                            Statements =
                                            {
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<height>5__2"), new PrimitiveExpression(10f))),
                                                new GotoStatement("IL_step"),
                                            },
                                        },
                                        new SwitchSection
                                        {
                                            CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                            Statements =
                                            {
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                                new GotoStatement("IL_step"),
                                            },
                                        },
                                        new SwitchSection
                                        {
                                            CaseLabels = { new CaseLabel(new PrimitiveExpression(2)) },
                                            Statements =
                                            {
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                                new BreakStatement(),
                                            },
                                        },
                                        new SwitchSection
                                        {
                                            CaseLabels = { new CaseLabel() },
                                            Statements =
                                            {
                                                new LabelStatement { Label = "IL_step" },
                                                new IfElseStatement(
                                                    new BinaryOperatorExpression(new IdentifierExpression("<height>5__2"), BinaryOperatorType.GreaterThan, new PrimitiveExpression(0f)),
                                                    new BlockStatement
                                                    {
                                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"), new PrimitiveExpression(1))),
                                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num2"), new IdentifierExpression("<height>5__2"))),
                                                        new GotoStatement("IL_yield"),
                                                    }),
                                                new BreakStatement(),
                                                new LabelStatement { Label = "IL_yield" },
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new IdentifierExpression("num"))),
                                                new ReturnStatement(new PrimitiveExpression(true)),
                                            },
                                        },
                                    },
                                },
                            }),
                        new ReturnStatement(new PrimitiveExpression(false)),
                    },
                },
            },
        };

        var outer = new TypeDeclaration
        {
            Name = "BootTest",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "BootAnimation",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(new SimpleType("<BootAnimation>d__1"), new PrimitiveExpression(0))),
                    },
                },
            },
        };

        var realTree = new SyntaxTree();
        realTree.Members.Add(outer);
        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(realTree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        Assert.Contains("yield return null;", RenderTree(realTree));
    }

    [Fact]
    public void Reconstructs_NestedSwitchInStateIf_ReversedStores_And_BoolResultWithDeadLoad()
    {
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<Blink>d__7",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("float"), Variables = { new VariableInitializer("<timer>5__2") } },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new PrimitiveType("int"), "result", new PrimitiveExpression(0)),
                        new VariableDeclarationStatement(new PrimitiveType("float"), "dead", new PrimitiveExpression(0f)),
                        new VariableDeclarationStatement(
                            new PrimitiveType("int"),
                            "num",
                            new BinaryOperatorExpression(new IdentifierExpression("<>1__state"), BinaryOperatorType.Subtract, new PrimitiveExpression(0))),
                        new IfElseStatement(
                            new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
                            new BlockStatement
                            {
                                new SwitchStatement
                                {
                                    Expression = new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.Subtract, new PrimitiveExpression(1)),
                                    SwitchSections =
                                    {
                                        new SwitchSection
                                        {
                                            CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                            Statements =
                                            {
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(2))),
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new PrimitiveExpression(1))),
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("dead"), new IdentifierExpression("<timer>5__2"))),
                                                new GotoStatement("IL_exit"),
                                            },
                                        },
                                        new SwitchSection
                                        {
                                            CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                            Statements =
                                            {
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(0))),
                                                new GotoStatement("IL_exit"),
                                            },
                                        },
                                    },
                                },
                            },
                            new BlockStatement
                            {
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
                                new GotoStatement("IL_exit"),
                            }),
                        new LabelStatement { Label = "IL_exit" },
                        new ReturnStatement(new BinaryOperatorExpression(
                            new CastExpression(new PrimitiveType("byte"), new IdentifierExpression("result")),
                            BinaryOperatorType.InEquality,
                            new PrimitiveExpression(0))),
                        new ThrowStatement(new NullReferenceExpression()),
                    },
                },
            },
        };

        var outer = new TypeDeclaration
        {
            Name = "BlinkScript",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "Blink",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(new SimpleType("<Blink>d__7"), new PrimitiveExpression(0))),
                    },
                },
            },
        };

        tree.Members.Add(outer);
        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        var output = RenderTree(tree);
        Assert.Contains("yield return null;", output);
        Assert.Contains("yield return 1;", output);
    }

    [Fact]
    public void Reconstructs_SwitchWithGotoCase_And_AliasAssignBeforeBreak()
    {
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<CloseOptions>d__1",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new FieldDeclaration { ReturnType = new SimpleType("DemoScript"), Variables = { new VariableInitializer("<>4__this") } },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new PrimitiveType("int"), "num", new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                        new IfElseStatement(
                                            new BinaryOperatorExpression(
                                                new MemberReferenceExpression(new IdentifierExpression("<>4__this"), "flag"),
                                                BinaryOperatorType.Equality,
                                                new PrimitiveExpression(true)),
                                            new BlockStatement { new GotoCaseStatement { LabelExpression = new PrimitiveExpression(1) } }),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new ObjectCreateExpression(new SimpleType("WaitForEndOfFrame")))),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"), new PrimitiveExpression(0))),
                                        new BreakStatement(),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("<>4__this"), "Done"))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.Equality, new PrimitiveExpression(0))),
                    },
                },
            },
        };

        var outer = new TypeDeclaration
        {
            Name = "DemoScript",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "CloseOptions",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(new SimpleType("<CloseOptions>d__1"), new PrimitiveExpression(0))),
                    },
                },
            },
        };

        tree.Members.Add(outer);
        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        var output = RenderTree(tree);
        Assert.DoesNotContain("goto case", output);
        Assert.Contains("yield return new WaitForEndOfFrame();", output);
        Assert.Contains("Done();", output);
        Assert.DoesNotContain("return false;", output);
    }

    [Fact]
    public void Reconstructs_Win64VertexShakeA_And_Benchmark01Shapes()
    {
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<AnimateVertexColors>d__11",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new FieldDeclaration { ReturnType = new SimpleType("VertexShakeA"), Variables = { new VariableInitializer("<>4__this") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("bool"), Variables = { new VariableInitializer("<changed>5__2") } },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new SimpleType("VertexShakeA"), "self", new IdentifierExpression("<>4__this")),
                        new VariableDeclarationStatement(new PrimitiveType("int"), "num", new IdentifierExpression("<>1__state")),
                        new IfElseStatement(
                            new BinaryOperatorExpression(new IdentifierExpression("<>1__state"), BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
                            new BlockStatement
                            {
                                new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.PostDecrement, new IdentifierExpression("num"))),
                                new IfElseStatement(
                                    new BinaryOperatorExpression(
                                        new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
                                        BinaryOperatorType.ConditionalAnd,
                                        new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(1))),
                                    new BlockStatement { new ReturnStatement(new PrimitiveExpression(false)) }),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                            },
                            new BlockStatement
                            {
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<changed>5__2"), new PrimitiveExpression(true))),
                            }),
                        new IfElseStatement(
                            new IdentifierExpression("<changed>5__2"),
                            new BlockStatement
                            {
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(0.1f)))),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(2))),
                            },
                            new BlockStatement
                            {
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(0.25f)))),
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                            }),
                        new ReturnStatement(new PrimitiveExpression(true)),
                    },
                },
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "VertexShakeA",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "AnimateVertexColors",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(new SimpleType("<AnimateVertexColors>d__11"), new PrimitiveExpression(0))),
                    },
                },
            },
        };
        tree.Members.Add(outer);
        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));
        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
    }

    [Fact]
    public void Reconstructs_SwitchSectionTrampoline_VarDeclState_And_PreservesMovedArmLocal()
    {
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<Tele>d__4",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new FieldDeclaration { ReturnType = new SimpleType("TeleScript"), Variables = { new VariableInitializer("<>4__this") } },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new SimpleType("TeleScript"), "self", new IdentifierExpression("<>4__this")),
                        new VariableDeclarationStatement(new PrimitiveType("int"), "num", new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                        new VariableDeclarationStatement(new PrimitiveType("int"), "count", new PrimitiveExpression(3)),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                                        new VariableDeclarationStatement(new PrimitiveType("int"), "nextState", new PrimitiveExpression(1)),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new IdentifierExpression("nextState"))),
                                        new ReturnStatement(new PrimitiveExpression(true)),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("_"), new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("<>2__current")))),
                                        new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("self"), "Step"), new IdentifierExpression("count"))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new PrimitiveExpression(false)),
                    },
                },
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "TeleScript",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "Tele",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(new SimpleType("<Tele>d__4"), new PrimitiveExpression(0))),
                    },
                },
            },
        };
        tree.Members.Add(outer);
        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        var output = RenderTree(tree);
        Assert.Contains("int count", output);
        Assert.Contains("Step(count);", output);
        Assert.Contains("yield return null;", output);
        Assert.DoesNotContain("ref <>2__current", output);
    }

    [Fact]
    public void FactoryCallSites_FollowsLocalAliasChain()
    {
        var tree = new SyntaxTree();
        var outer = new TypeDeclaration
        {
            Name = "Demo",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new SimpleType("<Run>d__1"), "d", new ObjectCreateExpression(new SimpleType("<Run>d__1"), new PrimitiveExpression(0))),
                        new ExpressionStatement(new AssignmentExpression(new MemberReferenceExpression(new IdentifierExpression("d"), "<>4__this"), new ThisReferenceExpression())),
                        new VariableDeclarationStatement(new SimpleType("<Run>d__1"), "d2", new IdentifierExpression("d")),
                        new ReturnStatement(new IdentifierExpression("d2")),
                    },
                },
            },
        };
        tree.Members.Add(outer);
        var factory = outer.Members.OfType<MethodDeclaration>().Single();

        var collapsed = FactoryCallSites.Collapse(outer, "<Run>d__1", factory);

        Assert.Equal(1, collapsed);
        Assert.Contains("return Run();", RenderTree(tree));
    }

    [Fact]
    public void Reconstructs_RegisterReuseMachineTemp_HoistsAsObject()
    {
        var tree = new SyntaxTree();
        var smType = new TypeDeclaration
        {
            Name = "<WarpText>d__7",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("<>1__state") },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("object"),
                    Variables = { new VariableInitializer("<>2__current") },
                },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(
                            new SimpleType("<WarpText>d__7"),
                            "_WarpText_d__",
                            new DefaultValueExpression(new SimpleType("<WarpText>d__7"))),
                        new VariableDeclarationStatement(
                            new PrimitiveType("int"),
                            "num",
                            new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections =
                            {
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("_WarpText_d__"), new CastExpression(new SimpleType("<WarpText>d__7"), new NullReferenceExpression()))),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                                        new ReturnStatement(new PrimitiveExpression(true)),
                                    },
                                },
                                new SwitchSection
                                {
                                    CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                                    Statements =
                                    {
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("_"), new CastExpression(new PrimitiveType("object"), new IdentifierExpression("_WarpText_d__")))),
                                        new BreakStatement(),
                                    },
                                },
                            },
                        },
                        new ReturnStatement(new PrimitiveExpression(false)),
                    },
                },
            },
        };
        // Attach a TypeResolveResult symbol so EraseRegisterReuseMachineTemps runs identically to a real decompiler AST.
        using var corePe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(object).Assembly.Location);
        var coreResolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var coreComp = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(corePe, coreResolver);
        var fakeMachineType = coreComp.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object).GetDefinition()!;
        smType.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(fakeMachineType));

        var outer = new TypeDeclaration
        {
            Name = "WarpTextExample",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "WarpText",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(new SimpleType("<WarpText>d__7"), new PrimitiveExpression(0))),
                    },
                },
            },
        };
        tree.Members.Add(outer);
        var reasons = new List<(string Type, string Reason)>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add((t, r)));

        Assert.True(rebuilt == 1, $"rebuilt={rebuilt} reasons=[{string.Join(" | ", reasons.Select(r => r.Type + ": " + r.Reason))}]");
        Assert.Empty(reasons);
        var output = RenderTree(tree);
        Assert.Contains("object _WarpText_d__ = default(object);", output);
        Assert.DoesNotContain("<WarpText>d__7 _WarpText_d__", output);
    }

    [Theory]
    // The raw native store to the <>2__current slot (offset 0x18) after an ObjectCreate.
    [InlineData("mov [rax+18h],rcx", true)]
    [InlineData("mov [rcx+18H],rax", true)]
    [InlineData("mov qword ptr [rbx+24],rcx", true)]
    [InlineData("mov [rax+10h],rcx", false)]
    [InlineData("mov [rax+28h],rcx", false)]
    [InlineData("mov rax,rcx", false)]
    [InlineData("cmp byte ptr [rax+18h],0", true)]
    public void StoresToCurrentField_MatchesOnlyTheCurrentSlotDisplacement(string asmText, bool expected) =>
        Assert.Equal(expected, YieldRewriter.StoresToCurrentField(asmText));

    [Fact]
    public void DispatchLayout_SkipsLeadingCommentOnlyEmptyStatements()
    {
        var leadingComment = new EmptyStatement();
        leadingComment.AddLeadingTrivia(new Comment("IL_038f: Expected Obj, but got Ref", CommentType.SingleLine));
        var body = new BlockStatement
        {
            leadingComment,
            new VariableDeclarationStatement(new PrimitiveType("int"), "num", new IdentifierExpression("<>1__state")),
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.Equality, new PrimitiveExpression(0)),
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                    new ReturnStatement(new PrimitiveExpression(true)),
                },
                new BlockStatement
                {
                    new ReturnStatement(new PrimitiveExpression(false)),
                }),
        };
        var labels = new Dictionary<long, string>();
        var layout = DispatchLayout.Build(body, [1L], labels);

        Assert.NotNull(layout);
        var rendered = string.Join("\n", layout!.Select(s => s.ToString()));
        Assert.DoesNotContain("num = <>1__state", rendered);
        Assert.Contains(1L, labels.Keys);
    }

    [Fact]
    public void NormalizeBoolResultReturn_RewritesSwitchBreakResultAssigns()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "result", new PrimitiveExpression(0)),
            new SwitchStatement
            {
                Expression = new IdentifierExpression("state"),
                SwitchSections =
                {
                    new SwitchSection
                    {
                        CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                        Statements =
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
                            new BreakStatement(),
                        },
                    },
                    new SwitchSection
                    {
                        CaseLabels = { new CaseLabel() },
                        Statements =
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(0))),
                            new BreakStatement(),
                        },
                    },
                },
            },
            new ReturnStatement(new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("byte"), new IdentifierExpression("result")),
                BinaryOperatorType.InEquality,
                new PrimitiveExpression(0))),
        };

        YieldRewriter.NormalizeBoolResultReturn(body);
        var rendered = body.ToString();
        Assert.Contains("return true;", rendered);
        Assert.Contains("return false;", rendered);
        Assert.DoesNotContain("result", rendered);
    }

    [Fact]
    public void FactoryCallSites_CollapsesDirectInlineZeroArgNew()
    {
        var factory = new MethodDeclaration
        {
            Name = "FadeOff",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement(),
        };
        var caller = new MethodDeclaration
        {
            Name = "Stop",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("StartCoroutine"),
                    new ObjectCreateExpression(new SimpleType("_FadeOff_d__4"), new PrimitiveExpression(0)))),
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "Events",
            ClassType = ClassType.Class,
            Members = { factory, caller },
        };

        var collapsed = FactoryCallSites.Collapse(outer, "_FadeOff_d__4", factory);
        Assert.Equal(1, collapsed);
        Assert.Contains("StartCoroutine (FadeOff ());", caller.Body.ToString());
        Assert.DoesNotContain("_FadeOff_d__4", caller.Body.ToString());
    }

    [Theory]
    [InlineData(false, true)]
    [InlineData(true, true)]
    [InlineData(false, false)]
    [InlineData(true, false)]
    public void FactoryCallSites_ForwardsTypeArgumentsFromAllocation(bool direct, bool hasWitness)
    {
        AstType[] arguments = hasWitness ? [new SimpleType("TSource")] : [];
        var factory = new MethodDeclaration
        {
            Name = "Iterate",
            ReturnType = new SimpleType("IEnumerator"),
            TypeParameters = { new TypeParameterDeclaration { Name = "TItem" } },
            Body = new BlockStatement(),
        };
        AstType machineType = direct
            ? new MemberType(new SimpleType("Container"), "Iterator", arguments)
            : new SimpleType("Iterator", arguments);
        var allocation = new ObjectCreateExpression(machineType, new PrimitiveExpression(0));
        var consume = new InvocationExpression(new IdentifierExpression("Consume"), direct ? allocation : new IdentifierExpression("iterator"));
        var caller = new MethodDeclaration
        {
            Name = "Start",
            ReturnType = new PrimitiveType("void"),
            TypeParameters = { new TypeParameterDeclaration { Name = "TSource" } },
            Body = new BlockStatement(),
        };
        if (!direct)
        {
            factory.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "argument" });
            caller.Body.Statements.Add(new VariableDeclarationStatement(new SimpleType("var"), "iterator", allocation));
            caller.Body.Statements.Add(new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("iterator"), "argument"), new PrimitiveExpression(7))));
        }
        caller.Body.Statements.Add(new ExpressionStatement(consume));
        var outer = new TypeDeclaration { Name = "Container", ClassType = ClassType.Class, Members = { factory, caller } };

        Assert.Equal(hasWitness ? 1 : 0, FactoryCallSites.Collapse(outer, "Iterator", factory));

        if (hasWitness)
        {
            var call = Assert.IsType<InvocationExpression>(Assert.Single(consume.Arguments));
            var target = Assert.IsType<IdentifierExpression>(call.Target);
            Assert.Equal("Iterate", target.Identifier);
            Assert.Equal("TSource", Assert.IsType<SimpleType>(Assert.Single(target.TypeArguments)).Identifier);
            if (direct) Assert.Empty(call.Arguments);
            else Assert.Equal(7, Assert.IsType<PrimitiveExpression>(Assert.Single(call.Arguments)).Value);
        }
        else Assert.Contains(allocation, caller.Body.Descendants);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void LocalCleanup_PreservesLookupBeforeReadingItsOutput(bool declaresLocal)
    {
        Expression argument = declaresLocal
            ? new OutVarDeclarationExpression(new SimpleType("var"), "value")
            : new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value"));
        var lookup = new InvocationExpression(new IdentifierExpression("Lookup"), argument);
        var declaration = new VariableDeclarationStatement(new PrimitiveType("bool"), "found", lookup);
        var condition = new BinaryOperatorExpression(new IdentifierExpression("value"), BinaryOperatorType.BitwiseAnd,
            new IdentifierExpression("found"));
        var body = new BlockStatement { declaration, new IfElseStatement(condition, new YieldBreakStatement()) };

        LocalCleanup.Run(body);

        Assert.Same(declaration, body.Statements.First());
        Assert.Same(lookup, declaration.Variables.Single().Initializer);
        Assert.Equal("found", Assert.IsType<IdentifierExpression>(condition.Right).Identifier);
    }

    [Fact]
    public void YieldRewriter_RenamesLocalShadowingCoroutineParameter()
    {
        var body = new BlockStatement
        {
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
            new ReturnStatement(new PrimitiveExpression(true)),
            new LabelStatement { Label = "resume_1" },
            new VariableDeclarationStatement(new SimpleType("Result"), "result", new PrimitiveExpression(0)),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Log"), new IdentifierExpression("result"))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Invoke"), new MemberReferenceExpression(new ThisReferenceExpression(), "result"))),
            new ReturnStatement(new PrimitiveExpression(false)),
        };
        var smType = new TypeDeclaration
        {
            Name = "<Post>d__21",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new FieldDeclaration { ReturnType = new SimpleType("Action"), Variables = { new VariableInitializer("result") } },
                new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Body = new BlockStatement() },
            },
        };
        var info = StateMachineInfo.TryCreate(smType)!;
        var labels = new Dictionary<long, string> { [1L] = "resume_1" };
        var parameters = new HashSet<string>(StringComparer.Ordinal) { "result" };

        var ok = YieldRewriter.Rewrite(body, info, labels, parameters, out var failure);
        Assert.True(ok, failure);
        var rendered = body.ToString();
        Assert.Contains("Result result2 = 0;", rendered);
        Assert.Contains("Log (result2);", rendered);
        Assert.Contains("Invoke (result);", rendered);
    }

    [Fact]
    public void YieldRewriter_NormalizesReinterpretBoolReturn()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "result", new PrimitiveExpression(0)),
            new IfElseStatement(
                new IdentifierExpression("flag"),
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
                }),
            new ReturnStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("bool")),
                new IdentifierExpression("result"))),
        };

        YieldRewriter.NormalizeBoolResultReturn(body);
        var rendered = body.ToString();
        Assert.DoesNotContain("Reinterpret", rendered);
        Assert.Contains("return true;", rendered);
        Assert.Contains("return false;", rendered);
    }

    [Fact]
    public void YieldRewriter_InlinesSharedYieldTailWithSetupStatements()
    {
        var body = new BlockStatement
        {
            new IfElseStatement(
                new IdentifierExpression("cond"),
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("nextState"), new PrimitiveExpression(2))),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("seconds"), new PrimitiveExpression(0.1f))),
                    new GotoStatement("IL_yield"),
                },
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("nextState"), new PrimitiveExpression(1))),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("seconds"), new PrimitiveExpression(1.0f))),
                    new GotoStatement("IL_yield"),
                }),
            new LabelStatement { Label = "IL_yield" },
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("wait"), new ObjectCreateExpression(new SimpleType("WaitForSeconds"), new PrimitiveExpression(0f)))),
            new ExpressionStatement(new AssignmentExpression(new MemberReferenceExpression(new IdentifierExpression("wait"), "m_Seconds"), new IdentifierExpression("seconds"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new IdentifierExpression("nextState"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new IdentifierExpression("wait"))),
            new ReturnStatement(new PrimitiveExpression(true)),
        };

        YieldRewriter.InlineSharedStateReturns(body);
        var rendered = body.ToString();
        Assert.DoesNotContain("goto IL_yield;", rendered);
        Assert.Contains("<>1__state = 2;", rendered);
        Assert.Contains("<>1__state = 1;", rendered);
        Assert.Equal(2, body.Descendants.OfType<ReturnStatement>().Count(r => r.Expression is PrimitiveExpression { Value: true }));
    }

    [Fact]
    public void DispatchLayout_RefusesLeadingNativeStatementInsteadOfDeletingIt()
    {
        var stmt = new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Stmt"),
            new PrimitiveExpression("mov [rcx], rax")));
        var body = new BlockStatement
        {
            stmt,
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression(StateMachineInfo.StateField),
                    BinaryOperatorType.Equality, new PrimitiveExpression(0)),
                new BlockStatement { new ReturnStatement(new PrimitiveExpression(true)) },
                new BlockStatement { new ReturnStatement(new PrimitiveExpression(false)) }),
        };
        var labels = new Dictionary<long, string>();

        var layout = DispatchLayout.Build(body, [1L], labels);

        Assert.Null(layout);
        Assert.Contains(stmt, body.Statements);
    }

    [Fact]
    public void NormalizeBoolResultReturn_PreservesNonConstantResultAndItsSideEffects()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "result",
                new InvocationExpression(new IdentifierExpression("ComputeValue"))),
            new GotoStatement("done"),
            new LabelStatement { Label = "done" },
            new ReturnStatement(new BinaryOperatorExpression(
                new IdentifierExpression("result"), BinaryOperatorType.InEquality,
                new PrimitiveExpression(0))),
        };

        YieldRewriter.NormalizeBoolResultReturn(body);

        var rendered = body.ToString();
        Assert.Contains("ComputeValue ()", rendered);
        Assert.Contains("return result != 0;", rendered);
        Assert.DoesNotContain("return false;", rendered);
    }

    [Theory]
    [InlineData(2, 0, true)]
    [InlineData(0, 5, true)]
    [InlineData(0, 0, false)]
    [InlineData(0, 0, true)]
    public void FactoryCallSites_RequiresInitialStateAndSafeArgumentTiming(
        int initialState, int storedState, bool useImmediately)
    {
        var factory = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement(),
        };
        factory.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "count" });
        var callerBody = new BlockStatement
        {
            new VariableDeclarationStatement(new SimpleType("<Run>d__1"), "d",
                new ObjectCreateExpression(new SimpleType("<Run>d__1"), new PrimitiveExpression(initialState))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("d"), StateMachineInfo.StateField),
                new PrimitiveExpression(storedState))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("d"), "count"),
                new UnaryOperatorExpression(UnaryOperatorType.PostIncrement,
                    new IdentifierExpression("counter")))),
        };
        if (!useImmediately)
            callerBody.Statements.Add(new ExpressionStatement(
                new InvocationExpression(new IdentifierExpression("ComputeValue"))));
        callerBody.Statements.Add(new ReturnStatement(new IdentifierExpression("d")));
        var outer = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Class,
            Members =
            {
                factory,
                new MethodDeclaration
                {
                    Name = "Start",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = callerBody,
                },
            },
        };

        var collapsed = FactoryCallSites.Collapse(outer, "<Run>d__1", factory);

        var expectCollapse = initialState == 0 && storedState == 0 && useImmediately;
        Assert.Equal(expectCollapse ? 1 : 0, collapsed);
        if (!expectCollapse)
            Assert.Contains("<Run>d__1", callerBody.ToString());
    }

    [Fact]
    public void GotoSimplifier_DoesNotRetargetBreakIntoSynthesizedLoop()
    {
        var inner = new BlockStatement
        {
            new LabelStatement { Label = "again" },
            new IfElseStatement(new IdentifierExpression("ready"), new BlockStatement
            {
                new BreakStatement(),
                new GotoStatement("again"),
            }),
        };
        var body = new BlockStatement
        {
            new WhileStatement
            {
                Condition = new PrimitiveExpression(true),
                EmbeddedStatement = inner,
            },
        };

        GotoSimplifier.Simplify(body);

        var rendered = body.ToString();
        Assert.Contains("goto again;", rendered);
        Assert.Contains("break;", rendered);
        Assert.Equal(1, rendered.Split("while").Length - 1);
    }

    [Fact]
    public void LocalCleanup_DoesNotMoveSideEffectingTempIntoBranch()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value",
                new InvocationExpression(new IdentifierExpression("ComputeValue"))),
            new IfElseStatement(new IdentifierExpression("ready"), new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("Use"), new IdentifierExpression("value"))),
            }),
        };

        LocalCleanup.Run(body);

        var rendered = body.ToString();
        Assert.Contains("int value = ComputeValue ();", rendered);
        Assert.Contains("Use (value)", rendered);
    }

    [Fact]
    public void TempInliner_DoesNotDelayMemberReadIntoBranch()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value",
                new MemberReferenceExpression(new IdentifierExpression("widget"), "Value")),
            new VariableDeclarationStatement(new PrimitiveType("int"), "other",
                new PrimitiveExpression(1)),
            new IfElseStatement(new IdentifierExpression("ready"), new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("Use"), new IdentifierExpression("value"))),
            }),
        };

        TempInliner.Run(body);

        var rendered = body.ToString();
        Assert.Contains("int value = widget.Value;", rendered);
        Assert.Contains("Use (value)", rendered);
    }

    [Fact]
    public void FactoryCallSites_MatchesAndCollapsesGetUninitializedObjectStateMachine()
    {
        var outer = new TypeDeclaration { Name = "SampleOwner", ClassType = ClassType.Class };
        var factory = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new SimpleType("IEnumerator"),
            Body = new BlockStatement(),
        };
        outer.Members.Add(factory);

        var alloc = new CastExpression(
            new SimpleType("<Run>d__1"),
            new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("RuntimeHelpers"), "GetUninitializedObject"),
                new TypeOfExpression(new SimpleType("<Run>d__1"))));
        var caller = new MethodDeclaration
        {
            Name = "Trigger",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("<Run>d__1"), "d", alloc),
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new IdentifierExpression("d"), "<>1__state"),
                    new PrimitiveExpression(0))),
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new IdentifierExpression("d"), "<>4__this"),
                    new ThisReferenceExpression())),
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("StartCoroutine"),
                    new IdentifierExpression("d"))),
            },
        };
        outer.Members.Add(caller);

        var collapsed = FactoryCallSites.Collapse(outer, "<Run>d__1", factory);
        Assert.Equal(1, collapsed);
        var rendered = caller.Body.ToString();
        Assert.Contains("StartCoroutine (Run ())", rendered);
        Assert.DoesNotContain("GetUninitializedObject", rendered);
    }

    [Fact]
    public void YieldRewriter_NormalizesDefaultValueIntResultReturn()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "result",
                new DefaultValueExpression(new PrimitiveType("int"))),
            new IfElseStatement(
                new BinaryOperatorExpression(
                    new CastExpression(new PrimitiveType("uint"), new IdentifierExpression("<>1__state")),
                    BinaryOperatorType.LessThan,
                    new PrimitiveExpression(2u)),
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                    new IfElseStatement(
                        new IdentifierExpression("gameOver"),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                        }),
                }),
            new ReturnStatement(new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("byte"), new IdentifierExpression("result")),
                BinaryOperatorType.InEquality,
                new PrimitiveExpression(0))),
        };

        YieldRewriter.NormalizeBoolResultReturn(body);
        var rendered = body.ToString();
        Assert.Contains("return true;", rendered);
        Assert.Contains("return false;", rendered);
        Assert.DoesNotContain("(byte)result != 0", rendered);
        Assert.DoesNotContain("int result", rendered);
    }

    [Fact]
    public void DispatchNormalizer_NormalizesElseIfStateArm()
    {
        var body = new BlockStatement
        {
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.LessThanOrEqual, new PrimitiveExpression(1)),
                new BlockStatement { new ReturnStatement(new PrimitiveExpression(true)) },
                new IfElseStatement(
                    new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(2)),
                    new BlockStatement
                    {
                        new IfElseStatement(
                            new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.Equality, new PrimitiveExpression(3)),
                            new BlockStatement { new GotoStatement("arm3") }),
                        new ReturnStatement(new PrimitiveExpression(false)),
                    },
                    new BlockStatement { new GotoStatement("arm2") })),
        };

        DispatchNormalizer.Normalize(body, new HashSet<string> { "num" }, nested: false);
        var elseIf = Assert.IsType<IfElseStatement>(Assert.IsType<IfElseStatement>(body.Statements.Single()).FalseStatement);
        var innerBlock = Assert.IsType<BlockStatement>(elseIf.TrueStatement);
        var innerIf = Assert.IsType<IfElseStatement>(innerBlock.Statements.Single());
        Assert.NotNull(innerIf.FalseStatement);
        Assert.Contains("return false;", innerIf.FalseStatement!.ToString());
    }

    [Fact]
    public void YieldRewriter_RemovesUnreachableGotoToBoolReturnAfterAllBranchesExit()
    {
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "result", new DefaultValueExpression(new PrimitiveType("int"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "num", new IdentifierExpression("<>1__state")),
            new IfElseStatement(
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.LessThanOrEqual, new PrimitiveExpression(1)),
                new BlockStatement
                {
                    new IfElseStatement(
                        new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(0))),
                            new IfElseStatement(
                                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(1)),
                                new BlockStatement { new GotoStatement("IL_02c3") }),
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                        },
                        new BlockStatement
                        {
                            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                        }),
                    new IfElseStatement(
                        new IdentifierExpression("done"),
                        new BlockStatement { new GotoStatement("IL_019d") }),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
                },
                new IfElseStatement(
                    new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(2)),
                    new BlockStatement
                    {
                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(0))),
                        new IfElseStatement(
                            new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.Equality, new PrimitiveExpression(3)),
                            new BlockStatement
                            {
                                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                                new GotoStatement("IL_01f1"),
                            }),
                    },
                    new BlockStatement
                    {
                        new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
                        new GotoStatement("IL_019d"),
                    })),
            new GotoStatement("IL_02c3"),
            new LabelStatement { Label = "IL_026f" },
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>1__state"), new IdentifierExpression("num"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(1))),
            new GotoStatement("IL_02c3"),
            new LabelStatement { Label = "IL_02c3" },
            new ReturnStatement(new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("byte"), new IdentifierExpression("result")),
                BinaryOperatorType.InEquality,
                new PrimitiveExpression(0))),
            new LabelStatement { Label = "IL_01f1" },
            new IfElseStatement(
                new IdentifierExpression("rising"),
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"), new PrimitiveExpression(3))),
                    new GotoStatement("IL_026f"),
                }),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), new PrimitiveExpression(0))),
            new GotoStatement("IL_02c3"),
            new LabelStatement { Label = "IL_019d" },
            new IfElseStatement(
                new IdentifierExpression("waiting"),
                new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("<>2__current"), new NullReferenceExpression())),
                    new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"), new PrimitiveExpression(2))),
                    new GotoStatement("IL_026f"),
                }),
            new GotoStatement("IL_01f1"),
        };

        var smType = new TypeDeclaration
        {
            Name = "<BootAnimation>d__19",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Body = body },
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "GameControllerScript",
            ClassType = ClassType.Class,
            Members =
            {
                smType,
                new MethodDeclaration
                {
                    Name = "BootAnimation",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement { new ReturnStatement(new ObjectCreateExpression(new SimpleType("<BootAnimation>d__19"), new PrimitiveExpression(0))) },
                },
            },
        };
        var tree = new SyntaxTree { Members = { outer } };
        var reasons = new List<string>();
        var rebuilt = CoroutineTransform.Apply(tree, (t, r) => reasons.Add($"{t}: {r}"));
        var cloned = (BlockStatement)body.Clone();
        YieldRewriter.NormalizeBoolResultReturn(cloned);
        Assert.True(rebuilt == 1 && reasons.Count == 0, $"rebuilt={rebuilt} reasons=[{string.Join("; ", reasons)}]\nAFTER_NORM:\n{cloned}");
    }

    private static SyntaxTree IteratorTree(Statement? extra)
    {
        var case0 = new SwitchSection
        {
            CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
            Statements =
            {
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("<>1__state"), new PrimitiveExpression(-1))),
            },
        };
        if (extra is not null) case0.Statements.Add(extra);
        case0.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("<>2__current"), new PrimitiveExpression(1))));
        case0.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("<>1__state"), new PrimitiveExpression(1))));
        case0.Statements.Add(new BreakStatement());
        var machine = new TypeDeclaration
        {
            Name = "<Run>d__0",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("int"), Variables = { new VariableInitializer("<>1__state") } },
                new FieldDeclaration { ReturnType = new PrimitiveType("object"), Variables = { new VariableInitializer("<>2__current") } },
                new MethodDeclaration
                {
                    Name = "MoveNext",
                    ReturnType = new PrimitiveType("bool"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new PrimitiveType("int"), "num",
                            new IdentifierExpression("<>1__state")),
                        new SwitchStatement
                        {
                            Expression = new IdentifierExpression("num"),
                            SwitchSections = { case0 },
                        },
                        new ReturnStatement(new BinaryOperatorExpression(
                            new IdentifierExpression("num"), BinaryOperatorType.Equality,
                            new PrimitiveExpression(0))),
                    },
                },
            },
        };
        var outer = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Class,
            Members =
            {
                machine,
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new SimpleType("IEnumerator"),
                    Body = new BlockStatement
                    {
                        new ReturnStatement(new ObjectCreateExpression(
                            new SimpleType("<Run>d__0"), new PrimitiveExpression(0))),
                    },
                },
            },
        };
        return new SyntaxTree { Members = { outer } };
    }

    [Fact]
    public void IteratorGate_CleanBody_ReconstructsBelowCSharp13()
    {
        var tree = IteratorTree(null);
        var reasons = new List<string>();
        Assert.Equal(1, CoroutineTransform.Apply(tree, LanguageVersion.CSharp9_0, (t, r) => reasons.Add(r)));
        Assert.Empty(reasons);
    }

    [Theory]
    [InlineData("unsafe-block")]
    [InlineData("byref-like-local")]
        public void IteratorGate_RefUnsafeBody_DeclinesBelowCSharp13(string shape)
    {
        Statement extra = shape switch
        {
            "unsafe-block" => new UnsafeStatement
            {
                Body = new BlockStatement
                {
                    new ExpressionStatement(new CastExpression(
                        new ComposedType { BaseType = new PrimitiveType("int"), PointerRank = 1 },
                        new PrimitiveExpression(0))),
                },
            },
            "pointer-type" => new ExpressionStatement(new CastExpression(
                new ComposedType { BaseType = new PrimitiveType("int"), PointerRank = 1 },
                new PrimitiveExpression(0))),
            "byref-like-local" => new VariableDeclarationStatement(
                new SimpleType("Span", new PrimitiveType("int")), "span",
                new DefaultValueExpression(new SimpleType("Span", new PrimitiveType("int")))),
            _ => new VariableDeclarationStatement(
                new ComposedType { BaseType = new PrimitiveType("int"), HasRefSpecifier = true },
                "alias", new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("num"))),
        };
        var tree = IteratorTree(extra);
        var reasons = new List<string>();
        Assert.Equal(0, CoroutineTransform.Apply(tree, LanguageVersion.CSharp9_0, (t, r) => reasons.Add(r)));
        Assert.Contains(reasons, r => r.Contains("C# 13 ref/unsafe") && r.Contains(shape));
        // Machine retained exactly as decompiled.
        Assert.Contains("class <Run>d__0", RenderTree(tree));
    }

    [Fact]
    public void IteratorExtraction_PointerSegment_ReconstructsBelowCSharp13()
    {
        var tree = IteratorTree(new ExpressionStatement(new CastExpression(
            new ComposedType { BaseType = new PrimitiveType("int"), PointerRank = 1 },
            new PrimitiveExpression(0))));
        var reasons = new List<string>();

        Assert.Equal(1, CoroutineTransform.Apply(tree, LanguageVersion.CSharp9_0, (t, r) => reasons.Add(r)));
        Assert.Empty(reasons);
        var output = RenderTree(tree);
        Assert.Contains("IteratorUnsafeSegment0", output);
        Assert.Contains("yield return", output);
    }

    [Fact]
    public void IteratorGate_RefUnsafeBody_ReconstructsAtCSharp13()
    {
        var tree = IteratorTree(new UnsafeStatement
        {
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Touch"))),
            },
        });
        var reasons = new List<string>();
        Assert.Equal(1, CoroutineTransform.Apply(tree, LanguageVersion.CSharp13_0, (t, r) => reasons.Add(r)));
        Assert.Empty(reasons);
    }
}
