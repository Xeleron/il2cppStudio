using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

/// <summary>
/// One shape per test for the expression-level transforms. These rules are cheap to get wrong in a way that is only
/// visible in a full export (a pass that fires where it should not, or stops firing after an unrelated refactor), so
/// each one is pinned to the smallest syntax tree that reaches it.
/// </summary>
public sealed class TransformTests
{
    [Fact]
    public void NormalizingIteratorReturnsPreservesTheNestedPredicate()
    {
        var predicateBody = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "result", new PrimitiveExpression(1)),
            new ReturnStatement(new BinaryOperatorExpression(
                new IdentifierExpression("result"), BinaryOperatorType.InEquality, new PrimitiveExpression(0))),
        };
        var body = new BlockStatement
        {
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Wait"),
                new AnonymousMethodExpression { Body = predicateBody })),
        };

        YieldRewriter.NormalizeBoolResultReturn(body);

        Assert.IsType<VariableDeclarationStatement>(predicateBody.Statements.First());
        Assert.IsType<ReturnStatement>(predicateBody.Statements.Last());
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void IteratorDispatchKeepsStateZeroFallthroughAheadOfResumedArms(bool hasEntryRemainder)
    {
        var resumed = new ReturnStatement(new PrimitiveExpression(false));
        var entry = new ReturnStatement(new PrimitiveExpression(true));
        var body = new BlockStatement
        {
            new IfElseStatement(new BinaryOperatorExpression(
                new IdentifierExpression(StateMachineInfo.StateField), BinaryOperatorType.Equality,
                new PrimitiveExpression(1)), new BlockStatement { resumed }),
        };
        if (hasEntryRemainder) body.Statements.Add(entry);
        var labels = new Dictionary<long, string>();
        var layout = DispatchLayout.Build(body, [1L], labels);

        if (!hasEntryRemainder)
        {
            Assert.Null(layout);
            return;
        }

        Assert.Collection(Assert.IsType<List<Statement>>(layout),
            statement => Assert.Equal(DispatchLayout.RestLabel, Assert.IsType<GotoStatement>(statement).Label),
            statement => Assert.Equal(labels[1], Assert.IsType<LabelStatement>(statement).Label),
            statement => Assert.Same(resumed, statement),
            statement => Assert.Equal(DispatchLayout.RestLabel, Assert.IsType<LabelStatement>(statement).Label),
            statement => Assert.Same(entry, statement));
    }

    [Fact]
    public void IteratorScopeKeepsOutLocalDistinctFromFactoryParameter()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(string).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var types = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var valueType = types.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.String);
        var local = new ICSharpCode.Decompiler.IL.ILVariable(ICSharpCode.Decompiler.IL.VariableKind.Local, valueType);
        var localBinding = new ICSharpCode.Decompiler.Semantics.ILVariableResolveResult(local);
        var declaration = new OutVarDeclarationExpression(new SimpleType("var"), "item");
        declaration.Variable.AddAnnotation(localBinding);
        var use = new IdentifierExpression("item");
        use.AddAnnotation(localBinding);
        var parameterUse = new IdentifierExpression("item");
        var body = new BlockStatement
        {
            new IfElseStatement(new InvocationExpression(new IdentifierExpression("TryRead"), declaration),
                new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Consume"), use))),
            new YieldReturnStatement { Expression = parameterUse },
        };

        ScopeRepair.Run(body, new Dictionary<string, AstType>(), new HashSet<string> { "item", "item2" });

        Assert.Equal("item3", declaration.Variable.Name);
        Assert.Equal("item3", use.Identifier);
        Assert.Equal("item", parameterUse.Identifier);
    }

    [Fact]
    public void RemovesStoreIntoThis()
    {
        var tree = TreeWithBody(
            new ExpressionStatement(new AssignmentExpression(new ThisReferenceExpression(), new PrimitiveExpression(1))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Keep"))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("this = ", output);
        Assert.Contains("Keep();", output);
    }

    [Fact]
    public void StripsBoxingCastFromAssignment()
    {
        var cast = new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value"));
        var tree = TreeWithBody(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("target"), cast)));

        CompileFixups.Apply(tree);

        Assert.Contains("target = value;", Render(tree));
    }

    [Fact]
    public void KeepsCastWhenItIsNotTheValueBeingStored()
    {
        // (object)value passed as an argument is a real boxing conversion; only an assignment of it is redundant.
        var call = new InvocationExpression(new IdentifierExpression("Take"),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CompileFixups.Apply(tree);

        Assert.Contains("Take((object)value);", Render(tree));
    }

    [Fact]
    public void TurnsAddressOfReinterpretCastIntoAsPointer()
    {
        var tree = TreeWithBody(new VariableDeclarationStatement(new SimpleType("Vector3"), "copy",
            new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                new CastExpression(PointerTo("Vector3"), ReinterpretCall("Vector3", "slot")))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("AsPointer<Vector3>(slot)", output);
        Assert.DoesNotContain("(Vector3*)", output);
    }

    [Fact]
    public void TurnsStoreThroughReinterpretIntoAsRef()
    {
        var store = new AssignmentExpression(
            new MemberReferenceExpression(ReinterpretCall("Vector3", "slot"), "Length"),
            new IdentifierExpression("length"));
        var tree = TreeWithBody(new ExpressionStatement(store));

        CompileFixups.Apply(tree);

        Assert.Contains("AsRef<Vector3>(slot).Length = length;", Render(tree));
    }

    [Fact]
    public void MaterializesRefLiteralWhenTheCallIsTheWholeStatement()
    {
        var call = new InvocationExpression(new IdentifierExpression("Clock"),
            new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0f)));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("var __ref", output);
        Assert.Contains("Clock(ref __ref", output);
    }

    [Fact]
    public void MaterializesRefLiteralThatIsAConditionItself()
    {
        // `if (Clock(ref 0f))` is CS1510 like any other by-ref literal. Only the type is taken from the literal, so
        // the temporary cannot be mistyped; the earlier rule left this shape alone and it stayed an error (measured:
        // 87 with the hoist, 88 without).
        var call = new InvocationExpression(new IdentifierExpression("Clock"),
            new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0f)));
        var tree = TreeWithBody(new IfElseStatement(call, new BlockStatement()));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Clock(ref 0f)", output);
        Assert.Contains("ref ", output);
    }

    [Fact]
    public void MarksPointerUserUnsafe()
    {
        var tree = TreeWithBody(
            new VariableDeclarationStatement(PointerTo("int"), "numberPointer"),
            new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                new IdentifierExpression("numberPointer"))));

        CompileHygiene.RefreshUnsafe(tree);

        Assert.Contains("unsafe", Render(tree));
    }

    [Fact]
    public void MarksFixedBufferUserUnsafeOnlyInOwningType()
    {
        // A fixed-size buffer element access needs an unsafe context
        // (CS1666) but has no pointer syntax; the declaration node is not a
        // pointer-typed field, so it must be collected explicitly. A
        // same-named ordinary field in another type must not inherit it.
        var bufferUser = new MethodDeclaration
        {
            Name = "Read",
            ReturnType = new PrimitiveType("byte"),
            Modifiers = Modifiers.Public,
            Body = new BlockStatement
            {
                new ReturnStatement(new IndexerExpression(
                    new IdentifierExpression("data"), new PrimitiveExpression(0))),
            },
        };
        var owner = new TypeDeclaration
        {
            Name = "Owner",
            ClassType = ClassType.Struct,
            Modifiers = Modifiers.Public,
            Members =
            {
                new FixedFieldDeclaration
                {
                    ReturnType = new PrimitiveType("byte"),
                    Modifiers = Modifiers.Public,
                    Variables = { new FixedVariableInitializer("data", new PrimitiveExpression(16)) },
                },
                bufferUser,
            },
        };
        var otherUser = new MethodDeclaration
        {
            Name = "Read",
            ReturnType = new PrimitiveType("byte"),
            Modifiers = Modifiers.Public,
            Body = new BlockStatement
            {
                new ReturnStatement(new IndexerExpression(
                    new IdentifierExpression("data"), new PrimitiveExpression(0))),
            },
        };
        var other = new TypeDeclaration
        {
            Name = "Other",
            ClassType = ClassType.Class,
            Modifiers = Modifiers.Public,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = new ComposedType { BaseType = new PrimitiveType("byte"), ArraySpecifiers = { new ArraySpecifier() } },
                    Modifiers = Modifiers.Public,
                    Variables = { new VariableInitializer("data") },
                },
                otherUser,
            },
        };
        var tree = new SyntaxTree();
        tree.Members.Add(owner);
        tree.Members.Add(other);

        CompileHygiene.RefreshUnsafe(tree);

        Assert.True(bufferUser.Modifiers.HasFlag(Modifiers.Unsafe));
        Assert.False(otherUser.Modifiers.HasFlag(Modifiers.Unsafe));
    }

    [Fact]
    public void SafeIteratorSplitsPointerUsingVariableDeclaration()
    {
        var pointer = new ComposedType { BaseType = new PrimitiveType("int"), PointerRank = 1 };
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("var"), "p",
                    new CastExpression(pointer, new IdentifierExpression("addr"))),
                new YieldReturnStatement { Expression = new IdentifierExpression("p") },
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileHygiene.RefreshUnsafe(tree);

        var output = Render(tree);
        Assert.Contains("var p;", output);
        Assert.Contains("p = (int*)addr;", output);
        Assert.Contains("yield return p;", output);
    }

    [Fact]
    public void SafeIteratorKeepsPointerTypedDeclaration()
    {
        var pointer = new ComposedType { BaseType = new PrimitiveType("int"), PointerRank = 1 };
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(pointer,
                    "p", new CastExpression(pointer.Clone(), new IdentifierExpression("addr"))),
                new YieldReturnStatement { Expression = new IdentifierExpression("p") },
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileHygiene.RefreshUnsafe(tree);

        var output = Render(tree);
        Assert.Contains("int* p = (int*)addr;", output);
        Assert.DoesNotContain("var p;", output);
    }

    [Fact]
    public void CallBindingRepair_InvokesZeroArgMethodGroupInBooleanContext()
    {
        var receiver = new TypeDeclaration
        {
            Name = "Receiver",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "IsDone",
                    ReturnType = new PrimitiveType("bool"),
                    Modifiers = Modifiers.Public,
                    Body = new BlockStatement { new ReturnStatement(new PrimitiveExpression(true)) },
                },
            },
        };
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("Receiver"), "receiver", new NullReferenceExpression()),
                new IfElseStatement(
                    new MemberReferenceExpression(new IdentifierExpression("receiver"), "IsDone"),
                    new BlockStatement()),
            },
        };
        var target = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(target);
        tree.Members.Add(receiver);

        CallBindingRepair.Apply(tree);

        Assert.Contains("if (receiver.IsDone())", Render(tree));
    }

    [Fact]
    public void CallBindingRepair_KeepsFieldAccessInBooleanContext()
    {
        var receiver = new TypeDeclaration
        {
            Name = "Receiver",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration { ReturnType = new PrimitiveType("bool"), Variables = { new VariableInitializer("IsDone") } },
            },
        };
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("Receiver"), "receiver", new NullReferenceExpression()),
                new IfElseStatement(
                    new MemberReferenceExpression(new IdentifierExpression("receiver"), "IsDone"),
                    new BlockStatement()),
            },
        };
        var target = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(target);
        tree.Members.Add(receiver);

        CallBindingRepair.Apply(tree);

        var output = Render(tree);
        Assert.Contains("if (receiver.IsDone)", output);
        Assert.DoesNotContain("IsDone()", output);
    }

    [Fact]
    public void RemovesEmptyIfWithPureCondition()
    {
        var tree = TreeWithBody(
            new IfElseStatement(new IdentifierExpression("flag"), new BlockStatement()),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Keep"))));

        EmptyIfRemover.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("if (flag)", output);
        Assert.Contains("Keep();", output);
    }

    [Fact]
    public void DropsLocalDeclarationThatRepeatsAParameter()
    {
        // The coroutine reconstruction copies the signature and then also declares every lifted state-machine field,
        // so a field that mirrors a parameter comes back as a second declaration of that name (CS0136).
        var tree = TreeWithMethod(new SimpleType("Mode"), [Parameter("Mode", "mode")],
            new VariableDeclarationStatement(new SimpleType("Mode"), "mode", new DefaultValueExpression(new SimpleType("Mode"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("mode"), new IdentifierExpression("next"))));

        LocalNameCollisionRepair.DropParameterShadowingDeclarations(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Mode mode =", output);
        Assert.Contains("mode = next;", output);
    }

    [Fact]
    public void KeepsLocalDeclarationWhoseTypeDiffersFromTheParameter()
    {
        var tree = TreeWithMethod(new SimpleType("Mode"), [Parameter("Other", "mode")],
            new VariableDeclarationStatement(new SimpleType("Mode"), "mode", new DefaultValueExpression(new SimpleType("Mode"))));

        LocalNameCollisionRepair.DropParameterShadowingDeclarations(tree);

        Assert.Contains("Mode mode =", Render(tree));
    }

    [Fact]
    public void AddsThrowTailToValueBodyThatCanFallThrough()
    {
        var tree = TreeWithMethod(new PrimitiveType("bool"), [],
            new IfElseStatement(new IdentifierExpression("flag"), new ReturnStatement(new PrimitiveExpression(true))));

        ReturnPathRepair.Apply(tree);

        Assert.Contains("throw null;", Render(tree));
    }

    [Fact]
    public void LeavesValueBodyThatAlwaysReturnsAlone()
    {
        // Both branches return, so there is no tail to invent and no unreachable statement to add.
        var tree = TreeWithMethod(new PrimitiveType("bool"), [],
            new IfElseStatement(new IdentifierExpression("flag"),
                new ReturnStatement(new PrimitiveExpression(true)),
                new ReturnStatement(new PrimitiveExpression(false))));

        ReturnPathRepair.Apply(tree);

        Assert.DoesNotContain("throw null;", Render(tree));
    }

    [Theory]
    [InlineData("return", 0)]
    [InlineData("nested-return", 0)]
    [InlineData("complete-switch", 0)]
    [InlineData("cleanup", 1)]
    [InlineData("incomplete-switch", 1)]
    public void ReturnPathRepair_OnlyAppendsATailWhenTheLabeledExitCanFallThrough(string shape, int expected)
    {
        var selector = new SwitchStatement { Expression = new IdentifierExpression("mode") };
        selector.SwitchSections.Add(new SwitchSection
        {
            CaseLabels = { new CaseLabel { Expression = new PrimitiveExpression(1) } },
            Statements = { new ReturnStatement(new PrimitiveExpression(true)) },
        });
        if (shape == "complete-switch")
            selector.SwitchSections.Add(new SwitchSection
            {
                CaseLabels = { new CaseLabel() },
                Statements = { new ReturnStatement(new PrimitiveExpression(false)) },
            });
        Statement tail = shape switch
        {
            "return" => new ReturnStatement(new PrimitiveExpression(true)),
            "nested-return" => new BlockStatement { new ReturnStatement(new PrimitiveExpression(true)) },
            "cleanup" => new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Cleanup"))),
            _ => selector,
        };
        var tree = TreeWithMethod(new PrimitiveType("bool"), [Parameter("int", "mode")],
            new GotoStatement("dispatch_tail_0"), new LabelStatement { Label = "dispatch_tail_0" }, tail);

        Assert.Equal(expected, ReturnPathRepair.Apply(tree));
    }

    [Theory]
    [InlineData(true, 0)]
    [InlineData(false, 1)]
    public void ReturnPathRepair_OnlyCountsBreaksOwnedByTheEndlessLoop(bool nested, int expected)
    {
        Statement exit = new BreakStatement();
        if (nested)
            exit = new ForeachStatement
            {
                VariableType = new SimpleType("var"), VariableDesignation = new SingleVariableDesignation { Identifier = "item" },
                InExpression = new IdentifierExpression("items"),
                EmbeddedStatement = new BlockStatement { exit },
            };
        var tree = TreeWithMethod(new PrimitiveType("bool"), [], new WhileStatement
        {
            Condition = new ParenthesizedExpression(new PrimitiveExpression(true)), EmbeddedStatement = new BlockStatement { exit },
        });

        Assert.Equal(expected, ReturnPathRepair.Apply(tree));
    }

    [Fact]
    public void ReturnPathRepair_TrailingDeadLabelAfterReturnDoesNotForceThrowTail()
    {
        // The lifter emits a label at every join, including the final one. A trailing
        // label nobody jumps to is dead text: the preceding return already covers every
        // path, so no `throw null;` may be appended.
        var tree = TreeWithMethod(new PrimitiveType("bool"), [],
            new ReturnStatement(new PrimitiveExpression(true)),
            new LabelStatement { Label = "dispatch_tail_dead" });

        Assert.Equal(0, ReturnPathRepair.Apply(tree));
        Assert.DoesNotContain("throw null;", Render(tree));
    }

    [Fact]
    public void ReturnPathRepair_TrailingTargetedLabelAfterReturnStillForcesThrowTail()
    {
        // A goto elsewhere in the body targets the trailing label, making the code after
        // it a genuine fallthrough entry: the tail must still be appended.
        var tree = TreeWithMethod(new PrimitiveType("bool"), [],
            new GotoStatement("dispatch_tail_live"),
            new ReturnStatement(new PrimitiveExpression(true)),
            new LabelStatement { Label = "dispatch_tail_live" },
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Cleanup"))));

        Assert.Equal(1, ReturnPathRepair.Apply(tree));
        Assert.Contains("throw null;", Render(tree));
    }

    [Fact]
    public void ReturnPathRepair_DoesNotTreatANestedLambdaReturnAsTheOuterReturnType()
    {
        var nested = new LambdaExpression { Body = new BlockStatement { new ReturnStatement(new PrimitiveExpression(true)) } };
        var outer = new LambdaExpression { Body = new BlockStatement
        {
            new VariableDeclarationStatement(new SimpleType("Func"), "nested", nested),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Consume"), new IdentifierExpression("nested"))),
        } };
        var tree = TreeWithBody(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Run"), outer)));

        Assert.Equal(0, ReturnPathRepair.Apply(tree));
    }

    [Fact]
    public void LeavesIteratorBodyAlone()
    {
        var tree = TreeWithMethod(new SimpleType("IEnumerator"), [],
            new YieldReturnStatement { Expression = new NullReferenceExpression() });

        ReturnPathRepair.Apply(tree);

        Assert.DoesNotContain("throw null;", Render(tree));
    }

    [Fact]
    public void DropsIncrementOfALiteral()
    {
        var tree = TreeWithBody(new ExpressionStatement(
            new UnaryOperatorExpression(UnaryOperatorType.PostDecrement, new PrimitiveExpression(0))));

        NonAssignableStoreDropper.Apply(tree);

        Assert.DoesNotContain("0--", Render(tree));
    }

    [Fact]
    public void GivesMissingTrueBranchAnEmptyBlock()
    {
        // `if (flag) else { }` does not parse; the missing true branch gets its block.
        var ifs = new IfElseStatement
        {
            Condition = new IdentifierExpression("flag"),
            FalseStatement = new BlockStatement(),
        };
        var tree = TreeWithBody(ifs);

        EmptyIfRemover.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("flag)\n\t\telse", output);
        Assert.Contains("else", output);
    }

    [Fact]
    public void DropsStoreToComputedExpressionOnlyWhenSideEffectFree()
    {
        // `(value - 1) = 0;` names no storage (CS0131) and records nothing observable;
        // the same store with a call on the right keeps the call and drops the invalid target.
        ExpressionStatement Store(Expression right) => new(new AssignmentExpression(
            new ParenthesizedExpression(new BinaryOperatorExpression(
                new IdentifierExpression("value"), BinaryOperatorType.Subtract, new PrimitiveExpression(1))),
            AssignmentOperatorType.Assign, right));
        var tree = TreeWithBody(
            Store(new PrimitiveExpression(0)),
            Store(new InvocationExpression(new IdentifierExpression("Take"))));

        NonAssignableStoreDropper.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("(value - 1) = 0", output);
        Assert.DoesNotContain("(value - 1) = Take()", output);
        Assert.Contains("Take();", output);
    }

    [Fact]
    public void InvalidStoreWithCastAsmKeepsVisibleEvaluation()
    {
        // `(0) = (int)NativeIntrinsics.Asm("init_flag");` cannot assign to a literal. The cast around
        // the call is not a statement expression, so the call itself is kept as the statement.
        var tree = TreeWithBody(new ExpressionStatement(new AssignmentExpression(
            new ParenthesizedExpression(new PrimitiveExpression(0)), AssignmentOperatorType.Assign,
            new CastExpression(new PrimitiveType("int"), new InvocationExpression(
                new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("NativeIntrinsics")), "Asm"),
                new PrimitiveExpression("init_flag"))))));

        NonAssignableStoreDropper.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("(0) =", output);
        Assert.Contains("NativeIntrinsics.Asm(\"init_flag\");", output);
    }

    [Fact]
    public void KeepsDeconstructionDeclarationWithDiscardElement()
    {
        // `var (num, _) = tuple;` declares num: the discard element stores nothing, but
        // the declaration is storage, so the statement is not a store to nowhere.
        var decl = new DeclarationExpression
        {
            Type = new PrimitiveType("var"),
            Designation = new SingleVariableDesignation { Identifier = "num" },
        };
        var tree = TreeWithBody(new ExpressionStatement(new AssignmentExpression(
            decl, AssignmentOperatorType.Assign, new IdentifierExpression("tuple"))));

        NonAssignableStoreDropper.Apply(tree);

        var output = Render(tree);
        Assert.Contains("num", output);
        Assert.Contains("tuple", output);
    }

    [Fact]
    public void RenamesCollidingParameterButNotReceiverTypeReference()
    {
        // A parameter named like a type used in the body is renamed so the type stops
        // being hidden; a receiver spelled as a type reference is a genuine type access
        // and keeps the type name (renaming it would rebind the access to the local).
        var access = new MemberReferenceExpression(
            new TypeReferenceExpression(new SimpleType("Point")), "y");
        var tree = TreeWithMethod(new PrimitiveType("void"), [Parameter("Vec", "Point")],
            new VariableDeclarationStatement(new SimpleType("Point"), "other",
                new DefaultValueExpression(new SimpleType("Point"))),
            new ExpressionStatement(access));

        LocalNameCollisionRepair.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Vec Point2", output);
        Assert.Contains("Point.y;", output);
        Assert.Contains("Point other", output);
    }

    [Fact]
    public void UnaddressesAddressOfInsideAnIterator()
    {
        // An iterator frame lives on the heap, so `&local` cannot compile there (CS9239); the struct's stack address
        // was only ever a two-register call artifact.
        var readHighHalf = new CastExpression(new PrimitiveType("int"), new BinaryOperatorExpression(
            new ParenthesizedExpression(new CastExpression(new PrimitiveType("ulong"),
                new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression("pair"))))),
            BinaryOperatorType.ShiftRight, new PrimitiveExpression(32)));
        var tree = TreeWithMethod(new SimpleType("IEnumerator"), [],
            new YieldReturnStatement { Expression = new NullReferenceExpression() },
            new VariableDeclarationStatement(new PrimitiveType("int"), "high", readHighHalf));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<ulong>(pair)", output);
        Assert.DoesNotContain("&pair", output);
    }

    [Theory]
    [InlineData("Event2D_Controller/CgEffectParam/Type", "Type", "Event2D_Controller.CgEffectParam.Type")]
    [InlineData("A.B.MarketList/ListMode", "ListMode", "A.B.MarketList.ListMode")]
    [InlineData("A.B.ListMode", "ListMode", "ListMode")]
    [InlineData("System.Type", "Type", "Type")]
    public void SpellsEnumArgumentThroughItsDeclaringChain(string fullName, string shortName, string expected)
    {
        // A nested enum is only reachable through the chain that declares it (CS0426); a top-level one is already
        // bound by its short name, and respelling it would take it out of the call site's usings.
        var param = new TemplateParam(0, "kind", fullName, shortName, IsBool: false, IsEnum: true, EnumNames: null);

        Assert.Equal(expected, InlinedCallReconstructor.QualifiedTypeName(param));
    }

    [Fact]
    public void WrapsNullSubjectOfIsPatternWithADesignation()
    {
        var tree = TreeWithBody(new IfElseStatement(
            new BinaryOperatorExpression(new NullReferenceExpression(), BinaryOperatorType.IsPattern,
                new TypeReferenceExpression(new SimpleType("IWindow"))),
            Keep()));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("(object)null is IWindow", output);
        Assert.DoesNotContain("if (null is", output);
    }

    [Fact]
    public void WrapsNullSubjectOfIsPatternWithoutADesignation()
    {
        var tree = TreeWithBody(new IfElseStatement(
            new BinaryOperatorExpression(new NullReferenceExpression(), BinaryOperatorType.IsPattern,
                new TypeReferenceExpression(new SimpleType("IWindow"))),
            Keep()));

        CompileFixups.Apply(tree);

        Assert.Contains("(object)null is IWindow", Render(tree));
    }

    [Fact]
    public void LeavesNonNullIsSubjectAlone()
    {
        // A real subject has to keep its own type: boxing it would still compile but would no longer be the test
        // the metadata declared.
        var tree = TreeWithBody(new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("value"), BinaryOperatorType.IsPattern,
                new TypeReferenceExpression(new SimpleType("IWindow"))),
            Keep()));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("if (value is IWindow", output);
        Assert.DoesNotContain("(object)value", output);
    }

    [Fact]
    public void LeavesAddressOfOutsideAnIteratorAlone()
    {
        // Outside an iterator `&local` is a real address, and the two-register call artifact only loses its
        // meaning when the frame moves to the heap.
        var readHighHalf = new CastExpression(new PrimitiveType("int"), new BinaryOperatorExpression(
            new CastExpression(new PrimitiveType("ulong"),
                new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression("pair"))),
            BinaryOperatorType.ShiftRight, new PrimitiveExpression(32)));
        var tree = TreeWithBody(new VariableDeclarationStatement(new PrimitiveType("int"), "high", readHighHalf));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("&pair", output);
        Assert.DoesNotContain("Reinterpret<ulong>(pair)", output);
    }

    [Fact]
    public void UnaddressesAddressOfWidenedThroughLongInsideAnIterator()
    {
        var store = new VariableDeclarationStatement(new PrimitiveType("long"), "address",
            new CastExpression(new PrimitiveType("long"),
                new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression("pair"))));
        var tree = TreeWithMethod(new SimpleType("IEnumerator"), [],
            new YieldReturnStatement { Expression = new NullReferenceExpression() }, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<ulong>(pair)", output);
        Assert.DoesNotContain("&pair", output);
    }

    private static BlockStatement Keep()
    {
        var block = new BlockStatement();
        block.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Keep"))));
        return block;
    }

    [Fact]
    public void MakesMathRoundOverloadUnambiguous()
    {
        // Math.Round(0, 2, MidpointRounding.X) is ambiguous between the decimal and double overloads: the native
        // constant reached the tree as an integer literal.
        var round = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Math"), "Round"),
            new PrimitiveExpression(0), new PrimitiveExpression(2),
            new MemberReferenceExpression(new IdentifierExpression("MidpointRounding"), "AwayFromZero"));
        var tree = TreeWithBody(new ExpressionStatement(
            new AssignmentExpression(new IdentifierExpression("result"), round)));

        CompileFixups.Apply(tree);

        Assert.Contains("Math.Round((double)0, 2, MidpointRounding.AwayFromZero)", Render(tree));
    }

    [Fact]
    public void KeepsMathRoundWithTypedArgument()
    {
        var round = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Math"), "Round"),
            new IdentifierExpression("value"), new PrimitiveExpression(2),
            new MemberReferenceExpression(new IdentifierExpression("MidpointRounding"), "AwayFromZero"));
        var tree = TreeWithBody(new ExpressionStatement(
            new AssignmentExpression(new IdentifierExpression("result"), round)));

        CompileFixups.Apply(tree);

        Assert.Contains("Math.Round(value, 2, MidpointRounding.AwayFromZero)", Render(tree));
    }

    [Fact]
    public void DisambiguatesSingleAndTwoArgMathRoundWithIntegerLocalOrCast()
    {
        var tree = TreeWithBody(
            new VariableDeclarationStatement(new PrimitiveType("int"), "intLocal", new PrimitiveExpression(1)),
            new VariableDeclarationStatement(new PrimitiveType("double"), "doubleLocal", new PrimitiveExpression(1.5)),
            new VariableDeclarationStatement(new PrimitiveType("decimal"), "decLocal", new PrimitiveExpression(1.5m)),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("r1"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Round"), new IdentifierExpression("intLocal")))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("r2"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Round"), new IdentifierExpression("intLocal"), new PrimitiveExpression(2)))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("r3"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Round"), new IdentifierExpression("doubleLocal")))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("r4"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Round"), new IdentifierExpression("decLocal")))));

        CompileFixups.Apply(tree);

        var code = Render(tree);
        Assert.Contains("Math.Round((double)intLocal)", code);
        Assert.Contains("Math.Round((double)intLocal, 2)", code);
        Assert.Contains("Math.Round(doubleLocal)", code);
        Assert.Contains("Math.Round(decLocal)", code);
    }

    [Fact]
    public void DropsCleanupCallThroughHiddenStateMachine()
    {
        // The state-machine type is never emitted, so the leftover finally call cannot name its receiver (CS0426).
        var call = new InvocationExpression(
            new MemberReferenceExpression(
                new CastExpression(new MemberType(new SimpleType("Subject"), "_Move_d__12"),
                    new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression())),
                "__m__Finally1"));
        var tree = TreeWithBody(new ExpressionStatement(call),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Keep"))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("__m__Finally1", output);
        Assert.Contains("Keep();", output);
    }

    [Fact]
    public void KeepsCleanupCallOnNamedType()
    {
        var call = new InvocationExpression(
            new MemberReferenceExpression(
                new CastExpression(new MemberType(new SimpleType("Subject"), "Helper"),
                    new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression())),
                "__m__Finally1"));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CompileFixups.Apply(tree);

        Assert.Contains("__m__Finally1", Render(tree));
    }

    private static SyntaxTree TreeWithMethod(AstType returnType, ParameterDeclaration[] parameters, params Statement[] statements)
    {
        var tree = TreeWithBody(statements);
        var method = tree.Members.OfType<TypeDeclaration>().Single().Members.OfType<MethodDeclaration>().Single();
        method.ReturnType = returnType;
        foreach (var parameter in parameters) method.Parameters.Add(parameter);
        return tree;
    }

    [Fact]
    public void EmptyCastOperandBecomesUnresolvedTokenPlaceholder()
    {
        var cast = new CastExpression(new SimpleType("RuntimeFieldHandle"), new ErrorExpression());
        var tree = TreeWithBody(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Take"), cast)));

        CompileFixups.Apply(tree);

        Assert.Contains("Reinterpret<RuntimeFieldHandle>(\"unresolved member token\")", Render(tree));
    }

    [Fact]
    public void ConstantIntMinValueCastToUintBecomesUintLiteral()
    {
        var operand = new BinaryOperatorExpression(new PrimitiveExpression(0), BinaryOperatorType.BitwiseOr,
            new MemberReferenceExpression(new TypeReferenceExpression(new PrimitiveType("int")), "MinValue"));
        var tree = TreeWithBody(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Take"),
            new CastExpression(new PrimitiveType("uint"), operand))));

        CompileFixups.Apply(tree);

        Assert.Contains("2147483648u", Render(tree));
    }

    [Fact]
    public void ObjectCastArgumentToReinterpretReceiverElementBecomesElementCast()
    {
        var listType = new SimpleType("WidgetList");
        listType.AddChild(new PrimitiveType("int"), Slots.TypeArgument);
        var receiver = new InvocationExpression(
            new MemberReferenceExpression(
                new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                "Reinterpret", listType),
            new IdentifierExpression("slot"));
        var call = new InvocationExpression(
            new MemberReferenceExpression(receiver, "Add"),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CompileFixups.Apply(tree);

        Assert.Contains(".Add((int)value)", Render(tree));
    }

    /// <summary>A struct type with no metadata behind it, for operand-type annotations.</summary>
    private sealed class StructStub(string name) :
        ICSharpCode.Decompiler.TypeSystem.Implementation.UnknownType(name, "Tests", 0, false)
    {
        public override ICSharpCode.Decompiler.TypeSystem.TypeKind Kind =>
            ICSharpCode.Decompiler.TypeSystem.TypeKind.Struct;
    }

    private static InvocationExpression AddToReinterpretedList(string element, Expression argument)
    {
        var listType = new SimpleType("WidgetList");
        listType.AddChild(new PrimitiveType(element), Slots.TypeArgument);
        var receiver = new InvocationExpression(
            new MemberReferenceExpression(
                new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
                "Reinterpret", listType),
            new IdentifierExpression("slot"));
        return new InvocationExpression(
            new MemberReferenceExpression(receiver, "Add"), argument);
    }

    [Fact]
    public void StructOperandKeepsErasedObjectCastToIntegralReceiver()
    {
        // `(object)structValue` bound to an int element has no whole-value conversion to
        // int (CS0030); the erased argument stays instead of gaining an illegal cast,
        // while an operand of unknown type still takes the element cast (previous test).
        var operand = new IdentifierExpression("value");
        operand.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new StructStub("MyStruct")));
        var tree = TreeWithBody(new ExpressionStatement(
            AddToReinterpretedList("int", new CastExpression(new PrimitiveType("object"), operand))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains(".Add((object)value)", output);
        Assert.DoesNotContain("(int)value", output);
    }

    [Fact]
    public void IntegralLiteralToBoolReceiverBecomesNotEqualZero()
    {
        // `(object)1` bound to a bool element: `(bool)1` is CS0030, `1 != 0` is its spelling.
        var tree = TreeWithBody(new ExpressionStatement(
            AddToReinterpretedList("bool", new CastExpression(new PrimitiveType("object"), new PrimitiveExpression(1)))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains(".Add(1 != 0)", output);
        Assert.DoesNotContain("(bool)1", output);
    }

    [Fact]
    public void SimplifiesSelfAndOfIntegralCast()
    {
        // `(int)num & (int)num` is the folded residue of a mask test whose mask was lost;
        // the self-and of an identical integral cast operand is an identity.
        static CastExpression IntCast(string name) =>
            new(new PrimitiveType("int"), new IdentifierExpression(name));
        var expr = new BinaryOperatorExpression(
            new BinaryOperatorExpression(IntCast("num"), BinaryOperatorType.BitwiseAnd, IntCast("num")),
            BinaryOperatorType.InEquality, new PrimitiveExpression(0));
        var tree = TreeWithBody(new ExpressionStatement(expr));

        ComparisonNormalizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("(int)num != 0", output);
        Assert.DoesNotContain("&", output);
    }

    [Fact]
    public void KeepsAndOfDifferingOrNonTrivialOperands()
    {
        // Different operands keep the operator (a real mask test), and so do call
        // operands even when both sides spell the same: only a plain integral cast
        // of an identifier is simplified.
        static CastExpression IntCast(string name) =>
            new(new PrimitiveType("int"), new IdentifierExpression(name));
        var differing = new BinaryOperatorExpression(
            new BinaryOperatorExpression(IntCast("num"), BinaryOperatorType.BitwiseAnd, IntCast("other")),
            BinaryOperatorType.InEquality, new PrimitiveExpression(0));
        var calls = new BinaryOperatorExpression(
            new BinaryOperatorExpression(new InvocationExpression(new IdentifierExpression("Take")),
                BinaryOperatorType.BitwiseAnd, new InvocationExpression(new IdentifierExpression("Take"))),
            BinaryOperatorType.InEquality, new PrimitiveExpression(0));
        var tree = TreeWithBody(new ExpressionStatement(differing), new ExpressionStatement(calls));

        ComparisonNormalizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("(int)num & (int)other", output);
        Assert.Contains("Take() & Take()", output);
    }

    [Fact]
    public void RewritesRuntimeTypeHandleValueFieldAndWrapsOverflowingConstantMath()
    {
        var tree = TreeWithBody(
            new VariableDeclarationStatement(
                new SimpleType("RuntimeTypeHandle"),
                "rth",
                new DefaultValueExpression(new SimpleType("RuntimeTypeHandle"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("rth"), "value"),
                new IdentifierExpression("ptr"))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("raw"),
                new MemberReferenceExpression(new IdentifierExpression("rth"), "value"))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("prod"),
                new BinaryOperatorExpression(new PrimitiveExpression(1085994965), BinaryOperatorType.Multiply, new PrimitiveExpression(60)))));

        CompileFixups.Apply(tree);

        var code = Render(tree);
        Assert.Contains("RuntimeTypeHandle.FromIntPtr(ptr)", code);
        Assert.Contains("RuntimeTypeHandle.ToIntPtr(rth)", code);
        Assert.DoesNotContain(".value", code);
        Assert.Contains("unchecked(1085994965 * 60)", code);

        // Mono models still declare `RuntimeTypeHandle.value` and lack FromIntPtr, so .value must stay intact.
        var monoModel = new MetadataModel(
            [new AssemblyModel(0, "mscorlib", "4.0.0.0", "", "", "mscorlib.dll", [], [], 1661)],
            [],
            new MetadataStatistics("31", "2022.3", 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0));
        var monoTree = TreeWithBody(
            new VariableDeclarationStatement(
                new SimpleType("RuntimeTypeHandle"),
                "rth",
                new DefaultValueExpression(new SimpleType("RuntimeTypeHandle"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("rth"), "value"),
                new IdentifierExpression("ptr"))));
        var monoFlags = AstWalk.ScanFlags(monoTree);
        CompileFixups.Apply(monoTree, in monoFlags, null, null, monoModel);
        Assert.Contains("rth.value = ptr;", Render(monoTree));
    }

    [Fact]
    public void SharedGenericRecovery_RecognizesCoreClrCanonSentinel()
    {
        Assert.True(SharedGenericRecovery.IsObject(new PrimitiveType("object")));
        Assert.True(SharedGenericRecovery.IsObject(new SimpleType("__Canon")));
        Assert.True(SharedGenericRecovery.IsObject(new MemberType(new SimpleType("System"), "__Canon")));
        Assert.False(SharedGenericRecovery.IsObject(new PrimitiveType("string")));
        Assert.False(SharedGenericRecovery.IsObject(new SimpleType("Component")));
    }

    [Fact]
    public void SharedGenericRecovery_StripsErasedDelegateArgumentCastForPositionalAndNamedCalls()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericDelegateFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(
            pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var td = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericDelegateFixture));
        var updateMethod = td.GetMethods(m => m.Name == "Update").Single();
        var callbackDef = td.NestedTypes.Single(t => t.Name == "Callback");
        var itemType = td.NestedTypes.Single(t => t.Name == "ConcreteItem");
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var callbackOfObj = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(callbackDef, [objType]);
        var callbackOfItem = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(callbackDef, [itemType]);

        // Positional: GenericDelegateFixture.Update(host, (Callback<object>)cb)
        var callbackObjType1 = new SimpleType("Callback", new PrimitiveType("object"));
        callbackObjType1.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(callbackOfObj));
        var cb1 = new IdentifierExpression("cb");
        cb1.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(callbackOfItem));
        var target1 = new MemberReferenceExpression(new IdentifierExpression("GenericDelegateFixture"), "Update");
        var inv1 = new InvocationExpression(target1, new IdentifierExpression("host"), new CastExpression(callbackObjType1, cb1));
        inv1.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(
            null, updateMethod.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]))));

        // Named: GenericDelegateFixture.Update(action: (Callback<object>)(object)cb, parent: host)
        var callbackObjType2 = new SimpleType("Callback", new PrimitiveType("object"));
        var cb2 = new IdentifierExpression("cb");
        cb2.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(callbackOfItem));
        var target2 = new MemberReferenceExpression(new IdentifierExpression("GenericDelegateFixture"), "Update");
        var inv2 = new InvocationExpression(target2,
            new NamedArgumentExpression("action", new CastExpression(callbackObjType2, new CastExpression(new PrimitiveType("object"), cb2))),
            new NamedArgumentExpression("parent", new IdentifierExpression("host")));
        inv2.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(
            null, updateMethod.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]))));

        var tree = TreeWithBody(new ExpressionStatement(inv1), new ExpressionStatement(inv2));
        SharedGenericRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GenericDelegateFixture.Update(host, cb);", output);
        Assert.Contains("GenericDelegateFixture.Update(action: cb, parent: host);", output);
        Assert.DoesNotContain("Callback<object>", output);
    }

    private sealed class GenericDelegateFixture
    {
        public sealed class ConcreteItem { }
        public delegate void Callback<T>(T value);
        public static void Update<T>(object parent, Callback<T> action) where T : class { }
    }

    [Fact]
    public void SharedGenericRecovery_RecoversTransitiveCrtpBaseAndSkipsUnboundConstraintTypeParameter()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(CrtpDerived).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(
            pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var baseDef = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(CrtpBase<>));
        var derivedDef = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(CrtpDerived));
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var erasedBase = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(baseDef, [objType]);

        // 1) Inside CrtpDerived (: CrtpMid<CrtpDerived> : CrtpBase<CrtpDerived>),
        //    ((CrtpBase<object>)(object)this).Tag recovers CrtpBase<CrtpDerived>.
        var erasedAst1 = new SimpleType("CrtpBase", new PrimitiveType("object"));
        erasedAst1.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(erasedBase));
        var stmt1 = new ExpressionStatement(new MemberReferenceExpression(
            new CastExpression(erasedAst1, new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression())),
            "Tag"));
        var derivedDecl = new TypeDeclaration
        {
            Name = nameof(CrtpDerived),
            ClassType = ClassType.Class,
            BaseTypes = { new SimpleType("CrtpMid", new SimpleType(nameof(CrtpDerived))) },
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement { stmt1 },
                },
            },
        };
        derivedDecl.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(derivedDef));

        // 2) Outside CrtpDerived, RecoverConstrainedInstantiations must not substitute CrtpBase<T> (unbound T).
        var erasedAst2 = new SimpleType("CrtpBase", new PrimitiveType("object"));
        erasedAst2.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(erasedBase));
        var stmt2 = new ExpressionStatement(new MemberReferenceExpression(
            new CastExpression(erasedAst2, new IdentifierExpression("x")),
            "Tag"));
        var unrelatedDecl = new TypeDeclaration
        {
            Name = "Unrelated",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement { stmt2 },
                },
            },
        };

        var tree = new SyntaxTree();
        tree.Members.Add(derivedDecl);
        tree.Members.Add(unrelatedDecl);

        SharedGenericRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Contains("CrtpDerived", output);
        Assert.DoesNotContain("CrtpBase<T>", output);
        Assert.DoesNotContain("((CrtpBase<object>)(object)this)", output);
    }

    private class CrtpBase<T> where T : CrtpBase<T>
    {
        public int Tag { get; set; }
    }

    private class CrtpMid<T> : CrtpBase<T> where T : CrtpMid<T> { }

    private sealed class CrtpDerived : CrtpMid<CrtpDerived> { }

    [Fact]
    public void CallBindingRepair_AddsExplicitTypeArgsWhenNullArgumentsPreventInference()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericLookupFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericLookupFixture));
        var genericDef = fixture.GetMethods(m => m.Name == nameof(GenericLookupFixture.GetOrDefault)).Single();
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var specialized = genericDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]));

        // Both T-typed arguments are null -> type inference fails (CS0411) unless `<object>` is emitted.
        var nullCallTarget = new MemberReferenceExpression(new IdentifierExpression("GenericLookupFixture"), nameof(GenericLookupFixture.GetOrDefault));
        var nullCall = new InvocationExpression(nullCallTarget, new PrimitiveExpression("k"), new NullReferenceExpression(), new NullReferenceExpression());
        nullCall.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));

        // Concrete T-typed argument -> type inference succeeds, no explicit type argument needed.
        var typedCallTarget = new MemberReferenceExpression(new IdentifierExpression("GenericLookupFixture"), nameof(GenericLookupFixture.GetOrDefault));
        var typedCall = new InvocationExpression(typedCallTarget, new PrimitiveExpression("k"), new PrimitiveExpression("fallback"), new NullReferenceExpression());
        typedCall.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));

        var tree = new SyntaxTree();
        var td = new TypeDeclaration
        {
            Name = "Caller",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        new ExpressionStatement(nullCall),
                        new ExpressionStatement(typedCall),
                    },
                },
            },
        };
        tree.Members.Add(td);

        CallBindingRepair.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GenericLookupFixture.GetOrDefault<object>(\"k\", null, null);", output);
        Assert.Contains("GenericLookupFixture.GetOrDefault(\"k\", \"fallback\", null);", output);

        // SharedGenericRecovery.Apply must preserve `<object>` when all T-typed arguments are null (CS0411).
        SharedGenericRecovery.Apply(tree);
        var afterShared = Render(tree);
        Assert.Contains("GenericLookupFixture.GetOrDefault<object>(\"k\", null, null);", afterShared);
    }

    private static class GenericLookupFixture
    {
        public static T GetOrDefault<T>(string key, T fallback, Func<T, bool> predicate) => fallback;
    }

    [Fact]
    public void SharedGenericRecovery_KeepsErasedCastWhenCompanionArgumentIsErasedDefault()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericAddFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericAddFixture));
        var addDef = fixture.GetMethods(m => m.Name == "Add").Single();
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var floatType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Single);
        var boxDef = fixture.NestedTypes.Single(t => t.Name == "Box");
        var boxFloat = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(boxDef, [floatType]);
        var specialized = addDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]));

        Expression ErasedList()
        {
            var id = new IdentifierExpression("box");
            id.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(boxFloat));
            return new CastExpression(new SimpleType("Box", new PrimitiveType("object")),
                new CastExpression(new PrimitiveType("object"), id));
        }

        InvocationExpression Call(Expression value)
        {
            var target = new MemberReferenceExpression(new IdentifierExpression(nameof(GenericAddFixture)), "Add");
            var call = new InvocationExpression(target, ErasedList(), value);
            call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
            return call;
        }

        // Companion `default(object)` conflicts with T=float proven by the list argument, so the erased cast
        // must stay; a concrete float companion allows stripping it.
        var blocked = Call(new DefaultValueExpression(new PrimitiveType("object")));
        var allowedValue = new IdentifierExpression("value");
        allowedValue.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(floatType));
        var allowed = Call(allowedValue);
        var tree = TreeWithBody(new ExpressionStatement(blocked), new ExpressionStatement(allowed));

        SharedGenericRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Box<object>", output);
        Assert.Contains("GenericAddFixture.Add(box, value);", output);
    }

    [Fact]
    public void SharedGenericRecovery_StripsErasedCastWhenCompanionNullFitsNullableInference()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericAddFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericAddFixture));
        var addDef = fixture.GetMethods(m => m.Name == "Add").Single();
        var intType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Int32);
        var nullableInt = ICSharpCode.Decompiler.TypeSystem.NullableType.Create(ts, intType);
        var boxDef = fixture.NestedTypes.Single(t => t.Name == "Box");
        var boxNullable = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(boxDef, [nullableInt]);
        var specialized = addDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [nullableInt]));

        var id = new IdentifierExpression("box");
        id.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(boxNullable));
        var erased = new CastExpression(new SimpleType("Box", new PrimitiveType("object")),
            new CastExpression(new PrimitiveType("object"), id));
        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(GenericAddFixture)), "Add");
        var call = new InvocationExpression(target, erased, new NullReferenceExpression());
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        SharedGenericRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GenericAddFixture.Add(box, null);", output);
        Assert.DoesNotContain("Box<object>", output);
    }

    [Fact]
    public void SharedGenericRecovery_DropsExplicitTypeArgumentWhenPositionalFollowsNamedArgument()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericAddFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericAddFixture));
        var collectDef = fixture.GetMethods(m => m.Name == "Collect").Single();
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var specialized = collectDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]));

        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(GenericAddFixture)), "Collect");
        var erased = new PrimitiveType("object");
        erased.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(objType));
        target.TypeArguments.Add(erased);
        var call = new InvocationExpression(target,
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(false)),
            new IdentifierExpression("results"));
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        SharedGenericRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GenericAddFixture.Collect(includeInactive: false, results);", output);
        Assert.DoesNotContain("Collect<object>", output);
    }

    [Fact]
    public void SharedGenericRecovery_PreservesAnExactNestedTypeArgument()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericAddFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var typeSystem = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = typeSystem.MainModule.TypeDefinitions.Single(type => type.Name == nameof(GenericAddFixture));
        var fill = fixture.GetMethods(method => method.Name == "Fill").Single();
        var box = fixture.NestedTypes.Single(type => type.Name == "Box");
        var intType = typeSystem.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Int32);
        var inner = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(box, [intType]);
        var outer = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(box, [inner]);
        var specialized = fill.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [inner]));

        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(GenericAddFixture)), "Fill");
        target.TypeArguments.Add(new SimpleType("Box", new PrimitiveType("int")));
        var argument = new IdentifierExpression("boxes");
        argument.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(outer));
        var call = new InvocationExpression(target, new PrimitiveExpression(false), argument);
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        SharedGenericRecovery.Apply(tree);

        Assert.Contains("GenericAddFixture.Fill<Box<int>>(false, boxes);", Render(tree));
    }

    [Fact]
    public void SharedGenericRecovery_DoesNotTreatOutVarAsInferenceEvidence()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(OutVarLookupFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(OutVarLookupFixture));
        var tryGetDef = fixture.GetMethods(m => m.Name == "TryGet").Single();
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var specialized = tryGetDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]));

        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(OutVarLookupFixture)), "TryGet");
        var erased = new PrimitiveType("object");
        erased.AddAnnotation(new ICSharpCode.Decompiler.Semantics.TypeResolveResult(objType));
        target.TypeArguments.Add(erased);
        var call = new InvocationExpression(target,
            new PrimitiveExpression(0),
            new OutVarDeclarationExpression(new PrimitiveType("object"), "value"));
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        SharedGenericRecovery.Apply(tree);

        var output = Render(tree);
        Assert.Contains("OutVarLookupFixture.TryGet<object>(", output);
        Assert.Contains("out object value", output);
    }

    [Fact]
    public void CallBindingRepair_AddsExplicitTypeArgsWhenOnlyOutVarSuppliesTypeParameter()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(OutVarLookupFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(OutVarLookupFixture));
        var tryGetDef = fixture.GetMethods(m => m.Name == "TryGet").Single();
        var objType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Object);
        var specialized = tryGetDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [objType]));

        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(OutVarLookupFixture)), "TryGet");
        var call = new InvocationExpression(target,
            new PrimitiveExpression(0),
            new OutVarDeclarationExpression(new PrimitiveType("object"), "value"));
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CallBindingRepair.Apply(tree);

        var output = Render(tree);
        Assert.Contains("OutVarLookupFixture.TryGet<object>(", output);
        Assert.Contains("out object value", output);
    }

    [Fact]
    public void CallBindingRepair_DoesNotAddExplicitTypeArgsWhenPositionalFollowsNamedArgument()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericAddFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericAddFixture));
        var fillDef = fixture.GetMethods(m => m.Name == "Fill").Single();
        var floatType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.Single);
        var boxDef = fixture.NestedTypes.Single(t => t.Name == "Box");
        var boxFloat = new ICSharpCode.Decompiler.TypeSystem.ParameterizedType(boxDef, [floatType]);
        var specialized = fillDef.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [floatType]));

        // Named in-position argument must not shift the positional index: `results` still binds to List<T>.
        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(GenericAddFixture)), "Fill");
        var results = new IdentifierExpression("results");
        results.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(boxFloat));
        var call = new InvocationExpression(target,
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(false)), results);
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CallBindingRepair.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GenericAddFixture.Fill(includeInactive: false, results);", output);
        Assert.DoesNotContain("Fill<", output);
    }

    private static class GenericAddFixture
    {
        public sealed class Box<T> { }
        public static void Add<T>(Box<T> box, T item) { }
        public static void Collect<T>(bool includeInactive, Box<T> results) { }
        public static void Fill<T>(bool includeInactive, Box<T> results) { }
        public static void Apply<T>(int position, Action<T> callback) { }
    }

    private struct ResultHeader
    {
        public int Count;
    }

    private static Span<int> ReadWithHeader(Span<int> values, ref ResultHeader header)
    {
        header.Count = values.Length;
        return values;
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void CallBindingRepair_ScopesRefStructSlotOnlyWhileScalarFieldIsUsedByValue(bool byValue)
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(TransformTests).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var owner = ts.MainModule.TypeDefinitions.Single(type => type.Name == nameof(TransformTests));
        var symbol = owner.GetMethods(method => method.Name == nameof(ReadWithHeader)).Single();
        var field = owner.NestedTypes.Single(type => type.Name == nameof(ResultHeader)).Fields.Single();
        var access = new MemberReferenceExpression(new IdentifierExpression("header"), "Count");
        access.AddAnnotation(new ICSharpCode.Decompiler.Semantics.MemberResolveResult(null, field));
        var use = byValue ? new AssignmentExpression(access, new PrimitiveExpression(2)) as Expression
            : new InvocationExpression(new IdentifierExpression("Forward"), new DirectionExpression(FieldDirection.Ref, access));
        var parameter = new ParameterDeclaration { Name = "header", Type = new SimpleType("ResultHeader"), ParameterModifier = ReferenceKind.Ref };
        var declaration = new MethodDeclaration
        {
            Name = nameof(ReadWithHeader),
            ReturnType = new SimpleType("Span", new PrimitiveType("int")),
            Body = new BlockStatement { new ExpressionStatement(use) },
        };
        declaration.Parameters.Add(parameter);
        declaration.AddAnnotation(new ICSharpCode.Decompiler.Semantics.MemberResolveResult(null, symbol));
        var tree = new SyntaxTree();
        tree.Members.Add(declaration);

        CallBindingRepair.MarkValueOnlyRefParameters(tree);

        Assert.Equal(byValue, parameter.IsScopedRef);
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void CallBindingRepair_UsesExactTypeWhenNamedCallbackCannotInferIt(bool explicitlyTyped)
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(GenericAddFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var fixture = ts.MainModule.TypeDefinitions.Single(type => type.Name == nameof(GenericAddFixture));
        var definition = fixture.GetMethods(method => method.Name == nameof(GenericAddFixture.Apply)).Single();
        var itemType = ts.FindType(ICSharpCode.Decompiler.TypeSystem.KnownTypeCode.String);
        var specialized = definition.Specialize(new ICSharpCode.Decompiler.TypeSystem.TypeParameterSubstitution(null, [itemType]));
        var lambda = new LambdaExpression { Body = new BlockStatement() };
        var parameter = new ParameterDeclaration { Name = "item" };
        if (explicitlyTyped) parameter.Type = new PrimitiveType("string");
        lambda.Parameters.Add(parameter);
        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(GenericAddFixture)), nameof(GenericAddFixture.Apply));
        var call = new InvocationExpression(target, new NamedArgumentExpression("callback", lambda),
            new NamedArgumentExpression("position", new PrimitiveExpression(1)));
        call.AddAnnotation(new ICSharpCode.Decompiler.Semantics.InvocationResolveResult(null, specialized));
        var tree = TreeWithBody(new ExpressionStatement(call));

        CallBindingRepair.Apply(tree);

        var output = Render(tree);
        Assert.Contains(explicitlyTyped ? "Apply(callback:" : "Apply<string>(callback:", output);
    }

    private static class OutVarLookupFixture
    {
        public static bool TryGet<T>(int key, out T value) { value = default!; return false; }
    }

    private static SyntaxTree TreeWithBody(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
        var method = new MethodDeclaration
        {
            Name = "Target",
            ReturnType = new PrimitiveType("void"),
            Modifiers = Modifiers.Static,
            Body = body,
        };
        var type = new TypeDeclaration
        {
            Name = "Subject",
            ClassType = ClassType.Class,
            Members = { method },
        };
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    private static ParameterDeclaration Parameter(string type, string name) =>
        new() { Type = new SimpleType(type), Name = name };

    private static ComposedType PointerTo(string element) => new()
    {
        BaseType = new SimpleType(element),
        PointerRank = 1,
    };

    [Fact]
    public void RefLikeCarrierAssignment_DecomposesToPointerFieldStore()
    {
        // span = Reinterpret<Span<byte>>((nint)span._pointer._value + 4L) is CS9244 and the
        // late cleanup would fabricate default(Span<byte>). Assignment-position decomposition
        // spells the same update as a field store on the live local.
        var pointerValue = new MemberReferenceExpression(
            new MemberReferenceExpression(new IdentifierExpression("span"), "_pointer"), "_value");
        var numeric = new CastExpression(new PrimitiveType("nint"),
            new BinaryOperatorExpression(pointerValue, BinaryOperatorType.Add, new PrimitiveExpression(4L)));
        var call = ReinterpretCall("Span<byte>", "ignored");
        call.Arguments.Clear();
        call.Arguments.Add(numeric);
        var assign = new AssignmentExpression(new IdentifierExpression("span"), call);
        var tree = TreeWithBody(new VariableDeclarationStatement(
                new SimpleType("Span<byte>"), "span", new DefaultValueExpression(new SimpleType("Span<byte>"))),
            new ExpressionStatement(assign));

        ReinterpretFixups.FixByRefLikeTypeArguments(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Reinterpret<Span<byte>>", output);
        Assert.Contains("span._pointer._value = ", output);
        Assert.Contains("+ 4", output);
    }

    private static InvocationExpression ReinterpretCall(string typeArgument, string argument) =>
        new(new MemberReferenceExpression(
            new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("Il2CppStudio"), "Native"), "NativeIntrinsics")),
            "Reinterpret", new SimpleType(typeArgument)), new IdentifierExpression(argument));

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }
}
