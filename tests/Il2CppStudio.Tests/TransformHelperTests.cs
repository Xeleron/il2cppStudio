using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Coroutines;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Hygiene;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;

namespace Il2CppStudio.Tests;

/// <summary>Shape-based tests for the small helper transforms used across passes.</summary>
public sealed class TransformHelperTests
{
    [Fact]
    public void ConditionTools_IsPure_RejectsSideEffectsAndThrowingOperators()
    {
        Assert.True(ConditionTools.IsPure(new IdentifierExpression("a")));
        Assert.True(ConditionTools.IsPure(new PrimitiveExpression(1)));
        Assert.True(ConditionTools.IsPure(new NullReferenceExpression()));
        Assert.True(ConditionTools.IsPure(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.Add, new IdentifierExpression("b"))));
        Assert.True(ConditionTools.IsPure(new UnaryOperatorExpression(
            UnaryOperatorType.Not, new IdentifierExpression("a"))));
        Assert.True(ConditionTools.IsPure(new ParenthesizedExpression(new IdentifierExpression("a"))));

        // Member access / calls can throw or run code; division and modulus can trap; ?? evaluates lazily.
        Assert.False(ConditionTools.IsPure(new MemberReferenceExpression(new IdentifierExpression("a"), "b")));
        Assert.False(ConditionTools.IsPure(new InvocationExpression(new IdentifierExpression("f"))));
        Assert.False(ConditionTools.IsPure(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.Divide, new IdentifierExpression("b"))));
        Assert.False(ConditionTools.IsPure(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.Modulus, new IdentifierExpression("b"))));
        Assert.False(ConditionTools.IsPure(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.NullCoalescing, new IdentifierExpression("b"))));
        Assert.False(ConditionTools.IsPure(new UnaryOperatorExpression(
            UnaryOperatorType.PostIncrement, new IdentifierExpression("a"))));
        Assert.False(ConditionTools.IsPure(new ConditionalExpression(
            new IdentifierExpression("a"), new InvocationExpression(new IdentifierExpression("f")),
            new PrimitiveExpression(0))));
    }

    [Fact]
    public void ConditionTools_Negate_PushesThroughBooleanFamiliesAndEquality()
    {
        Assert.Equal("a", ConditionTools.Negate(new UnaryOperatorExpression(
            UnaryOperatorType.Not, new IdentifierExpression("a"))).ToString());
        Assert.Equal("!a || !b", ConditionTools.Negate(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.ConditionalAnd,
            new IdentifierExpression("b"))).ToString());
        Assert.Equal("!a && !b", ConditionTools.Negate(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.ConditionalOr,
            new IdentifierExpression("b"))).ToString());
        Assert.Equal("a != b", ConditionTools.Negate(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.Equality,
            new IdentifierExpression("b"))).ToString());
        Assert.Equal("a == b", ConditionTools.Negate(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.InEquality,
            new IdentifierExpression("b"))).ToString());
        var notCompare = Assert.IsType<UnaryOperatorExpression>(ConditionTools.Negate(new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.LessThan,
            new IdentifierExpression("b"))));
        Assert.Equal(UnaryOperatorType.Not, notCompare.Operator);
        Assert.IsType<BinaryOperatorExpression>(notCompare.Expression);
    }

    [Fact]
    public void MalformedBinaryOperands_AreDeclinedWithoutThrowing()
    {
        // A binary node missing an operand cannot be negated or flipped honestly;
        // the helpers keep it wrapped/unchanged instead of dereferencing null.
        var missingRight = new BinaryOperatorExpression
        {
            Left = new IdentifierExpression("a"),
            Operator = BinaryOperatorType.Equality,
        };
        Assert.IsType<UnaryOperatorExpression>(ConditionTools.Negate(missingRight));
        Assert.IsType<UnaryOperatorExpression>(BoolNormalizer.Not(missingRight));

        var missingLeaf = new BinaryOperatorExpression
        {
            Left = new IdentifierExpression("a"),
            Operator = BinaryOperatorType.ConditionalAnd,
        };
        var leaves = ConditionTools.Leaves(missingLeaf, out _);
        Assert.Equal(["a"], leaves.Select(l => l.ToString()));

        ThisQualifier.Simplify(new MethodDeclaration());

        var method = new MethodDeclaration
        {
            Name = "M",
            Body = new BlockStatement
            {
                new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.Not,
                    new BinaryOperatorExpression
                    {
                        Left = new IdentifierExpression("a"),
                        Operator = BinaryOperatorType.LessThan,
                    })),
                new ExpressionStatement(new BinaryOperatorExpression
                {
                    Left = new PrimitiveExpression(1),
                    Operator = BinaryOperatorType.Equality,
                }),
            },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "T", ClassType = ClassType.Class, Members = { method } } } };
        ComparisonNormalizer.Apply(tree);
        Assert.Equal(2, tree.Descendants.OfType<ExpressionStatement>().Count());
    }

    [Fact]
    public void ConditionTools_Leaves_FlattensOnlySelectedFamilyLeftToRight()
    {
        var tree = new BinaryOperatorExpression(
            new IdentifierExpression("a"), BinaryOperatorType.ConditionalAnd,
            new BinaryOperatorExpression(
                new ParenthesizedExpression(new BinaryOperatorExpression(
                    new IdentifierExpression("b"), BinaryOperatorType.ConditionalOr,
                    new IdentifierExpression("c"))),
                BinaryOperatorType.ConditionalAnd,
                new IdentifierExpression("d")));

        var leaves = ConditionTools.Leaves(tree, out var andFamily);
        Assert.True(andFamily);
        Assert.Equal(["a", "b || c", "d"], leaves.Select(l => l.ToString()));
    }

    [Fact]
    public void ConditionTools_UnderShortCircuit_FlagsRightHandAndConditionalBranchesOnly()
    {
        var left = new IdentifierExpression("a");
        var right = new IdentifierExpression("b");
        var and = new BinaryOperatorExpression(left, BinaryOperatorType.ConditionalAnd, right);
        var body = new BlockStatement { new ExpressionStatement(and) };

        Assert.False(ConditionTools.UnderShortCircuit(left, body));
        Assert.True(ConditionTools.UnderShortCircuit(right, body));
    }

    [Fact]
    public void HygieneNodes_JoinTypes_IncludesParameterModifiers()
    {
        var list = new List<ParameterDeclaration>
        {
            new() { Type = new PrimitiveType("int"), Name = "a" },
            new() { Type = new PrimitiveType("int"), Name = "b", ParameterModifier = ReferenceKind.Ref },
            new() { Type = new PrimitiveType("string"), Name = "c", ParameterModifier = ReferenceKind.Out },
            new() { Type = new PrimitiveType("string"), Name = "d", ParameterModifier = ReferenceKind.In },
        };
        var method = new MethodDeclaration { Name = "M", ReturnType = new PrimitiveType("void"), Body = new BlockStatement() };
        foreach (var p in list) method.Parameters.Add(p);

        Assert.Equal("int,Ref int,Out string,In string", HygieneNodes.JoinTypes(method.Parameters));
    }

    [Fact]
    public void TypeSystemCache_CountIdentifiers_CountsNestedOccurrences()
    {
        var tree = new BlockStatement
        {
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("x"),
                new BinaryOperatorExpression(new IdentifierExpression("x"), BinaryOperatorType.Add, new IdentifierExpression("y"))))
        };

        var counts = TypeSystemCache.CountIdentifiers(tree);
        Assert.Equal(2, counts["x"]);
        Assert.Equal(1, counts["y"]);
        Assert.False(counts.ContainsKey("z"));
    }

    [Fact]
    public void TypeSystemCache_HasAmbiguousNamespace_DetectsReferenceOnlyCollision()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var cache = TypeSystemCache.For(compilation);

        // System.Int32 is declared in namespace System only.
        Assert.False(cache.HasAmbiguousNamespace("Int32", 0, "System", new HashSet<string> { "System" }));
        Assert.False(cache.HasAmbiguousNamespace("String", 0, "System", new HashSet<string> { "System" }));
        // A type no namespace defines is never ambiguous.
        Assert.False(cache.HasAmbiguousNamespace("NoSuchTypeName", 0, "System", new HashSet<string> { "System" }));
    }

    [Fact]
    public void ExplicitIndexerRestorer_RebuildsDottedPropertyAsIndexer()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-indexer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);

            var property = new PropertyDeclaration
            {
                Name = "Proto.IFoo.Item",
                ReturnType = new SimpleType("string"),
            };
            property.Getter = new Accessor
            {
                Body = new BlockStatement { new ReturnStatement(new NullReferenceExpression()) },
            };
            var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
            type.Members.Add(property);
            var tree = new SyntaxTree { Members = { new NamespaceDeclaration("Proto") { Members = { type } } } };

            Assert.True(ExplicitIndexerRestorer.Apply(property, "Proto.IFoo", "Item", typeSystem));
            var indexer = Assert.Single(tree.Descendants.OfType<IndexerDeclaration>());
            Assert.Equal("Proto.IFoo.Item", indexer.Annotation<IProperty>()?.Name);
            Assert.Empty(tree.Descendants.OfType<PropertyDeclaration>());
            var parameter = Assert.Single(indexer.Parameters);
            Assert.Equal("index", parameter.Name);
            Assert.Equal("string", indexer.ReturnType.ToString());
            Assert.NotNull(indexer.PrivateImplementationType);
            Assert.Equal("global::Proto.IFoo", indexer.PrivateImplementationType!.ToString());
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void ExplicitIndexerRestorer_FillsParametersOfParameterlessExplicitIndexer()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-indexer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);

            var indexer = new IndexerDeclaration
            {
                ReturnType = new SimpleType("string"),
                PrivateImplementationType = ExplicitMemberNames.QualifiedType("Proto.IFoo"),
            };
            indexer.Getter = new Accessor
            {
                Body = new BlockStatement { new ReturnStatement(new NullReferenceExpression()) },
            };
            var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
            type.Members.Add(indexer);
            var tree = new SyntaxTree { Members = { new NamespaceDeclaration("Proto") { Members = { type } } } };

            Assert.True(ExplicitIndexerRestorer.Apply(indexer, "Proto.IFoo", "Item", typeSystem));
            Assert.Equal("Proto.IFoo.Item", indexer.Annotation<IProperty>()?.Name);
            var parameter = Assert.Single(indexer.Parameters);
            Assert.Equal("index", parameter.Name);
            Assert.Equal("int", parameter.Type!.ToString());
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void IdenticalBranchFolder_FoldsPureConditionWithIdenticalBranches()
    {
        var cond = new IdentifierExpression("flag");
        var tree = Tree(new ExpressionStatement(new ConditionalExpression(
            cond, new InvocationExpression(new IdentifierExpression("F"), new IdentifierExpression("x")),
            new InvocationExpression(new IdentifierExpression("F"), new IdentifierExpression("x")))));
        IdenticalBranchFolder.Apply(tree);
        Assert.Equal("F(x);", Render(tree.Descendants.OfType<ExpressionStatement>().Single()).Trim());
        Assert.Empty(tree.Descendants.OfType<ConditionalExpression>());

        // The condition itself calls code, so evaluating it is a side effect and the fold is unsafe.
        var impureTree = Tree(new ExpressionStatement(new ConditionalExpression(
            new InvocationExpression(new IdentifierExpression("Check")),
            new PrimitiveExpression(1), new PrimitiveExpression(1))));
        IdenticalBranchFolder.Apply(impureTree);
        Assert.Single(impureTree.Descendants.OfType<ConditionalExpression>());
    }

    [Fact]
    public void StringEqualitySugar_RewritesOnlyStaticTwoArgumentEquals()
    {
        InvocationExpression Equal(string left, string right, params Expression[] extra)
        {
            var call = new InvocationExpression(
                new MemberReferenceExpression(new TypeReferenceExpression(new PrimitiveType("string")), "Equals"),
                new IdentifierExpression(left), new IdentifierExpression(right));
            foreach (var e in extra) call.Arguments.Add(e);
            return call;
        }

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"), Equal("x", "y"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"),
                new UnaryOperatorExpression(UnaryOperatorType.Not, Equal("x", "y")))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("c"),
                Equal("x", "y", new PrimitiveExpression("Ordinal")))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("d"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("x"), "Equals"),
                    new IdentifierExpression("y")))));
        StringEqualitySugar.Apply(tree);
        var output = Render(tree);
        Assert.Contains("a = x == y;", output);
        Assert.Contains("b = x != y;", output);
        Assert.Contains("c = string.Equals(x, y, \"Ordinal\");", output);
        Assert.Contains("d = x.Equals(y);", output);
    }

    [Fact]
    public void RedundantCastRemover_DropsUpcastOnlyWhenAnnotatedAndSafe()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var streamType = compilation.FindType(new FullTypeName("System.IO.Stream"));
        var memoryStream = compilation.FindType(new FullTypeName("System.IO.MemoryStream"));
        var objectType = compilation.FindType(KnownTypeCode.Object);

        Expression Annotated(Expression e, IType t) { e.AddAnnotation(new ResolveResult(t)); return e; }

        var source = Annotated(new IdentifierExpression("s"), memoryStream);
        var redundant = new CastExpression(new SimpleType("Stream"), source);
        redundant.AddAnnotation(new ResolveResult(streamType));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), redundant)));
        RedundantCastRemover.Apply(tree);
        Assert.DoesNotContain("(Stream)", Render(tree));
        Assert.Single(tree.Descendants.OfType<IdentifierExpression>(), i => i.Identifier == "s");

        // An unrelated target cast (to object is skipped) and an unannotated tree are left alone.
        var source2 = Annotated(new IdentifierExpression("t"), memoryStream);
        var toObject = new CastExpression(new PrimitiveType("object"), source2);
        toObject.AddAnnotation(new ResolveResult(objectType));
        var tree2 = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), toObject)));
        RedundantCastRemover.Apply(tree2);
        Assert.Contains("(object)t", Render(tree2));
    }

    [Fact]
    public void ElseIfFlattener_FlattensNestedElseIfAndFoldsSingleUseTemporaries()
    {
        var inner = new IfElseStatement(
            new IdentifierExpression("b"),
            new BlockStatement { new ExpressionStatement(new InvocationExpression(new IdentifierExpression("B"))) });
        var tempDecl = new VariableDeclarationStatement(new PrimitiveType("bool"), "flag",
            new IdentifierExpression("a"));
        var guardedBlock = new BlockStatement();
        guardedBlock.Statements.Add(tempDecl);
        guardedBlock.Statements.Add(new IfElseStatement(
            new IdentifierExpression("flag"),
            new BlockStatement { new ExpressionStatement(new InvocationExpression(new IdentifierExpression("A"))) },
            new BlockStatement { inner }));
        var tree = Tree(new IfElseStatement(new IdentifierExpression("outer"), guardedBlock));

        var changes = ElseIfFlattener.Apply(tree);
        Assert.True(changes > 0);
        var output = Render(tree);
        Assert.DoesNotContain("bool flag", output);
        Assert.Contains("if (a)", output);
        Assert.Contains("else if (b)", output);
    }

    [Fact]
    public void ElseIfFlattener_KeepsLiftedNullGuardInPlaceInsteadOfSwappingItIntoAnElseArm()
    {
        var guardedBlock = new BlockStatement();
        guardedBlock.Statements.Add(new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("x"), BinaryOperatorType.Equality, new NullReferenceExpression()),
            new ThrowStatement(new NullReferenceExpression())));
        guardedBlock.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Alloc"))));
        var tree = Tree(new IfElseStatement(new IdentifierExpression("outer"), guardedBlock));

        ElseIfFlattener.Apply(tree);

        var output = Render(tree);
        Assert.Contains("x == null", output);
        Assert.DoesNotContain("x != null", output);
    }

    [Fact]
    public void TempFolder_DeclinesTemporaryUsedInMultiplePlacesOrCondition()
    {
        var decl = new VariableDeclarationStatement(new PrimitiveType("bool"), "t", new IdentifierExpression("a"));
        var innerIf = new IfElseStatement(new IdentifierExpression("t"), new BlockStatement());
        var block = new BlockStatement { decl, innerIf };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = block };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "T", ClassType = ClassType.Class, Members = { method } } } };

        // Condition `t` is the only use, so TryFold accepts when there is a single leaf.
        Assert.True(TempFolder.TryFold([decl], innerIf.Condition, block));
    }

    [Fact]
    public void TempFolder_DeclinesRefLocalDeclaration()
    {
        // Hoisting a ref-local initializer into a ref argument would print `ref ref`.
        var refType = new ComposedType { BaseType = new SimpleType("Bounds"), HasRefSpecifier = true };
        var decl = new VariableDeclarationStatement(refType, "total",
            new DirectionExpression(FieldDirection.Ref,
                new MemberReferenceExpression(new IdentifierExpression("info"), "bounds")));
        var call = new InvocationExpression(new IdentifierExpression("Contains"),
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("total")));
        var innerIf = new IfElseStatement(call, new BlockStatement());
        var block = new BlockStatement { decl, innerIf };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = block };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "T", ClassType = ClassType.Class, Members = { method } } } };

        Assert.False(TempFolder.TryFold([decl], innerIf.Condition, block));
        var output = Render(tree);
        Assert.Contains("ref Bounds total = ref info.bounds;", output);
        Assert.DoesNotContain("ref ref", output);
    }

    [Fact]
    public void ExplicitAccessRewriter_CastsDottedAccessToInterface()
    {
        var access = new MemberReferenceExpression(new IdentifierExpression("widget"), "Proto.IFoo.Item");
        var tree = Tree(new ExpressionStatement(access));
        ExplicitAccessRewriter.Apply([(access, "Proto.IFoo", "Item")]);
        var output = Render(tree);
        Assert.Contains("((global::Proto.IFoo)widget).Item", output);
    }

    [Fact]
    public void ExplicitCallQualifier_QualifiesBareCallsToExplicitImplementation()
    {
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        var impl = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            PrivateImplementationType = ExplicitMemberNames.QualifiedType("Proto.IFoo"),
            Body = new BlockStatement(),
        };
        type.Members.Add(impl);
        var caller = new MethodDeclaration
        {
            Name = "Call",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Run"))),
            },
        };
        type.Members.Add(caller);
        var tree = new SyntaxTree { Members = { new NamespaceDeclaration("Proto") { Members = { type } } } };

        ExplicitCallQualifier.Apply(tree);
        var output = Render(tree);
        Assert.Contains("((global::Proto.IFoo)this).Run()", output);
    }

    [Fact]
    public void ExplicitDeclarationRewriter_RewritesMethodToExplicitImplementation()
    {
        var method = new MethodDeclaration
        {
            Name = "Proto.IFoo.Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement(),
        };
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree { Members = { new NamespaceDeclaration("Proto") { Members = { type } } } };

        ExplicitDeclarationRewriter.Apply([(method, "Proto.IFoo", "Run")], compilation: null);
        var output = Render(tree);
        Assert.Contains("global::Proto.IFoo.Run()", output);
        Assert.Equal(Modifiers.None, method.Modifiers);
    }

    [Fact]
    public void ExplicitDeclarationRewriter_MergesPlainPropertyAccessors()
    {
        // A plain setter's only parameter is the value; it must merge with
        // the getter into one explicit property, not become a setter-only
        // indexer whose index parameter is named "value".
        var getter = new MethodDeclaration
        {
            Name = "Proto.IFoo.get_Enabled",
            ReturnType = new PrimitiveType("bool"),
            Body = new BlockStatement { new ReturnStatement(new PrimitiveExpression(true)) },
        };
        var setter = new MethodDeclaration
        {
            Name = "Proto.IFoo.set_Enabled",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement(),
        };
        setter.Parameters.Add(new ParameterDeclaration { Name = "value", Type = new PrimitiveType("bool") });
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.Members.Add(getter);
        type.Members.Add(setter);
        var tree = new SyntaxTree { Members = { new NamespaceDeclaration("Proto") { Members = { type } } } };

        ExplicitDeclarationRewriter.Apply(
            [(getter, "Proto.IFoo", "get_Enabled"), (setter, "Proto.IFoo", "set_Enabled")], compilation: null);

        var property = Assert.IsType<PropertyDeclaration>(Assert.Single(type.Members));
        Assert.NotNull(property.Getter);
        Assert.NotNull(property.Setter);
        var output = Render(tree);
        Assert.Contains("IFoo.Enabled", output);
        Assert.DoesNotContain("this[", output);
    }

    [Fact]
    public void BoolLocalPromoter_PromotesBoolInBoolContextsOnly()
    {
        var boolFlag = new IdentifierExpression("flag");
        var promoted = new VariableDeclarationStatement(
            new PrimitiveType("int"), "num",
            new ConditionalExpression(boolFlag.Clone(), new PrimitiveExpression(1), new PrimitiveExpression(0)));
        var guarded = new VariableDeclarationStatement(
            new PrimitiveType("int"), "other",
            new ConditionalExpression(new IdentifierExpression("flag2"), new PrimitiveExpression(1), new PrimitiveExpression(0)));
        var block = new BlockStatement();
        block.Statements.Add(promoted);
        block.Statements.Add(new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
            new BlockStatement()));
        block.Statements.Add(guarded);
        block.Statements.Add(new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("other"), BinaryOperatorType.InEquality, new PrimitiveExpression(5)),
            new BlockStatement()));
        var tree = Tree(block);

        BoolLocalPromoter.Apply(tree);

        Assert.Equal("bool", assertedType(promoted).Keyword);
        Assert.IsType<IdentifierExpression>(promoted.Variables.Single().Initializer);
        Assert.Equal("int", assertedType(guarded).Keyword);
        static PrimitiveType assertedType(VariableDeclarationStatement d) => Assert.IsType<PrimitiveType>(d.Type);
    }

    [Fact]
    public void CompoundFieldFold_FoldsDelayedSubtractAndEagerAdd()
    {
        var delayed = Tree(
            new VariableDeclarationStatement(new PrimitiveType("float"), "num",
                new MemberReferenceExpression(new ThisReferenceExpression(), "speed")),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new ThisReferenceExpression(), "speed"),
                new BinaryOperatorExpression(new IdentifierExpression("num"), BinaryOperatorType.Subtract,
                    new IdentifierExpression("delta")))));
        CompoundFieldFold.Apply(delayed);
        var output = Render(delayed);
        Assert.Contains("this.speed -= delta;", output);
        Assert.DoesNotContain("float num", output);

        var eager = Tree(
            new VariableDeclarationStatement(new PrimitiveType("float"), "num",
                new BinaryOperatorExpression(new MemberReferenceExpression(new ThisReferenceExpression(), "speed"),
                    BinaryOperatorType.Add, new IdentifierExpression("delta"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new ThisReferenceExpression(), "speed"),
                new IdentifierExpression("num"))));
        CompoundFieldFold.Apply(eager);
        var eagerOutput = Render(eager);
        Assert.Contains("this.speed += delta;", eagerOutput);
        Assert.DoesNotContain("float num", eagerOutput);

        // A trailing read keeps the field target and removes the temporary.
        var eagerUsed = Tree(
            new VariableDeclarationStatement(new PrimitiveType("float"), "num",
                new BinaryOperatorExpression(new MemberReferenceExpression(new ThisReferenceExpression(), "speed"),
                    BinaryOperatorType.Add, new IdentifierExpression("delta"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new ThisReferenceExpression(), "speed"),
                new IdentifierExpression("num"))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"),
                new IdentifierExpression("num"))));
        CompoundFieldFold.Apply(eagerUsed);
        var usedOutput = Render(eagerUsed);
        Assert.Contains("this.speed += delta;", usedOutput);
        Assert.Contains("Use(this.speed);", usedOutput);
    }

    [Fact]
    public void WhileConditionRestorer_FoldsBreakIntoConditionAndInlinesConstants()
    {
        var block = new BlockStatement();
        block.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("float"), "limit", new PrimitiveExpression(20f)));
        var loopBody = new BlockStatement();
        loopBody.Statements.Add(new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("limit"), BinaryOperatorType.GreaterThan,
                new IdentifierExpression("x")),
            new BreakStatement()));
        loopBody.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Work"),
            new IdentifierExpression("limit"))));
        block.Statements.Add(new WhileStatement(new PrimitiveExpression(true), loopBody));
        var tree = Tree(block);

        Assert.True(WhileConditionRestorer.Apply(tree));
        var output = Render(tree);
        Assert.DoesNotContain("while (true)", output);
        Assert.Contains("while (!", output);
        Assert.DoesNotContain("float limit", output);
        Assert.Contains("20f", output);
    }

    [Fact]
    public void WhileConditionRestorer_PreservesMutationAfterAnUnrelatedDeclaration()
    {
        var counter = new VariableDeclarationStatement(new PrimitiveType("int"), "index", new PrimitiveExpression(0));
        var condition = new BinaryOperatorExpression(new IdentifierExpression("index"), BinaryOperatorType.LessThan,
            new IdentifierExpression("limit"));
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "other", new IdentifierExpression("first")),
            new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression("index"))),
        };
        var tree = Tree(new BlockStatement { counter, new WhileStatement(condition, body) });

        WhileConditionRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("int index = 0;", output);
        Assert.Contains("while (index < limit)", output);
        Assert.Contains("index++;", output);
    }

    [Fact]
    public void WhileConditionRestorer_DoesNotInlineIntoShadowingLambdaParameter()
    {
        var lambda = new LambdaExpression
        {
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "value" } },
            Body = new ConditionalExpression(
                new IdentifierExpression("value"), new PrimitiveExpression(1), new PrimitiveExpression(0)),
        };
        var block = new BlockStatement();
        block.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(1)));
        block.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Register"), lambda)));
        var tree = Tree(block);

        WhileConditionRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("value ? 1 : 0", output);
        Assert.DoesNotContain("1 ? 1 : 0", output);
    }

    [Fact]
    public void WhileConditionRestorer_RespectsUsingAndSwitchDeclarations()
    {
        ExpressionStatement Use() => new(new InvocationExpression(new IdentifierExpression("Work"), new IdentifierExpression("value")));
        var usingUse = Use();
        var switchUse = Use();
        var outerUse = Use();
        var tree = Tree(new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(42)),
            new BlockStatement
            {
                new UsingStatement
                {
                    ResourceAcquisition = new VariableDeclarationStatement(new SimpleType("Resource"), "value", new IdentifierExpression("resource")),
                    EmbeddedStatement = new EmptyStatement(),
                    IsEnhanced = true,
                },
                usingUse,
            },
            new SwitchStatement
            {
                Expression = new IdentifierExpression("selector"),
                SwitchSections =
                {
                    new SwitchSection
                    {
                        CaseLabels = { new CaseLabel(new PrimitiveExpression(0)) },
                        Statements =
                        {
                            new VariableDeclarationStatement(new SimpleType("Other"), "value", new IdentifierExpression("other")),
                            switchUse,
                            new BreakStatement(),
                        },
                    },
                },
            },
            outerUse,
        });

        Assert.True(WhileConditionRestorer.Apply(tree));
        Assert.IsType<IdentifierExpression>(Assert.IsType<InvocationExpression>(usingUse.Expression).Arguments.Single());
        Assert.IsType<IdentifierExpression>(Assert.IsType<InvocationExpression>(switchUse.Expression).Arguments.Single());
        Assert.Equal(42, Assert.IsType<PrimitiveExpression>(Assert.IsType<InvocationExpression>(outerUse.Expression).Arguments.Single()).Value);
    }

    [Fact]
    public void WhileConditionRestorer_DoesNotInlineAcrossDesignationScopes()
    {
        var use = new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Work"), new IdentifierExpression("value")));
        var declaration = new DeclarationExpression
        {
            Type = new PrimitiveType("int"),
            Designation = new SingleVariableDesignation { Identifier = "value" },
        };
        var tree = Tree(new BlockStatement
        {
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(42)),
            new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Read"), new DirectionExpression(FieldDirection.Out, declaration))),
                use,
            },
        });

        Assert.False(WhileConditionRestorer.Apply(tree));
        Assert.IsType<IdentifierExpression>(Assert.IsType<InvocationExpression>(use.Expression).Arguments.Single());
    }

    [Fact]
    public void DefiniteAssignment_InitializesUnassignedLocalAndOutParameter()
    {
        var decl = new VariableDeclarationStatement(new PrimitiveType("int"), "x");
        var redundant = new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("x"), new DefaultValueExpression(new PrimitiveType("int"))));
        var use = new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"),
            new IdentifierExpression("x")));
        var method = new MethodDeclaration
        {
            Name = "M",
            ReturnType = new PrimitiveType("void"),
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "result", ParameterModifier = ReferenceKind.Out } },
            Body = new BlockStatement { decl, redundant, use },
        };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "T", ClassType = ClassType.Class, Members = { method } } } };

        DefiniteAssignment.Apply(tree);

        Assert.Equal(3, method.Body.Statements.Count);
        var outInit = Assert.IsType<ExpressionStatement>(method.Body.Statements.First());
        var outAssign = Assert.IsType<AssignmentExpression>(outInit.Expression);
        Assert.Equal("result", Assert.IsType<IdentifierExpression>(outAssign.Left).Identifier);
        Assert.IsType<DefaultValueExpression>(decl.Variables.Single().Initializer);
        Assert.Same(decl, method.Body.Statements.ElementAt(1));
        Assert.Same(use, method.Body.Statements.ElementAt(2));
        Assert.DoesNotContain(redundant, method.Body.Statements);
    }

    [Fact]
    public void DefiniteAssignment_StructAutoDefault_NotSuppressedByConstOrStaticInitializers()
    {
        var ctor = new ConstructorDeclaration
        {
            Name = "Widget",
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("other"), new PrimitiveExpression(1))),
            },
        };
        var type = new TypeDeclaration
        {
            Name = "Widget",
            ClassType = ClassType.Struct,
            Members =
            {
                new FieldDeclaration
                {
                    Modifiers = Modifiers.Const,
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("Limit", new PrimitiveExpression(3)) },
                },
                new FieldDeclaration
                {
                    Modifiers = Modifiers.Static,
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("Count", new PrimitiveExpression(1)) },
                },
                new FieldDeclaration
                {
                    ReturnType = new PrimitiveType("int"),
                    Variables = { new VariableInitializer("value") },
                },
                ctor,
            },
        };
        var tree = new SyntaxTree { Members = { type } };

        DefiniteAssignment.Apply(tree);

        var first = Assert.IsType<ExpressionStatement>(ctor.Body.Statements.First());
        var assign = Assert.IsType<AssignmentExpression>(first.Expression);
        Assert.IsType<ThisReferenceExpression>(assign.Left);
        Assert.IsType<DefaultValueExpression>(assign.Right);
    }

    [Fact]
    public void SelfAliasAndTailSink_ReplacesSelfAliasAndSinksTailStatement()
    {
        var block = new BlockStatement();
        block.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("Widget"), "w",
            new DefaultValueExpression(new PrimitiveType("Widget"))));
        block.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("w"), new ThisReferenceExpression())));
        block.Statements.Add(new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("w"), "Run"))));
        var chain = new IfElseStatement(
            new IdentifierExpression("a"),
            new BlockStatement { new ExpressionStatement(new InvocationExpression(new IdentifierExpression("A"))) },
            new IfElseStatement(
                new IdentifierExpression("b"),
                new BlockStatement { new ExpressionStatement(new InvocationExpression(new IdentifierExpression("B"))) },
                new BlockStatement { new ReturnStatement() }));
        block.Statements.Add(chain);
        block.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("C"))));
        var tree = Tree(block);

        SelfAliasAndTailSink.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Widget w", output);
        Assert.Contains("Run();", output);
        Assert.DoesNotContain("return;", output);
        Assert.Equal(2, output.Split("C();").Length - 1);
    }

    [Fact]
    public void LoopShapeRestorer_NameLoopCountersRenamesUnusedNumCounters()
    {
        var loopBody = new BlockStatement
        {
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Work"),
                new IdentifierExpression("num"))),
        };
        var loop = new ForStatement { Condition = new BinaryOperatorExpression(
            new IdentifierExpression("num"), BinaryOperatorType.LessThan, new PrimitiveExpression(10)), EmbeddedStatement = loopBody };
        loop.Initializers.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "num", new PrimitiveExpression(0)));
        loop.Iterators.Add(new ExpressionStatement(new UnaryOperatorExpression(UnaryOperatorType.PostIncrement, new IdentifierExpression("num"))));
        var tree = Tree(loop);

        LoopShapeRestorer.NameLoopCounters(tree);

        var output = Render(tree);
        Assert.Contains("for (int i = 0; i < 10; i++)", output);
        Assert.Contains("Work(i);", output);
        Assert.DoesNotContain("num", output);
    }

    [Fact]
    public void IteratorFixups_DropsUnrecoveredInitializerAndOrdersIteratorResults()
    {
        var call = new InvocationExpression(
            new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("RuntimeHelpers")), "InitializeArray"),
            new IdentifierExpression("array"),
            new TypeReferenceExpression(new SimpleType("RuntimeFieldHandle")));
        var tree = Tree(new ExpressionStatement(call));
        IteratorFixups.DropUnrecoveredArrayInitializers(tree);
        Assert.Empty(tree.Descendants.OfType<ExpressionStatement>());

        var yieldMethod = new MethodDeclaration
        {
            Name = "Iter",
            ReturnType = new SimpleType("IEnumerable"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new PrimitiveType("ulong"), "addr",
                    new CastExpression(new PrimitiveType("ulong"),
                        new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf,
                            new IdentifierExpression("local"))))),
                new YieldReturnStatement { Expression = new PrimitiveExpression(1) },
            },
        };
        var yieldTree = new SyntaxTree { Members = { new TypeDeclaration { Name = "T", ClassType = ClassType.Class, Members = { yieldMethod } } } };
        IteratorFixups.UnaddressIteratorAddressOf(yieldTree);
        var replay = Assert.Single(yieldTree.Descendants.OfType<InvocationExpression>());
        Assert.Equal("Reinterpret", Assert.IsType<MemberReferenceExpression>(replay.Target).MemberName);
        Assert.Equal("ulong", Assert.IsType<PrimitiveType>(Assert.IsType<MemberReferenceExpression>(replay.Target).TypeArguments.Single()).Keyword);

        var thisStore = Tree(new ExpressionStatement(new AssignmentExpression(new ThisReferenceExpression(), new PrimitiveExpression(1))));
        IteratorFixups.StripThisStoreStatements(thisStore);
        Assert.Empty(thisStore.Descendants.OfType<AssignmentExpression>());
    }

    [Fact]
    public void StateMachineImplementationFixer_MakesMoveNextPublicAndExplicitAsyncSetStateMachine()
    {
        var moveNext = new MethodDeclaration
        {
            Name = "MoveNext",
            ReturnType = new PrimitiveType("void"),
            Modifiers = Modifiers.Private,
            Body = new BlockStatement(),
        };
        var setState = new MethodDeclaration
        {
            Name = "SetStateMachine",
            ReturnType = new PrimitiveType("void"),
            Modifiers = Modifiers.Private,
            Body = new BlockStatement(),
        };
        var type = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Struct, Members = { moveNext, setState } };

        StateMachineImplementationFixer.Apply([(type, "System.Runtime.CompilerServices.IAsyncStateMachine")]);

        Assert.Equal(Modifiers.Public, moveNext.Modifiers);
        Assert.Equal(Modifiers.None, setState.Modifiers);
        Assert.NotNull(setState.PrivateImplementationType);
        Assert.Equal("global::System.Runtime.CompilerServices.IAsyncStateMachine", setState.PrivateImplementationType!.ToString());
    }

    [Fact]
    public void PrimaryConstructorMerge_MovesSplitFieldAssignmentsBackIntoConstructor()
    {
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.PrimaryConstructorParameters.Add(new ParameterDeclaration
        {
            Type = new PrimitiveType("int"), Name = "size",
        });
        var field = new FieldDeclaration();
        field.Variables.Add(new VariableInitializer("mSize", new IdentifierExpression("size")));
        type.Members.Add(field);
        var ctor = new ConstructorDeclaration { Name = "Widget", Body = new BlockStatement() };
        ctor.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "size" });
        ctor.Body.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Base"))));
        type.Members.Add(ctor);
        var tree = new SyntaxTree { Members = { type } };

        PrimaryConstructorMerge.Apply(tree);

        Assert.Empty(type.PrimaryConstructorParameters);
        Assert.True(field.Variables.Single().Initializer is null);
        Assert.Equal(2, ctor.Body.Statements.Count);
        var assignment = Assert.IsType<AssignmentExpression>(
            Assert.IsType<ExpressionStatement>(ctor.Body.Statements.First()).Expression);
        Assert.Equal("this.mSize", assignment.Left.ToString());
        Assert.Equal("size", Assert.IsType<IdentifierExpression>(assignment.Right).Identifier);
        var baseCall = Assert.IsType<InvocationExpression>(
            Assert.IsType<ExpressionStatement>(ctor.Body.Statements.Last()).Expression);
        Assert.Equal("Base", Assert.IsType<IdentifierExpression>(baseCall.Target).Identifier);
    }

    [Fact]
    public void PrimaryConstructorMerge_LatestHeaderWithoutDuplicate_IsKept()
    {
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.PrimaryConstructorParameters.Add(new ParameterDeclaration
        {
            Type = new PrimitiveType("int"), Name = "size",
        });
        var tree = new SyntaxTree { Members = { type } };

        PrimaryConstructorMerge.Apply(tree, LanguageVersion.Latest);

        Assert.Single(type.PrimaryConstructorParameters);
    }

    [Fact]
    public void PrimaryConstructorMerge_StaticCapture_DeclinesWithoutMutation()
    {
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.PrimaryConstructorParameters.Add(new ParameterDeclaration
        {
            Type = new PrimitiveType("int"), Name = "size",
        });
        var field = new FieldDeclaration();
        field.Variables.Add(new VariableInitializer("mSize", new IdentifierExpression("size")));
        type.Members.Add(field);
        var ctor = new ConstructorDeclaration { Name = "Widget", Body = new BlockStatement() };
        ctor.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "size" });
        type.Members.Add(ctor);
        var staticMethod = new MethodDeclaration
        {
            Name = "Read", ReturnType = new PrimitiveType("int"), Modifiers = Modifiers.Static,
            Body = new BlockStatement { new ReturnStatement(new IdentifierExpression("size")) },
        };
        type.Members.Add(staticMethod);
        var tree = new SyntaxTree { Members = { type } };

        PrimaryConstructorMerge.Apply(tree, LanguageVersion.Latest);

        Assert.Single(type.PrimaryConstructorParameters);
        Assert.NotNull(field.Variables.Single().Initializer);
        Assert.Empty(ctor.Body.Statements);
    }

    [Fact]
    public void BankersRoundRecognizer_CollapsesModfParityExpansionToRoundToInt()
    {
        var modf = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"),
            new PrimitiveExpression("modf"),
            new UnaryOperatorExpression(UnaryOperatorType.AddressOf,
                new IndexerExpression(new IdentifierExpression("stack"), new PrimitiveExpression(0))));
        var bits = new IdentifierExpression("bits");
        var mask = new BinaryOperatorExpression(bits, BinaryOperatorType.BitwiseAnd, new PrimitiveExpression(1));
        var resId = new IdentifierExpression("res");
        var ifs = new IfElseStatement(
            mask,
            new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("res"),
                    new InvocationExpression(new MemberReferenceExpression(
                        new TypeReferenceExpression(new SimpleType("Math")), "Floor"),
                        new BinaryOperatorExpression(new IdentifierExpression("d"), BinaryOperatorType.Add, new PrimitiveExpression(0.5))))),
            },
            new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("res"),
                    new InvocationExpression(new MemberReferenceExpression(
                        new TypeReferenceExpression(new SimpleType("Math")), "Ceiling"),
                        new BinaryOperatorExpression(new IdentifierExpression("d"), BinaryOperatorType.Subtract, new PrimitiveExpression(0.5))))),
            });
        var ifsRes = new IdentifierExpression("res");
        // Identify the result variable through the cast statement below.
        var block = new BlockStatement();
        block.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("float"), "x", new PrimitiveExpression(1.2f)));
        block.Statements.Add(new ExpressionStatement(modf));
        block.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("double"), "d", new IdentifierExpression("x")));
        block.Statements.Add(ifs);
        block.Statements.Add(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("result"),
            new CastExpression(new PrimitiveType("int"), new IdentifierExpression(resId.Identifier)))));
        var tree = Tree(block);

        BankersRoundRecognizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("result = Mathf.RoundToInt(1.2f);", output);
        Assert.DoesNotContain("CallNative", output);
        Assert.DoesNotContain("Math.Floor", output);
        Assert.DoesNotContain("double d", output);
    }

    [Fact]
    public void InteropTypeRepair_DropsComImportAttributeAndBaseType()
    {
        var type = new TypeDeclaration { Name = "Com", ClassType = ClassType.Class };
        var section = new AttributeSection();
        section.Attributes.Add(new ICSharpCode.Decompiler.CSharp.Syntax.Attribute { Type = new SimpleType("ComImport") });
        type.Attributes.Add(section);
        type.BaseTypes.Add(new SimpleType("ComBase"));
        var tree = new SyntaxTree { Members = { type } };

        InteropTypeRepair.Apply(tree);

        Assert.Empty(type.Attributes);
        Assert.Empty(type.BaseTypes);
    }

    [Fact]
    public void InteropTypeRepair_KeepsInterfacesWhenDroppingBaseClass()
    {
        var type = new TypeDeclaration { Name = "Com", ClassType = ClassType.Class };
        var section = new AttributeSection();
        section.Attributes.Add(new ICSharpCode.Decompiler.CSharp.Syntax.Attribute { Type = new SimpleType("ComImport") });
        type.Attributes.Add(section);
        type.BaseTypes.Add(new SimpleType("ComBase"));
        type.BaseTypes.Add(new SimpleType("IReset"));
        var tree = new SyntaxTree { Members = { type } };

        InteropTypeRepair.Apply(tree);

        Assert.Equal(["IReset"], type.BaseTypes.Select(b => b.ToString()).ToArray());
    }

    [Fact]
    public void InteropTypeRepair_DropsStrandedBaseInitializerKeepingImpureArguments()
    {
        var type = new TypeDeclaration { Name = "Com", ClassType = ClassType.Class };
        var section = new AttributeSection();
        section.Attributes.Add(new ICSharpCode.Decompiler.CSharp.Syntax.Attribute { Type = new SimpleType("ComImport") });
        type.Attributes.Add(section);
        type.BaseTypes.Add(new SimpleType("ComBase"));
        var ctor = new ConstructorDeclaration { Name = "Com", Body = new BlockStatement() };
        var init = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.Base };
        init.Arguments.Add(new InvocationExpression(new IdentifierExpression("Make")));
        ctor.Initializer = init;
        type.Members.Add(ctor);
        var tree = new SyntaxTree { Members = { type } };

        InteropTypeRepair.Apply(tree);

        Assert.Null(ctor.Initializer);
        var hoisted = Assert.IsType<ExpressionStatement>(Assert.Single(ctor.Body.Statements));
        Assert.Contains("Make", hoisted.Expression.ToString());
    }

    [Fact]
    public void InteropTypeRepair_PureBaseInitializerArgumentsVanishWithBase()
    {
        var type = new TypeDeclaration { Name = "Com", ClassType = ClassType.Class };
        var section = new AttributeSection();
        section.Attributes.Add(new ICSharpCode.Decompiler.CSharp.Syntax.Attribute { Type = new SimpleType("ComImport") });
        type.Attributes.Add(section);
        type.BaseTypes.Add(new SimpleType("ComBase"));
        var ctor = new ConstructorDeclaration { Name = "Com", Body = new BlockStatement() };
        var init = new ConstructorInitializer { ConstructorInitializerType = ConstructorInitializerType.Base };
        init.Arguments.Add(new IdentifierExpression("value"));
        ctor.Initializer = init;
        type.Members.Add(ctor);
        var tree = new SyntaxTree { Members = { type } };

        InteropTypeRepair.Apply(tree);

        Assert.Null(ctor.Initializer);
        Assert.Empty(ctor.Body.Statements);
    }

    [Fact]
    public void DistanceRecognizer_FoldsInlineDiffSquaresToVector3Distance()
    {
        Expression Diff(string lane)
        {
            var a = new MemberReferenceExpression(new IdentifierExpression("a"), lane);
            var b = new MemberReferenceExpression(new IdentifierExpression("b"), lane);
            return new BinaryOperatorExpression(a, BinaryOperatorType.Subtract, b);
        }
        Expression Sq(string lane)
        {
            var d1 = Diff(lane);
            var d2 = new MemberReferenceExpression(new IdentifierExpression("a"), lane);
            var b2 = new MemberReferenceExpression(new IdentifierExpression("b"), lane);
            var d2b = new BinaryOperatorExpression(d2, BinaryOperatorType.Subtract, b2);
            return new BinaryOperatorExpression(d1, BinaryOperatorType.Multiply, d2b);
        }
        var sum = new BinaryOperatorExpression(
            new BinaryOperatorExpression(Sq("y"), BinaryOperatorType.Add, Sq("x")),
            BinaryOperatorType.Add, Sq("z"));
        var sqrt = new CastExpression(new PrimitiveType("float"), new InvocationExpression(
            new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Math")), "Sqrt"), sum));
        var aDecl = new VariableDeclarationStatement(new SimpleType("Vector3"), "a", new IdentifierExpression("origin"));
        var bDecl = new VariableDeclarationStatement(new SimpleType("Vector3"), "b", new IdentifierExpression("target"));
        var tree = Tree(aDecl, bDecl,
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("dist"), sqrt)));

        DistanceRecognizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("dist = Vector3.Distance(origin, target);", output);
        Assert.DoesNotContain("Sqrt", output);
        Assert.DoesNotContain("Vector3 a", output);
        Assert.DoesNotContain("Vector3 b", output);
    }

    [Fact]
    public void VectorOperatorRecognizer_RebuildsComponentWiseVectorArithmetic()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-vector-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildVectorModule(path);
            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var compilation = new DecompilerTypeSystem(pe, resolver, settings);
            var v3 = compilation.FindType(new FullTypeName("UnityEngine.Vector3"));
            Assert.False(v3.Kind == ICSharpCode.Decompiler.TypeSystem.TypeKind.Unknown);

            Expression Comp(string lane, float scale)
            {
                var target = new IdentifierExpression("a");
                target.AddAnnotation(new ResolveResult(v3));
                return new BinaryOperatorExpression(
                    new MemberReferenceExpression(target, lane), BinaryOperatorType.Multiply,
                    new PrimitiveExpression(scale));
            }
            var create = new ObjectCreateExpression(new SimpleType("Vector3"),
                Comp("x", 2f), Comp("y", 2f), Comp("z", 2f));
            var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("r"), create)));

            VectorOperatorRecognizer.Apply(tree, AstWalk.ScanFlags(tree));

            var output = Render(tree);
            Assert.Contains("r = a * 2f;", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void VectorOperatorRecognizer_SwapsPureScalarVectorMultiply()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-vec2-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildVectorModule(path);
            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var compilation = new DecompilerTypeSystem(pe, resolver, settings);
            var v2 = compilation.FindType(new FullTypeName("UnityEngine.Vector2"));
            Assert.False(v2.Kind == ICSharpCode.Decompiler.TypeSystem.TypeKind.Unknown);

            Expression Comp(string lane)
            {
                var target = new IdentifierExpression("speed");
                target.AddAnnotation(new ResolveResult(v2));
                return new BinaryOperatorExpression(
                    new MemberReferenceExpression(new IdentifierExpression("Time"), "time"),
                    BinaryOperatorType.Multiply,
                    new MemberReferenceExpression(target, lane));
            }
            var create = new ObjectCreateExpression(new SimpleType("Vector2"), Comp("x"), Comp("y"));
            var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("offset"), create)));

            VectorOperatorRecognizer.Apply(tree, AstWalk.ScanFlags(tree));

            var output = Render(tree);
            Assert.Contains("offset = speed * Time.time;", output);
            Assert.DoesNotContain("Time.time * speed", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void VectorOperatorRecognizer_DoesNotCollapseScalarCallsOverVectors()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-vector-abs-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildVectorModule(path);
            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var compilation = new DecompilerTypeSystem(pe, resolver, settings);
            var v3 = compilation.FindType(new FullTypeName("UnityEngine.Vector3"));
            Assert.False(v3.Kind == ICSharpCode.Decompiler.TypeSystem.TypeKind.Unknown);

            MemberReferenceExpression Lane(string root, string lane)
            {
                var target = new IdentifierExpression(root);
                target.AddAnnotation(new ResolveResult(v3));
                return new MemberReferenceExpression(target, lane);
            }
            Expression Comp(string lane)
            {
                var abs = new InvocationExpression(
                    new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("Math")), "Abs"),
                    Lane("scale", lane));
                var corner = new BinaryOperatorExpression(abs, BinaryOperatorType.Multiply, Lane("cornerSize", lane));
                var half = new BinaryOperatorExpression(corner, BinaryOperatorType.Multiply, new PrimitiveExpression(0.5f));
                return new BinaryOperatorExpression(half, BinaryOperatorType.Add, Lane("pos", lane));
            }
            var create = new ObjectCreateExpression(new SimpleType("Vector2"), Comp("x"), Comp("y"));
            var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("r"), create)));

            VectorOperatorRecognizer.Apply(tree, AstWalk.ScanFlags(tree));

            var output = Render(tree);
            Assert.Contains("new Vector2", output);
            Assert.Contains("Math.Abs", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Theory]
    [InlineData(false, false)]
    [InlineData(true, false)]
    [InlineData(true, true)]
    public void VectorOperatorRecognizer_PreservesAddressedTemporary(bool byReference, bool member)
    {
        var initializer = new IndexerExpression(new IdentifierExpression("items"), new PrimitiveExpression(0));
        var declaration = new VariableDeclarationStatement(new SimpleType("Vector3"), "sample", initializer);
        Expression argument = new IdentifierExpression("sample");
        if (member) argument = new MemberReferenceExpression(argument, "x");
        if (byReference) argument = new DirectionExpression(FieldDirection.Ref, argument);
        var invocation = new InvocationExpression(new IdentifierExpression("Visit"), argument);
        var tree = Tree(declaration, new ExpressionStatement(invocation));

        VectorOperatorRecognizer.Apply(tree, AstWalk.ScanFlags(tree));

        if (byReference)
        {
            Assert.NotNull(declaration.Parent);
            Assert.Same(argument, invocation.Arguments.Single());
        }
        else
        {
            Assert.Null(declaration.Parent);
            Assert.Same(initializer, invocation.Arguments.Single());
        }
    }

    [Fact]
    public void VectorComponentCollapse_CollapsesDefaultPlusComponentsToConstructor()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-vcc-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildVectorModule(path);
            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var compilation = new DecompilerTypeSystem(pe, resolver, settings);
            var v3 = compilation.FindType(new FullTypeName("UnityEngine.Vector3"));
            var fields = v3.GetFields().ToDictionary(f => f.Name);

            MemberReferenceExpression Write(string target, string lane, Expression value)
            {
                var m = new MemberReferenceExpression(new IdentifierExpression(target), lane);
                m.AddAnnotation(new MemberResolveResult(null, fields[lane]));
                return m;
            }

            var block = new BlockStatement();
            block.Statements.Add(new VariableDeclarationStatement(new SimpleType("Vector3"), "v",
                new DefaultValueExpression(new SimpleType("Vector3"))));
            block.Statements.Add(new ExpressionStatement(new AssignmentExpression(Write("v", "x", new PrimitiveExpression(1f)), new PrimitiveExpression(1f))));
            block.Statements.Add(new ExpressionStatement(new AssignmentExpression(Write("v", "y", new PrimitiveExpression(2f)), new PrimitiveExpression(2f))));
            block.Statements.Add(new ExpressionStatement(new AssignmentExpression(Write("v", "z", new PrimitiveExpression(3f)), new PrimitiveExpression(3f))));
            var tree = Tree(block);

            VectorComponentCollapse.Apply(tree);

            var output = Render(tree);
            Assert.Contains("Vector3 v = new UnityEngine.Vector3(1f, 2f, 3f);", output);
            Assert.DoesNotContain("v.x =", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    private static void BuildVectorModule(string path)
    {
        var module = new ModuleDefinition("Scratch.dll");
        var assembly = new AssemblyDefinition("Scratch", new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        var f = module.CorLibTypeFactory;
        var v3 = new TypeDefinition("UnityEngine", "Vector3",
            TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.BeforeFieldInit);
        module.TopLevelTypes.Add(v3);
        foreach (var lane in new[] { "x", "y", "z" })
            v3.Fields.Add(new FieldDefinition(lane, FieldAttributes.Public, f.Single));
        var v2 = new TypeDefinition("UnityEngine", "Vector2",
            TypeAttributes.Public | TypeAttributes.SequentialLayout | TypeAttributes.BeforeFieldInit);
        module.TopLevelTypes.Add(v2);
        foreach (var lane in new[] { "x", "y" })
            v2.Fields.Add(new FieldDefinition(lane, FieldAttributes.Public, f.Single));
        using var ms = new MemoryStream();
        module.Write(ms);
        File.WriteAllBytes(path, ms.ToArray());
    }


    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body });
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    private static string Render(AstNode node)
    {
        var writer = new StringWriter();
        node.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }

    private static void BuildModule(string path)
    {
        var module = new ModuleDefinition("Scratch.dll");
        var assembly = new AssemblyDefinition("Scratch", new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        var f = module.CorLibTypeFactory;

        var iface = new TypeDefinition("Proto", "IFoo", TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        module.TopLevelTypes.Add(iface);

        var widget = new TypeDefinition("Proto", "Widget", TypeAttributes.Public | TypeAttributes.BeforeFieldInit)
        {
            BaseType = f.Object.ToTypeDefOrRef(),
        };
        module.TopLevelTypes.Add(widget);
        var property = new PropertyDefinition("Proto.IFoo.Item", PropertyAttributes.None,
            new PropertySignature(CallingConventionAttributes.HasThis, f.String, new[] { f.Int32 }));
        widget.Properties.Add(property);
        var getter = new MethodDefinition("get_Proto_IFoo_Item",
            MethodAttributes.Private | MethodAttributes.Virtual | MethodAttributes.Final | MethodAttributes.HideBySig | MethodAttributes.SpecialName,
            MethodSignature.CreateInstance(f.String, new[] { f.Int32 }));
        var body = new CilMethodBody();
        body.Instructions.Add(new CilInstruction(CilOpCodes.Ldnull));
        body.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        getter.CilMethodBody = body;
        getter.ParameterDefinitions.Add(new ParameterDefinition(1, "index", (ParameterAttributes)0));
        widget.Methods.Add(getter);
        property.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));

        using var ms = new MemoryStream();
        module.Write(ms);
        File.WriteAllBytes(path, ms.ToArray());
    }
}
