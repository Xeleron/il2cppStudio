using System.Reflection;
using System.Text;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using ICSharpCode.Decompiler.TypeSystem.Implementation;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// The pattern pass is a sequence of independent repairs, so the contract worth pinning is the order they run in, that
/// each entry still names a real repair, and that running the pass over its own output changes nothing.
/// </summary>
public sealed class CompilePatternTests
{
    private static readonly string[] ExpectedOrder =
    [
        "RepairPointerIdentifiers",
        "RepairPointerTypes",
        "RepairAbstractConstructions",
        "RepairConstructorBodies",
        "RepairBaseInitializers",
        "RepairNullCasts",
        "RepairAsExpressions",
        "RepairReadonlyAssignments",
        "RepairInvocations",
        "RepairRefReturns",
        "RepairRefArguments",
        "RepairStringInternals",
        "RepairInstanceStatements",
        "RepairOpenGenericReceivers",
        "RepairMemberReferences",
        "RepairStaticFieldInitializers",
        "RepairStaticDefaults",
        "RepairBitNotPatterns",
        "RepairBooleanCasts",
        "RepairFunctionPointerDelegates",
        "NormalizeSwitchLabelTypes",
        "RenameCollidingEventBackingFields",
        "RemoveBareLambdaStatements",
        "RepairInlinedHashCore",
    ];

    [Fact]
    public void AlignMissingBaseArguments_UniqueExactAlignmentOnly()
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe,
            new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var str = compilation.FindType(KnownTypeCode.String);
        var i32 = compilation.FindType(KnownTypeCode.Int32);
        var obj = compilation.FindType(KnownTypeCode.Object);

        // Missing trailing slot filled by the one unused exact-typed parameter.
        var aligned = CompilePatterns.AlignMissingBaseArguments(
            [str, i32], [str, i32, obj], [("items", obj), ("other", str)]);
        Assert.NotNull(aligned);
        Assert.Equal([(2, "items")], aligned!);

        // Two unused parameters of the missing type: ambiguous, decline.
        Assert.Null(CompilePatterns.AlignMissingBaseArguments(
            [str], [str, obj], [("a", obj), ("b", obj)]));

        // No exact-typed unused parameter: decline, never invent a value.
        Assert.Null(CompilePatterns.AlignMissingBaseArguments(
            [str], [str, obj], [("a", i32)]));

        // Existing argument incompatible with every alignment: decline.
        Assert.Null(CompilePatterns.AlignMissingBaseArguments(
            [i32], [str, obj], [("a", obj)]));
    }

    [Fact]
    public void RepairAsExpressions_WrapsArraySourceInObjectCastForClassTarget()
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var arrayType = new ArrayType(compilation, compilation.FindType(KnownTypeCode.String));
        var targetType = compilation.FindType(new FullTypeName("System.Text.StringBuilder"));
        var source = new IdentifierExpression("values");
        source.AddAnnotation(new ResolveResult(arrayType));
        var asType = new SimpleType("StringBuilder");
        asType.AddAnnotation(new TypeResolveResult(targetType));
        var tree = Tree(new ExpressionStatement(new AsExpression(source, asType)));

        CompilePatterns.Apply(tree, default, null);

        var output = Render(tree);
        Assert.Contains("(object)values", output);
        Assert.Contains("as StringBuilder", output);
    }

    [Fact]
    public void RepairAsExpressions_LeavesObjectSourceAlone()
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var source = new IdentifierExpression("value");
        source.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var asType = new SimpleType("StringBuilder");
        asType.AddAnnotation(new TypeResolveResult(compilation.FindType(new FullTypeName("System.Text.StringBuilder"))));
        var tree = Tree(new ExpressionStatement(new AsExpression(source, asType)));

        CompilePatterns.Apply(tree, default, null);

        Assert.DoesNotContain("(object)value", Render(tree));
    }

    [Theory]
    [InlineData("System.DateTime", "System.IDisposable", true)]
    [InlineData("System.DateTime", "System.IFormattable", false)]
    [InlineData("System.Span`1", "System.IDisposable", false)]
    public void RepairAsExpressions_PreservesBoxedInterfaceTest(string sourceName, string targetName, bool expectsBox)
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sourceType = compilation.FindType(new FullTypeName(sourceName));
        var targetType = compilation.FindType(new FullTypeName(targetName));
        Assert.Equal(TypeKind.Struct, sourceType.Kind);
        Assert.Equal(TypeKind.Interface, targetType.Kind);
        var source = new IdentifierExpression("value");
        source.AddAnnotation(new ResolveResult(sourceType));
        var asType = new SimpleType(targetType.Name);
        asType.AddAnnotation(new TypeResolveResult(targetType));
        var tree = Tree(new ExpressionStatement(new AsExpression(source, asType)));

        CompilePatterns.Apply(tree, default, null);

        Assert.Equal(expectsBox, Render(tree).Contains("(object)value", StringComparison.Ordinal));
    }

    [Fact]
    public void RepairsRunInThePinnedOrder()
    {
        var tree = Tree(new ExpressionStatement(new IdentifierExpression("ready")));

        var order = CompilePatterns.Steps(
                CompilePatterns.PatternNodes.Collect(tree), CompilePatterns.BclNodes.Collect(tree), tree, null)
            .Select(step => step.Name)
            .ToArray();

        Assert.Equal(ExpectedOrder, order);
    }

    [Fact]
    public void EveryPinnedStepNamesARealRepair()
    {
        var repairs = typeof(CompilePatterns)
            .GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic)
            .Concat(typeof(PatternBclRepair).GetMethods(BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic))
            .Select(method => method.Name)
            .ToHashSet(StringComparer.Ordinal);

        Assert.All(ExpectedOrder, name => Assert.Contains(name, repairs));
    }

    [Fact]
    public void SecondRunChangesNothing()
    {
        // A null literal cast and an `as` cast are the shapes the pass rewrites; the point is that the first run leaves
        // nothing behind for the second one to match.
        var cast = new CastExpression(new SimpleType("Target"), new NullReferenceExpression());
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign, cast)));

        CompilePatterns.Apply(tree, default, null);
        var once = Render(tree);
        CompilePatterns.Apply(tree, default, null);

        Assert.Equal(once, Render(tree));
    }

    [Fact]
    public void ReinterpretFixupsSecondRunChangesNothing()
    {
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret",
            new CastExpression(new PrimitiveType("nint"),
                new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new IdentifierExpression("value"))),
            typeArgument: new PrimitiveType("int"))));
        AddLocal(tree, new PrimitiveType("int"), "value");

        ReinterpretFixups.Apply(tree);
        var once = Render(tree);
        ReinterpretFixups.Apply(tree);
        Assert.Equal(once, Render(tree));

        // The address existed only to reach the object parameter, so the value itself is the argument.
        Assert.Contains("Reinterpret<int>(value)", once);
        Assert.DoesNotContain("&value", once);
    }

    [Fact]
    public void UnresolvedLdtokenFieldHandleBecomesAPlaceholderArgument()
    {
        var ldtoken = new InvocationExpression(new IdentifierExpression("__ldtoken"),
            new MemberReferenceExpression(new IdentifierExpression("Row"), "Field"));
        var handle = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("FieldInfo"), "GetFieldFromHandle"), ldtoken);
        var tree = Tree(new ExpressionStatement(
            new InvocationExpression(new IdentifierExpression("Take"), handle)));

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("FieldInfo.GetFieldFromHandle(Il2CppStudio.Native.NativeIntrinsics.Reinterpret<RuntimeFieldHandle>(\"ldtoken Row.Field\"))", output);
        Assert.DoesNotContain("__ldtoken", output);
    }

    [Fact]
    public void RefLikeArgumentDoesNotBecomeADefaultValue()
    {
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret",
            new IdentifierExpression("buffer"), typeArgument: new SimpleType("MyStruct"))));
        AddLocal(tree, new SimpleType("Span"), "buffer");

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("default(MyStruct)", output);
        Assert.Contains("Reinterpret<MyStruct>(buffer)", output);
    }

    [Fact]
    public void ResolvedEnumValueFoldsToACast()
    {
        var argument = new IdentifierExpression("mode");
        argument.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new EnumStub("Mode")));
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret", argument, typeArgument: new PrimitiveType("int"))));
        AddLocal(tree, new SimpleType("Mode"), "mode");

        ReinterpretFixups.FoldEnums(tree);

        var output = Render(tree);
        Assert.Contains("(int)mode", output);
        Assert.DoesNotContain("Reinterpret<int>", output);
    }

    [Theory]
    [InlineData("uint", "int", true)]
    [InlineData("int", "uint", true)]
    [InlineData("ulong", "long", true)]
    [InlineData("long", "ulong", true)]
    [InlineData("ulong", "int", false)]
    [InlineData("uint", "long", false)]
    [InlineData("float", "int", false)]
    public void NestedSameWidthReinterpretFoldsToUncheckedCast(string outer, string inner, bool folds)
    {
        var innerCall = Invoke("Reinterpret", new IdentifierExpression("section"), typeArgument: new PrimitiveType(inner));
        var outerCall = Invoke("Reinterpret", innerCall, typeArgument: new PrimitiveType(outer));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign, outerCall)));
        AddLocal(tree, new PrimitiveType(outer), "value");
        AddLocal(tree, new SimpleType("Section"), "section");

        ReinterpretFixups.FoldEnums(tree);

        var output = Render(tree);
        if (folds)
        {
            Assert.Contains("unchecked", output);
            Assert.Contains($"({outer})", output);
            Assert.Contains($"Reinterpret<{inner}>(section)", output);
            Assert.DoesNotContain($"Reinterpret<{outer}>", output);
            Assert.Equal(1, output.Split("(section)").Length - 1);
        }
        else
        {
            Assert.Contains($"Reinterpret<{outer}>", output);
            Assert.Contains($"Reinterpret<{inner}>(section)", output);
        }
    }

    [Fact]
    public void EnumValueKeepsANonPrimitiveReinterpret()
    {
        var argument = new IdentifierExpression("mode");
        argument.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new EnumStub("Mode")));
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret", argument, typeArgument: new SimpleType("Vector3"))));
        AddLocal(tree, new SimpleType("Mode"), "mode");

        ReinterpretFixups.FoldEnums(tree);

        Assert.Contains("Reinterpret<Vector3>(mode)", Render(tree));
    }

    [Fact]
    public void MemberOfANonGenericSystemTypeIsNotReplacedByZero()
    {
        // `System.Math.PI` is a public const, but the reference view the pattern pass sees can miss the member (it did
        // for every Math.PI in the export). A non-generic receiver names its members literally, so a miss is not the
        // unresolved instantiation this repair is for - rewriting it zeroed every camera angle constant.
        var pi = new MemberReferenceExpression(new IdentifierExpression("Math"), "PI");
        pi.Target.AddAnnotation(new ICSharpCode.Decompiler.Semantics.ResolveResult(new ClassStub("Math", "System")));
        var cast = new CastExpression(new PrimitiveType("float"), pi);
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("angle"), AssignmentOperatorType.Assign, cast)));
        AddLocal(tree, new PrimitiveType("float"), "angle");

        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("(float)Math.PI", Render(tree));
    }

    [Fact]
    public void TryRemapInaccessibleBindingRejectsStaticIntPtrInjectedBindings()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(BindingFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(
            pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var td = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BindingFixture));
        var staticGet = td.GetMethods(m => m.Name == "get_Value_Injected").Single();
        var staticSet = td.GetMethods(m => m.Name == "set_Value_Injected").Single();
        var instanceSet = td.GetMethods(m => m.Name == "SetValue").Single();

        // Static *_Injected(IntPtr) getter must not remap to ptr.Value.
        var getMr = new MemberReferenceExpression(new IdentifierExpression("BindingFixture"), "get_Value_Injected");
        var getInv = new InvocationExpression(getMr, new IdentifierExpression("ptr"));
        _ = new ExpressionStatement(getInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(getInv, getMr, staticGet, td));

        // Static *_Injected(IntPtr, ref int) setter must not remap to ptr.Value = ref v.
        var setMr = new MemberReferenceExpression(new IdentifierExpression("BindingFixture"), "set_Value_Injected");
        var setInv = new InvocationExpression(setMr, new IdentifierExpression("ptr"),
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("v")));
        _ = new ExpressionStatement(setInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(setInv, setMr, staticSet, td));

        // Instance SetValue(ref int) setter remaps and unwraps the ref modifier.
        var instMr = new MemberReferenceExpression(new IdentifierExpression("self"), "SetValue");
        var instInv = new InvocationExpression(instMr, new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("v")));
        var stmt = new ExpressionStatement(instInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(instInv, instMr, instanceSet, td));
        Assert.Equal("self.Value = v;", stmt.ToString().Trim());

        // A named setter argument must not survive as `self.Flag = value: true;`.
        var flagSet = td.GetMethods(m => m.Name == "set_Flag_Injected").Single();
        var flagMr = new MemberReferenceExpression(new IdentifierExpression("BindingFixture"), "set_Flag_Injected");
        var flagInv = new InvocationExpression(flagMr, new IdentifierExpression("self"),
            new NamedArgumentExpression("value", new PrimitiveExpression(true)));
        var flagStmt = new ExpressionStatement(flagInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(flagInv, flagMr, flagSet, td));
        Assert.Equal("self.Flag = true;", flagStmt.ToString().Trim());

        // A pointer-like injected setter value must not be assigned to an object-typed property.
        var targetSet = td.GetMethods(m => m.Name == "set_Target_Injected").Single();
        var targetMr = new MemberReferenceExpression(new IdentifierExpression("BindingFixture"), "set_Target_Injected");
        var targetInv = new InvocationExpression(targetMr, new IdentifierExpression("self"), new IdentifierExpression("ptr"));
        var targetStmt = new ExpressionStatement(targetInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(targetInv, targetMr, targetSet, td));
        Assert.Contains("set_Target_Injected", targetStmt.ToString());

        var targetFixtureSet = td.GetMethods(m => m.Name == "set_TargetFixture_Injected").Single();
        var obj = new IdentifierExpression("obj");
        var cachedPtr = new MemberReferenceExpression(obj, "m_CachedPtr");
        var tfMr = new MemberReferenceExpression(new IdentifierExpression("BindingFixture"), "set_TargetFixture_Injected");
        var tfInv = new InvocationExpression(tfMr, new IdentifierExpression("self"), cachedPtr);
        var tfStmt = new ExpressionStatement(tfInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(tfInv, tfMr, targetFixtureSet, td));
        Assert.Same(tfInv, tfStmt.Expression);
    }

    [Fact]
    public void TryRemapInaccessibleDisposeTrueAndDictionaryTryInsert()
    {
        using var pe = new PEFile(typeof(DisposableFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new DecompilerTypeSystem(pe, resolver);
        var td = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(DisposableFixture));
        var disposeBool = td.GetMethods(m => m.Name == "Dispose" && m.Parameters.Count == 1).Single();

        var mr = new MemberReferenceExpression(new IdentifierExpression("resource"), "Dispose");
        var inv = new InvocationExpression(mr, new PrimitiveExpression(true));
        var stmt = new ExpressionStatement(inv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(inv, mr, disposeBool, td));
        Assert.Contains("resource.Dispose", stmt.ToString());
        Assert.DoesNotContain("true", stmt.ToString());

        // The finalizer path must not become the public Dispose().
        var mr2 = new MemberReferenceExpression(new IdentifierExpression("resource"), "Dispose");
        var inv2 = new InvocationExpression(mr2, new PrimitiveExpression(false));
        _ = new ExpressionStatement(inv2);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(inv2, mr2, disposeBool, td));

        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var dictionaryTd = dictionary.GetDefinition()!;
        var tryInsert = dictionary.GetMethods(m => m.Name == "TryInsert").Single();
        var mr3 = new MemberReferenceExpression(new IdentifierExpression("map"), "TryInsert");
        var behaviour = new MemberReferenceExpression(
            new IdentifierExpression("InsertionBehavior"), "OverwriteExisting");
        var inv3 = new InvocationExpression(mr3,
            new IdentifierExpression("key"), new IdentifierExpression("value"), behaviour);
        var stmt3 = new ExpressionStatement(inv3);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(inv3, mr3, tryInsert, dictionaryTd));
        Assert.Contains("map", stmt3.ToString());
        Assert.Contains("[key] = value", stmt3.ToString());
    }

    [Fact]
    public void TryInsertWrapperRecoverySelectsPublicWrapperByBehaviour()
    {
        using var pe = new PEFile(typeof(DisposableFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new DecompilerTypeSystem(pe, resolver);
        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var dictionaryTd = dictionary.GetDefinition()!;
        var tryInsert = dictionary.GetMethods(m => m.Name == "TryInsert").Single();

        (InvocationExpression Inv, MemberReferenceExpression Mr) Make(Expression behaviour)
        {
            var mr = new MemberReferenceExpression(new IdentifierExpression("map"), "TryInsert");
            return (new InvocationExpression(mr,
                new IdentifierExpression("key"), new IdentifierExpression("value"), behaviour), mr);
        }
        static MemberReferenceExpression Behaviour(string name) =>
            new(new IdentifierExpression("InsertionBehavior"), name);

        var (addInv, addMr) = Make(Behaviour("ThrowOnExisting"));
        var addStmt = new ExpressionStatement(addInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(addInv, addMr, tryInsert, dictionaryTd));
        Assert.Contains("map.Add", addStmt.ToString());

        // Add returns void: a consumed bool result declines.
        var (usedInv, usedMr) = Make(Behaviour("ThrowOnExisting"));
        _ = new AssignmentExpression(new IdentifierExpression("ok"), usedInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(usedInv, usedMr, tryInsert, dictionaryTd));

        var (tryAddInv, tryAddMr) = Make(Behaviour("None"));
        _ = new AssignmentExpression(new IdentifierExpression("ok"), tryAddInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(tryAddInv, tryAddMr, tryInsert, dictionaryTd));
        Assert.Contains("map.TryAdd", tryAddInv.ToString());

        // Numeric behaviour derives from the enum metadata.
        var (numericInv, numericMr) = Make(new PrimitiveExpression(2));
        var numericStmt = new ExpressionStatement(numericInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(numericInv, numericMr, tryInsert, dictionaryTd));
        Assert.Contains("map.Add", numericStmt.ToString());

        // A non-numeric constant behaviour declines without throwing:
        // deriving a numeric value from it must not fail the whole type.
        var (textInv, textMr) = Make(new PrimitiveExpression("behaviour"));
        _ = new ExpressionStatement(textInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(textInv, textMr, tryInsert, dictionaryTd));

        var (computedInv, computedMr) = Make(new IdentifierExpression("behaviour"));
        _ = new ExpressionStatement(computedInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(computedInv, computedMr, tryInsert, dictionaryTd));

        // Indexer setter yields the value, not bool: consumed declines.
        var (overwriteInv, overwriteMr) = Make(Behaviour("OverwriteExisting"));
        _ = new AssignmentExpression(new IdentifierExpression("ok"), overwriteInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(overwriteInv, overwriteMr, tryInsert, dictionaryTd));

        // Cast-wrapped numeric behaviour still derives from metadata.
        var (castInv, castMr) = Make(new CastExpression(
            new SimpleType("InsertionBehavior"), new PrimitiveExpression(2)));
        var castStmt = new ExpressionStatement(castInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(castInv, castMr, tryInsert, dictionaryTd));
        Assert.Contains("map.Add", castStmt.ToString());

        // A same-named member on another type is not the behaviour enum.
        var (wrongInv, wrongMr) = Make(new MemberReferenceExpression(
            new IdentifierExpression("OtherBehavior"), "ThrowOnExisting"));
        _ = new ExpressionStatement(wrongInv);
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(wrongInv, wrongMr, tryInsert, dictionaryTd));
    }

    [Fact]
    public void TryInsertWrapperRecoveryUnwrapsNamedArguments()
    {
        using var pe = new PEFile(typeof(DisposableFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new DecompilerTypeSystem(pe, resolver);
        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var dictionaryTd = dictionary.GetDefinition()!;
        var tryInsert = dictionary.GetMethods(m => m.Name == "TryInsert").Single();
        var names = tryInsert.Parameters.Select(p => p.Name).ToList();

        (InvocationExpression Inv, MemberReferenceExpression Mr) MakeNamed(string behaviourName)
        {
            var mr = new MemberReferenceExpression(new IdentifierExpression("map"), "TryInsert");
            return (new InvocationExpression(mr,
                new NamedArgumentExpression(names[0], new IdentifierExpression("key")),
                new NamedArgumentExpression(names[1], new IdentifierExpression("value")),
                new NamedArgumentExpression(names[2],
                    new MemberReferenceExpression(new IdentifierExpression("InsertionBehavior"), behaviourName))), mr);
        }

        var (addInv, addMr) = MakeNamed("ThrowOnExisting");
        var addStmt = new ExpressionStatement(addInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(addInv, addMr, tryInsert, dictionaryTd));
        Assert.Contains("map.Add", addStmt.ToString());
        Assert.DoesNotContain(":", addStmt.ToString());

        var (overwriteInv, overwriteMr) = MakeNamed("OverwriteExisting");
        var overwriteStmt = new ExpressionStatement(overwriteInv);
        Assert.True(CompilePatterns.TryRemapInaccessibleBinding(overwriteInv, overwriteMr, tryInsert, dictionaryTd));
        Assert.Contains("[key] = value", overwriteStmt.ToString());
        Assert.DoesNotContain(":", overwriteStmt.ToString());

        // Reordered named arguments decline without mutation.
        var mr = new MemberReferenceExpression(new IdentifierExpression("map"), "TryInsert");
        var reordered = new InvocationExpression(mr,
            new NamedArgumentExpression(names[1], new IdentifierExpression("value")),
            new NamedArgumentExpression(names[0], new IdentifierExpression("key")),
            new NamedArgumentExpression(names[2],
                new MemberReferenceExpression(new IdentifierExpression("InsertionBehavior"), "None")));
        var reorderedStmt = new ExpressionStatement(reordered);
        var before = reorderedStmt.ToString();
        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(reordered, mr, tryInsert, dictionaryTd));
        Assert.Equal(before, reorderedStmt.ToString());
    }

    [Fact]
    public void FindEntrySignTestRecoversContainsKey()
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var find = FindEntryProxy.Create(dictionary, ts.FindType(KnownTypeCode.Int32));
        var cases = new (BinaryOperatorType Op, int Constant, bool? Found)[]
        {
            (BinaryOperatorType.GreaterThanOrEqual, 0, true),
            (BinaryOperatorType.GreaterThan, -1, true),
            (BinaryOperatorType.InEquality, -1, true),
            (BinaryOperatorType.LessThan, 0, false),
            (BinaryOperatorType.Equality, -1, false),
            (BinaryOperatorType.LessThanOrEqual, -1, false),
            (BinaryOperatorType.InEquality, 0, null),
            (BinaryOperatorType.Equality, 0, null),
            (BinaryOperatorType.GreaterThan, 0, null),
            (BinaryOperatorType.LessThanOrEqual, 0, null),
            (BinaryOperatorType.GreaterThanOrEqual, -1, null),
        };
        foreach (var (op, constant, found) in cases)
        {
            var receiver = new IdentifierExpression("map");
            receiver.AddAnnotation(new ResolveResult(dictionary));
            var target = new MemberReferenceExpression(receiver, "FindEntry");
            var call = new InvocationExpression(target, new IdentifierExpression("key"));
            var ret = new ReturnStatement(new BinaryOperatorExpression(call, op, new PrimitiveExpression(constant)));
            var before = ret.ToString();
            Assert.Equal(found.HasValue, CompilePatterns.TryRemapInaccessibleBinding(call, target, find, dictionary.GetDefinition()!));
            if (found is null) Assert.Equal(before, ret.ToString());
            else
            {
                Assert.Equal("ContainsKey", target.MemberName);
                if (found.Value) Assert.Same(call, ret.Expression);
                else Assert.True(ret.Expression is UnaryOperatorExpression { Operator: UnaryOperatorType.Not } negation
                    && negation.Expression == call);
            }
        }
    }

    [Fact]
    public void FindEntryDeclinePreservesInaccessibleCallAndItsEffects()
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var find = FindEntryProxy.Create(dictionary, ts.FindType(KnownTypeCode.Int32));
        foreach (var constant in new[] { -1, 0 })
        {
            var receiver = new IdentifierExpression("map");
            receiver.AddAnnotation(new ResolveResult(dictionary));
            var target = new MemberReferenceExpression(receiver, "FindEntry");
            var call = new InvocationExpression(target, new InvocationExpression(new IdentifierExpression("NextKey")));
            call.AddAnnotation(new InvocationResolveResult(new ResolveResult(dictionary), find));
            var tree = Tree(new ReturnStatement(new BinaryOperatorExpression(call, BinaryOperatorType.InEquality,
                new PrimitiveExpression(constant))));
            tree.Members.Single().AddAnnotation(new TypeResolveResult(ts.FindType(typeof(CompilePatternTests))));
            var before = Render(tree);

            CompilePatterns.Apply(tree, default, null);

            if (constant == 0) Assert.Equal(before, Render(tree));
            else Assert.Contains("return map.ContainsKey(NextKey());", Render(tree));
        }
    }

    [Fact]
    public void FindEntryLocalRequiresOneImmediateUnconditionalReadOfTheSameSlot()
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var integer = ts.FindType(KnownTypeCode.Int32);
        var find = FindEntryProxy.Create(dictionary, integer);
        foreach (var shape in new[] { "declaration", "split", "unbound", "shadow", "reuse", "alias", "loop",
                     "branch", "order", "write", "unknown-receiver", "wrong-receiver", "wrong-key", "wrong-result" })
        {
            var receiver = new IdentifierExpression("map");
            if (shape != "unknown-receiver")
                receiver.AddAnnotation(new ResolveResult(shape == "wrong-receiver" ? ts.FindType(typeof(Dictionary<int, object>)) : dictionary));
            var target = new MemberReferenceExpression(receiver, "FindEntry");
            var call = new InvocationExpression(target, new IdentifierExpression("key"));
            var slot = new ILVariableResolveResult(new ICSharpCode.Decompiler.IL.ILVariable(ICSharpCode.Decompiler.IL.VariableKind.Local, integer));
            var read = new IdentifierExpression("index");
            if (shape != "unbound")
                read.AddAnnotation(shape == "shadow" ? new ILVariableResolveResult(
                    new ICSharpCode.Decompiler.IL.ILVariable(ICSharpCode.Decompiler.IL.VariableKind.Local, integer)) : slot);
            var declaration = new VariableDeclarationStatement(new PrimitiveType("int"), "index");
            declaration.Variables.Single().AddAnnotation(slot);
            var tree = Tree(declaration);
            var body = (BlockStatement)declaration.Parent!;
            if (shape is "split" or "write")
            {
                var write = new IdentifierExpression("index");
                if (shape != "write") write.AddAnnotation(slot);
                body.Add(new ExpressionStatement(new AssignmentExpression(write, call)));
            }
            else declaration.Variables.Single().Initializer = new ParenthesizedExpression(call);
            var comparison = new BinaryOperatorExpression(
                new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression(1)),
                BinaryOperatorType.LessThan, new ParenthesizedExpression(read));
            var sideEffect = new InvocationExpression(new IdentifierExpression("Other"));
            body.Add(shape switch
            {
                "loop" => new WhileStatement { Condition = comparison, EmbeddedStatement = new BlockStatement() },
                "branch" => new IfElseStatement(sideEffect, new ReturnStatement(comparison)),
                "order" => new ReturnStatement(new BinaryOperatorExpression(sideEffect, BinaryOperatorType.BitwiseAnd, comparison)),
                "split" => new ReturnStatement(comparison),
                _ => new IfElseStatement(comparison, new BlockStatement()),
            });
            if (shape is "reuse" or "alias")
            {
                var extra = new IdentifierExpression(shape == "alias" ? "other" : "index");
                extra.AddAnnotation(slot);
                body.Add(new ReturnStatement(extra));
            }
            var method = shape switch
            {
                "wrong-key" => FindEntryProxy.Create(dictionary, integer, integer),
                "wrong-result" => FindEntryProxy.Create(dictionary, ts.FindType(KnownTypeCode.Boolean)),
                _ => find,
            };
            var before = Render(tree);
            var applied = CompilePatterns.TryRemapInaccessibleBinding(call, target, method, dictionary.GetDefinition()!);
            Assert.Equal(shape is "declaration" or "split", applied);
            if (!applied) Assert.Equal(before, Render(tree));
            else
            {
                var output = Render(tree);
                Assert.DoesNotContain("index", output);
                Assert.DoesNotContain("FindEntry", output);
                Assert.Contains("map.ContainsKey(key)", output);
                if (shape == "split")
                {
                    var gate = CompileGate.Check(new Dictionary<string, string>
                    {
                        ["Lookup.cs"] = $"class Lookup {{ bool Has(System.Collections.Generic.Dictionary<string, object> map, string key) {body} }}",
                    }, [typeof(Dictionary<,>).Assembly.Location]);
                    Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(gate.Note)));
                }
            }
        }
    }

    [Fact]
    public void TryGetValueOnlyRetypesAnExplicitOutSlotOnTheResolvedDictionary()
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var dictionary = ts.FindType(typeof(Dictionary<string, int>));
        var method = dictionary.GetMethods(m => m.Name == "TryGetValue").Single();
        foreach (var shape in new[] { "standard", "no-out", "one", "three", "unknown", "unknown-receiver",
                     "other-receiver", "other-declaration", "conflict", "other-target", "extra-use", "wrong-label" })
        {
            var receiver = new IdentifierExpression("map");
            if (shape != "unknown-receiver")
                receiver.AddAnnotation(new ResolveResult(shape == "other-receiver" ? ts.FindType(typeof(Dictionary<string, long>)) : dictionary));
            var target = new MemberReferenceExpression(receiver, "TryGetValue");
            var call = new InvocationExpression(target, new PrimitiveExpression("key"));
            var variable = new OutVarDeclarationExpression(new PrimitiveType("object"), "value");
            if (shape != "one") call.Arguments.Add(shape switch
            {
                "no-out" => new IdentifierExpression("value"),
                "wrong-label" => new NamedArgumentExpression("key", variable),
                _ => variable,
            });
            if (shape == "three") call.Arguments.Add(new InvocationExpression(new IdentifierExpression("Effect")));
            var other = ts.FindType(typeof(IDictionary<string, int>)).GetMethods(m => m.Name == "TryGetValue").First();
            if (shape != "unknown") call.AddAnnotation(new InvocationResolveResult(
                shape == "other-target" ? new ResolveResult(other.DeclaringType!) : null,
                shape == "other-declaration" ? other : method));
            if (shape == "conflict") target.AddAnnotation(new MemberResolveResult(null, other));
            var tree = Tree(new ExpressionStatement(call));
            if (shape == "extra-use") call.GetParent<BlockStatement>()!.Add(new ReturnStatement(new IdentifierExpression("value")));
            var before = Render(tree);
            CompileFixups.RepairErasedArguments(tree, ts);
            CompileFixups.RetypeErasedOutVars(tree);
            NullGuardCleaner.RepairArgumentSlotShapes(tree);
            if (shape != "standard") Assert.Equal(before, Render(tree));
            else
            {
                Assert.Contains("out var value", Render(tree));
                var gate = CompileGate.Check(new Dictionary<string, string>
                {
                    ["Lookup.cs"] = $"class Lookup {{ bool Has(System.Collections.Generic.Dictionary<string, int> map) => {call}; }}",
                }, [typeof(Dictionary<,>).Assembly.Location]);
                Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(gate.Note)));
            }
        }
    }

    private sealed class Lookup<TKey, T>
    {
        public bool TryGetValue(TKey key, T value) => false;
        public bool TryGetValue(TKey key, out object value, bool enabled)
        {
            value = key!;
            return enabled;
        }
    }

    [Fact]
    public void TryGetValueNonstandardOverloadsKeepTheirReceiverArgumentsAndEffects()
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var definition = ts.FindType(typeof(Lookup<,>)).GetDefinition()!;
        var lookup = new ParameterizedType(definition, [ts.FindType(KnownTypeCode.String), definition.TypeParameters[1]]);
        var methods = lookup.GetMethods(m => m.Name == "TryGetValue").ToArray();
        Assert.Equal(2, methods.Length);
        foreach (var method in methods)
        {
            var receiver = new IdentifierExpression("map");
            receiver.AddAnnotation(new ResolveResult(lookup));
            var target = new MemberReferenceExpression(receiver, method.Name);
            var call = new InvocationExpression(target, new PrimitiveExpression("key"));
            call.AddAnnotation(new InvocationResolveResult(new ResolveResult(lookup), method));
            if (method.Parameters.Count == 2)
                call.Arguments.Add(new DefaultValueExpression(new SimpleType("T")));
            else
            {
                call.Arguments.Add(new OutVarDeclarationExpression(new PrimitiveType("object"), "value"));
                call.Arguments.Add(new InvocationExpression(new IdentifierExpression("Effect")));
            }
            var printed = new SimpleType("Lookup", new PrimitiveType("string"), new SimpleType("T"));
            var tree = Tree(new VariableDeclarationStatement(printed, "map", new ObjectCreateExpression(printed.Clone())),
                new ExpressionStatement(call));
            tree.Members.OfType<TypeDeclaration>().Single().TypeParameters.Add(new TypeParameterDeclaration("T"));
            var before = call.ToString();

            CompileFixups.Apply(tree);
            CompileFixups.ApplyLateCleanups(tree, ts);
            NullGuardCleaner.RepairArgumentSlotShapes(tree);

            Assert.Same(tree, call.GetParent<SyntaxTree>());
            Assert.Equal(before, call.ToString());
            Assert.DoesNotContain("NativeIntrinsics", Render(tree));
        }
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void TryGetValueRepairsPrintedIntAfterHoistingAndKeepsTheSuccessCast(bool uninitialized)
    {
        var map = new MemberType(new SimpleType("System.Collections.Generic"), "Dictionary");
        map.TypeArguments.Add(new PrimitiveType("string"));
        map.TypeArguments.Add(new PrimitiveType("object"));
        var call = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
            new PrimitiveExpression("key"), new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value")));
        var branch = new IfElseStatement(call, new ReturnStatement(new IdentifierExpression("value")));
        var tree = Tree(new VariableDeclarationStatement(new PrimitiveType("int"), "value",
                uninitialized ? null : new PrimitiveExpression(0)),
            branch, new ReturnStatement(new PrimitiveExpression(-1)));
        var method = call.GetParent<MethodDeclaration>()!;
        method.ReturnType = new PrimitiveType("int");
        method.Parameters.Add(new ParameterDeclaration { Type = map, Name = "map" });
        method.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "_dictionaryValue1" });

        NullGuardCleaner.Apply(tree);
        CompileFixups.Apply(tree);
        NullGuardCleaner.RepairArgumentSlotShapes(tree, beforeHoisting: true);
        DefiniteAssignment.Apply(tree);
        LocalDeclarationCleaner.Apply(tree);
        LocalNameCollisionRepair.Apply(tree);
        LocalHoistRepair.Apply(tree);
        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);
        CompileFixups.ApplyLateCleanups(tree);
        Assert.IsType<DirectionExpression>(call.Arguments.Last());
        NullGuardCleaner.RepairArgumentSlotShapes(tree);

        var output = Render(tree);
        Assert.Contains("map.TryGetValue(\"key\", out var _dictionaryValue2)", output);
        var block = Assert.IsType<BlockStatement>(branch.TrueStatement);
        Assert.Equal("value = (int)_dictionaryValue2;", block.Statements.First().ToString().Trim());
        Assert.IsType<ReturnStatement>(block.Statements.Last());
        Assert.DoesNotContain("__ref", output);
        NullGuardCleaner.RepairArgumentSlotShapes(tree);
        Assert.Equal(output, Render(tree));
        var gate = CompileGate.Check(new Dictionary<string, string> { ["Lookup.cs"] = output },
            [typeof(Dictionary<,>).Assembly.Location]);
        Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(gate.Note)));
    }

    [Theory]
    [InlineData(typeof(int), typeof(int), "int", false)]
    [InlineData(typeof(Func<string, int>), typeof(Func<string, int>), null, false)]
    [InlineData(typeof(object), typeof(int), "int", true)]
    [InlineData(typeof(object), typeof(object), "int", true)]
    [InlineData(typeof(object), typeof(int), "var", true)]
    public void TryGetValueChecksPrintedAndBoundTypesInConjunction(Type valueType, Type localType,
        string? printed, bool mismatch)
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var dictionary = ts.FindType(typeof(Dictionary<,>).MakeGenericType(typeof(string), valueType));
        var value = ts.FindType(localType);
        var slot = new ILVariableResolveResult(new ICSharpCode.Decompiler.IL.ILVariable(
            ICSharpCode.Decompiler.IL.VariableKind.Local, value));
        AstType type = printed switch
        {
            "var" => new SimpleType("var"),
            null => new TypeSystemAstBuilder().ConvertType(value),
            _ => new PrimitiveType(printed),
        };
        var decl = new VariableDeclarationStatement(type, "value", printed == "var" ? new PrimitiveExpression(0) : null);
        decl.Variables.Single().AddAnnotation(slot);
        var use = new IdentifierExpression("value");
        use.AddAnnotation(slot);
        var receiver = new IdentifierExpression("map");
        receiver.AddAnnotation(new ResolveResult(dictionary));
        var call = new InvocationExpression(new MemberReferenceExpression(receiver, "TryGetValue"),
            new PrimitiveExpression("key"), new DirectionExpression(FieldDirection.Out, use));
        call.AddAnnotation(new InvocationResolveResult(null, dictionary.GetMethods(m => m.Name == "TryGetValue").Single()));
        var tree = Tree(decl, new IfElseStatement(new BinaryOperatorExpression(
            new IdentifierExpression("enabled"), BinaryOperatorType.ConditionalAnd, call), new BlockStatement()));
        var before = Render(tree);

        NullGuardCleaner.RepairArgumentSlotShapes(tree);

        if (!mismatch) Assert.Equal(before, Render(tree));
        else
        {
            Assert.Contains("out var _dictionaryValue1", Render(tree));
            Assert.Contains("value = (int)_dictionaryValue1;", Render(tree));
        }
    }

    [Theory]
    [InlineData(BinaryOperatorType.ConditionalOr)]
    [InlineData(BinaryOperatorType.ConditionalAnd)]
    public void TryGetValueDoesNotDelayAWritePastAConditionRead(BinaryOperatorType op)
    {
        var map = new SimpleType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object"));
        var call = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
            new PrimitiveExpression("key"), new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value")));
        var read = new BinaryOperatorExpression(new IdentifierExpression("value"), BinaryOperatorType.GreaterThan,
            new PrimitiveExpression(0));
        var tree = Tree(new VariableDeclarationStatement(map, "map", new ObjectCreateExpression(map.Clone())),
            new VariableDeclarationStatement(new PrimitiveType("int"), "value"),
            new IfElseStatement(new BinaryOperatorExpression(call, op, read), new BlockStatement()));
        var before = Render(tree);

        NullGuardCleaner.RepairArgumentSlotShapes(tree);

        Assert.Equal(before, Render(tree));
    }

    [Fact]
    public void TryGetValueLocalRequiresSameBindingAndNoOtherUses()
    {
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var dictionary = ts.FindType(typeof(Dictionary<string, object>));
        var method = dictionary.GetMethods(m => m.Name == "TryGetValue").Single();
        ILVariableResolveResult Slot() => new(new ICSharpCode.Decompiler.IL.ILVariable(
            ICSharpCode.Decompiler.IL.VariableKind.Local, ts.FindType(KnownTypeCode.Int32)));
        foreach (var shape in new[] { "standard", "reused", "wrong-slot", "wrong-method", "three", "no-out" })
        {
            var slot = Slot();
            var decl = new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(0));
            decl.Variables.Single().AddAnnotation(slot);
            var receiver = new IdentifierExpression("map");
            receiver.AddAnnotation(new ResolveResult(dictionary));
            var target = new MemberReferenceExpression(receiver, "TryGetValue");
            var use = new IdentifierExpression("value");
            use.AddAnnotation(shape == "wrong-slot" ? Slot() : slot);
            var call = new InvocationExpression(target, new PrimitiveExpression("key"),
                shape == "no-out" ? use : new DirectionExpression(FieldDirection.Out, use));
            if (shape == "three") call.Arguments.Add(new PrimitiveExpression(1));
            call.AddAnnotation(new InvocationResolveResult(null, shape == "wrong-method"
                ? dictionary.GetMethods(m => m.Name == "ContainsKey").Single() : method));
            var tree = Tree(decl, new ExpressionStatement(call));
            if (shape == "reused") call.GetParent<BlockStatement>()!.Add(new ReturnStatement(new IdentifierExpression("value")));
            var before = Render(tree);

            NullGuardCleaner.RepairArgumentSlotShapes(tree);

            if (shape == "standard") Assert.Contains("object value = 0;", Render(tree));
            else Assert.Equal(before, Render(tree));
        }
    }

    [Fact]
    public void TryRemapInaccessibleBindingDoesNotInferObjectFromPointerSetterNamespace()
    {
        using var pe = new ICSharpCode.Decompiler.Metadata.PEFile(typeof(UnityEngine.UnmarshalBindingFixture).Assembly.Location);
        var resolver = new ICSharpCode.Decompiler.Metadata.UniversalAssemblyResolver(
            pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new ICSharpCode.Decompiler.TypeSystem.DecompilerTypeSystem(pe, resolver);
        var td = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(UnityEngine.UnmarshalBindingFixture));
        var setter = td.GetMethods(m => m.Name == "set_mesh_Injected").Single();
        var mr = new MemberReferenceExpression(new IdentifierExpression(nameof(UnityEngine.UnmarshalBindingFixture)), "set_mesh_Injected");
        var inv = new InvocationExpression(mr, new IdentifierExpression("self"), new IdentifierExpression("ptr"));
        var stmt = new ExpressionStatement(inv);

        Assert.False(CompilePatterns.TryRemapInaccessibleBinding(inv, mr, setter, td));
        Assert.Same(inv, stmt.Expression);
    }

    [Fact]
    public void RepairMemberReferences_RewritesObsoleteEnumFieldToCast()
    {
        using var pe = new PEFile(typeof(ObsoleteEnumFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new DecompilerTypeSystem(pe, resolver);
        var td = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ObsoleteEnumFixture));
        var raw = td.GetFields(f => f.Name == "Raw").Single();
        var mr = new MemberReferenceExpression(new IdentifierExpression(nameof(ObsoleteEnumFixture)), "Raw");
        mr.AddAnnotation(new MemberResolveResult(null, raw));
        var stmt = new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("mode"), mr));
        var tree = Tree(stmt);

        PatternBclRepair.RepairMemberReferences([mr], null);

        var output = Render(tree);
        Assert.Contains("ObsoleteEnumFixture)0", output);
        Assert.DoesNotContain("ObsoleteEnumFixture.Raw", output);
    }

    [Fact]
    public void RepairMemberReferences_PreservesOpaquePointerBindingInStandaloneMethod()
    {
        using var pe = new PEFile(typeof(UnityEngine.UnmarshalBindingFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var contents = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(UnityEngine.UnmarshalBindingFixture));
        var setter = contents.GetMethods(method => method.Name == "set_mesh_Injected").Single();
        var target = new MemberReferenceExpression(new IdentifierExpression(contents.Name), setter.Name);
        target.AddAnnotation(new MemberResolveResult(null, setter));
        var invocation = new InvocationExpression(target, new IdentifierExpression("self"), new IdentifierExpression("handle"));
        var method = new MethodDeclaration { Name = "ApplyBinding", Body = new BlockStatement() };
        method.Body.Statements.Add(new ExpressionStatement(invocation));
        var foreignMethod = compilation.FindType(KnownTypeCode.Object).GetMethods(candidate => candidate.Name == "ToString").Single();
        method.AddAnnotation(new MemberResolveResult(null, foreignMethod));

        PatternBclRepair.RepairMemberReferences([target], null);

        Assert.Contains("NativeIntrinsics.CallNative", method.ToString());
        Assert.DoesNotContain("UnmarshalUnityObject", method.ToString());
    }

    private enum ObsoleteEnumFixture
    {
        [Obsolete("do not use", true)]
        Raw = 0,
        Mono = 1,
    }

    private sealed class BindingFixture
    {
        public int Value { get; set; }
        public bool Flag { get; set; }
        public object? Target { get; set; }
        public TargetFixture? TargetFixture { get; set; }
        private static IntPtr get_Value_Injected(IntPtr self) => self;
        private static void set_Value_Injected(IntPtr self, ref int value) { }
        private static void set_Flag_Injected(ref BindingFixture self, bool value) { self.Flag = value; }
        private static void set_Target_Injected(ref BindingFixture self, IntPtr value) { }
        private static void set_TargetFixture_Injected(ref BindingFixture self, IntPtr value) { }
        private void SetValue(ref int value) => Value = value;
    }

    private sealed class TargetFixture
    {
        public IntPtr m_CachedPtr = IntPtr.Zero;
    }

    private class DisposableFixture : IDisposable
    {
        public void Dispose() => Dispose(true);
        protected virtual void Dispose(bool disposing) { }
    }

    private sealed class Widget { }

    private sealed class ErasedPlaceholderFixture
    {
        public Widget Find<T>(bool includeInactive) => new();
        public Widget FindByType<T>(Type type, bool includeInactive) => new();
        public void FindAll(bool includeInactive, List<Widget> results) { }
        public void Genuine(Dictionary<string, object> map) { }
    }

    private static IMethod ResolvedFixtureMethod(string name)
    {
        // Not disposed: the returned method's metadata must outlive the helper.
        var pe = new PEFile(typeof(ErasedPlaceholderFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var ts = new DecompilerTypeSystem(pe, resolver);
        var td = ts.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedPlaceholderFixture));
        return td.GetMethods(m => m.Name == name).Single();
    }

    /// <summary>A class with no metadata behind it, for the receiver type the pattern pass has to look members up on.</summary>
    private sealed class ClassStub(string name, string ns) :
        ICSharpCode.Decompiler.TypeSystem.Implementation.UnknownType(name, ns, 0, false)
    {
        public override ICSharpCode.Decompiler.TypeSystem.TypeKind Kind =>
            ICSharpCode.Decompiler.TypeSystem.TypeKind.Class;
    }

    /// <summary>An enum with no metadata behind it: the fold only reads <see cref="ICSharpCode.Decompiler.TypeSystem.IType.Kind"/>.</summary>
    private sealed class EnumStub(string name) :
        ICSharpCode.Decompiler.TypeSystem.Implementation.UnknownType(name, "Tests", 0, false)
    {
        public override ICSharpCode.Decompiler.TypeSystem.TypeKind Kind =>
            ICSharpCode.Decompiler.TypeSystem.TypeKind.Enum;
    }

    [Theory]
    [InlineData("int", false)]
    [InlineData("long", false)]
    [InlineData("uint", false)]
    public void ReinterpretOfAnUnresolvedValueIsLeftAlone(string target, bool folded)
    {
        // Without a resolved enum type there is nothing to convert; a declared-type guess would fold enum arrays, which
        // do not compile as a cast.
        var tree = Tree(new ExpressionStatement(Invoke("Reinterpret",
            new IdentifierExpression("values"), typeArgument: new PrimitiveType(target))));
        var enumArray = new ComposedType { BaseType = new SimpleType("MyEnum") };
        enumArray.ArraySpecifiers.Add(new ArraySpecifier());
        AddLocal(tree, enumArray, "values");

        ReinterpretFixups.FoldEnums(tree);

        var output = Render(tree);
        Assert.Equal(folded, !output.Contains("Reinterpret<" + target + ">(values)"));
    }

    [Theory]
    [InlineData("int", 0)]
    [InlineData("long", 0L)]
    [InlineData("float", 0f)]
    [InlineData("double", 0d)]
    public void ReinterpretOfALiteralZeroFoldsToTheDefaultOfTheTargetType(string target, object zero)
    {
        // All-zero bits are default(T) for every target: null for a reference, zero for a numeric, an all-zero
        // struct. The zero arrives here after the sanitizer folded an unmodelled register read to a literal.
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", new PrimitiveExpression(zero), typeArgument: new PrimitiveType(target)))));
        AddLocal(tree, new PrimitiveType(target), "value");

        ReinterpretFixups.FoldZeroes(tree);

        var output = Render(tree);
        Assert.Contains($"default({target})", output);
        Assert.DoesNotContain("Reinterpret<", output);
    }

    [Fact]
    public void ReinterpretOfAReferenceZeroFoldsToTheDefaultOfTheTargetType()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", new PrimitiveExpression(0f), typeArgument: new SimpleType("MyRef")))));
        AddLocal(tree, new SimpleType("MyRef"), "value");

        ReinterpretFixups.FoldZeroes(tree);

        var output = Render(tree);
        Assert.Contains("default(MyRef)", output);
        Assert.DoesNotContain("Reinterpret<MyRef>", output);
    }

    [Fact]
    public void ReinterpretOfADefaultArgumentFoldsToTheDefaultOfTheTargetType()
    {
        // The sanitizer rewrites an unmodelled register read inside a cast to `default(int)`; the literal `0`
        // it later becomes (`DefaultValueLiterals` runs after the compile fixups) must not resurrect the
        // reinterpretation, so a default argument folds here too.
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", new DefaultValueExpression(new PrimitiveType("int")), typeArgument: new PrimitiveType("float")))));
        AddLocal(tree, new PrimitiveType("float"), "value");

        ReinterpretFixups.FoldZeroes(tree);

        var output = Render(tree);
        Assert.Contains("default(float)", output);
        Assert.DoesNotContain("Reinterpret<float>", output);
    }

    [Theory]
    [InlineData("int")]
    [InlineData("long")]
    [InlineData("float")]
    public void ReinterpretOfANullLiteralFoldsToTheDefaultOfTheTargetType(string target)
    {
        // A null argument is the all-zero value: default(T) for a primitive
        // place exactly as for a reference or struct target. Only the
        // literal folds; a conditional with a null arm keeps its residue.
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", new NullReferenceExpression(), typeArgument: new PrimitiveType(target)))));
        AddLocal(tree, new PrimitiveType(target), "value");

        ReinterpretFixups.FoldZeroes(tree);

        var output = Render(tree);
        Assert.Contains($"default({target})", output);
        Assert.DoesNotContain("Reinterpret<", output);
    }

    [Fact]
    public void ReinterpretOfAConditionalNullArmIsLeftAlone()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret",
                new ConditionalExpression(new IdentifierExpression("cond"),
                    new NullReferenceExpression(), new IdentifierExpression("other")),
                typeArgument: new PrimitiveType("int")))));
        AddLocal(tree, new PrimitiveType("int"), "value");

        ReinterpretFixups.FoldZeroes(tree);

        Assert.Contains("Reinterpret<int>", Render(tree));
    }

    [Fact]
    public void ReinterpretOfANonZeroLiteralIsLeftAlone()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", new PrimitiveExpression(1), typeArgument: new PrimitiveType("int")))));
        AddLocal(tree, new PrimitiveType("int"), "value");

        ReinterpretFixups.FoldZeroes(tree);

        Assert.Contains("Reinterpret<int>(1)", Render(tree));
    }

    [Fact]
    public void ReinterpretOfANegativeZeroFloatIsLeftAlone()
    {
        // -0f compares equal to 0f but its sign bit is set, so it is not the all-zero value default(T) stands for.
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", new PrimitiveExpression(-0f), typeArgument: new SimpleType("MyRef")))));
        AddLocal(tree, new SimpleType("MyRef"), "value");

        ReinterpretFixups.FoldZeroes(tree);

        Assert.Contains("Reinterpret<MyRef>", Render(tree));
    }

    [Fact]
    public void SanitizerKeepsAReinterpretReceiverVisible()
    {
        // `Reinterpret<T>(Asm("…")).Member`: collapsing the receiver to default(T) reads as a deliberate
        // default local the program never produced, so the member-target shape keeps its provenance.
        var member = new MemberReferenceExpression(
            Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("*(local + 0x90)")),
                typeArgument: new SimpleType("MyRef")), "Member");
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign, member)));
        AddLocal(tree, new PrimitiveType("int"), "value");

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<MyRef>", output);
        Assert.Contains("Asm(", output);
        Assert.Contains(".Member", output);
        Assert.DoesNotContain("default(MyRef)", output);
    }

    [Fact]
    public void SanitizerKeepsUnknownValuesInBranchConditions()
    {
        var rawValue = Invoke("Asm", new PrimitiveExpression("stack[8]"));
        var typedValue = Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("stack[16]")),
            typeArgument: new SimpleType("MyRef"));
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(rawValue, BinaryOperatorType.InEquality, new PrimitiveExpression(0L)),
            new BlockStatement()), new IfElseStatement(
            new BinaryOperatorExpression(typedValue, BinaryOperatorType.InEquality, new NullReferenceExpression()),
            new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Asm(\"stack[8]\") != 0L", output);
        // Equality against null is a bit test: the reinterpretation drops, the unknown stays visible.
        Assert.Contains("NativeIntrinsics.Asm(\"stack[16]\") != 0L", output);
        Assert.DoesNotContain("Reinterpret<MyRef>", output);
    }

    [Fact]
    public void SanitizerKeepsTheSourceOfASpilledComparisonOperand()
    {
        var local = new VariableDeclarationStatement(new PrimitiveType("long"), "slot",
            Invoke("Asm", new PrimitiveExpression("stack[8]")));
        var comparison = new BinaryOperatorExpression(
            Invoke("Reinterpret", new IdentifierExpression("slot"), typeArgument: new SimpleType("MyRef")),
            BinaryOperatorType.InEquality, new NullReferenceExpression());
        var tree = Tree(local, new IfElseStatement(comparison, new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("long slot = NativeIntrinsics.Asm(\"stack[8]\")", output);
        Assert.Contains("slot != 0L", output);
        Assert.DoesNotContain("Reinterpret<MyRef>", output);
    }

    [Fact]
    public void SanitizerDropsReinterpretForEqualityAgainstZeroKeepingInnerCasts()
    {
        // A 32-bit register read reaches the helper as `(long)Reinterpret<nint>((int)Asm("…"))`;
        // dropping the reinterpretation must keep the truncating cast or the predicate changes meaning.
        var inner = new CastExpression(new PrimitiveType("int"),
            Invoke("Asm", new PrimitiveExpression("stack[24]")));
        var typed = Invoke("Reinterpret", inner, typeArgument: new SimpleType("nint"));
        var casted = new CastExpression(new PrimitiveType("long"), typed);
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(casted, BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
            new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("(int)NativeIntrinsics.Asm(\"stack[24]\") != 0L", output);
        Assert.DoesNotContain("Reinterpret", output);
    }

    [Fact]
    public void SanitizerKeepsReinterpretOutsideEqualityAgainstZero()
    {
        // Float-family reinterpretations compare numerically, not by bits (-0.0), and an order
        // comparison against a reinterpreted read is not a bit test: both keep their spelling.
        var floatValue = Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("stack[8]")),
            typeArgument: new PrimitiveType("float"));
        var ordered = Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("stack[16]")),
            typeArgument: new PrimitiveType("int"));
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(floatValue, BinaryOperatorType.InEquality, new NullReferenceExpression()),
            new BlockStatement()), new IfElseStatement(
            new BinaryOperatorExpression(ordered, BinaryOperatorType.LessThan, new PrimitiveExpression(5)),
            new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<float>(NativeIntrinsics.Asm(\"stack[8]\")) != null", output);
        Assert.Contains("Reinterpret<int>(NativeIntrinsics.Asm(\"stack[16]\")) < 5", output);
    }

    [Fact]
    public void SanitizerDropsNestedReinterpretsForEqualityAgainstNull()
    {
        // `Reinterpret<MyRef>(Reinterpret<object>(Asm("…"))) == null` is a bit test at both layers.
        var nested = Invoke("Reinterpret", Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("x")),
            typeArgument: new PrimitiveType("object")), typeArgument: new SimpleType("MyRef"));
        var kept = new BinaryOperatorExpression(
            new MemberReferenceExpression(Invoke("Reinterpret",
                Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("y")),
                    typeArgument: new PrimitiveType("object")), typeArgument: new SimpleType("MyRef")), "Member"),
            BinaryOperatorType.InEquality, new NullReferenceExpression());
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(nested, BinaryOperatorType.Equality, new NullReferenceExpression()),
            new BlockStatement()), new IfElseStatement(kept, new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Asm(\"x\") == 0L", output);
        Assert.Contains("Reinterpret<MyRef>(NativeIntrinsics.Reinterpret<object>(NativeIntrinsics.Asm(\"y\"))).Member != null", output);
    }

    [Fact]
    public void SanitizerDropsCastToReferenceOverReinterpretForEqualityAgainstNull()
    {
        // `(Object)Reinterpret<object>(Asm("…")) == null` (castclass over a reinterpretation):
        // both layers are bit tests against null, so the bare operand against 0L says the same thing.
        var casted = new CastExpression(new SimpleType("MyRef"),
            Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("x")),
                typeArgument: new PrimitiveType("object")));
        var floatCasted = new CastExpression(new PrimitiveType("float"),
            Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("y")),
                typeArgument: new PrimitiveType("object")));
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(casted, BinaryOperatorType.Equality, new NullReferenceExpression()),
            new BlockStatement()), new IfElseStatement(
            new BinaryOperatorExpression(floatCasted, BinaryOperatorType.Equality,
                new DefaultValueExpression(new PrimitiveType("float"))), new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Asm(\"x\") == 0L", output);
        // A float cast layer compares numerically (-0.0), so its spelling stays.
        Assert.Contains("Reinterpret<object>", output);
        Assert.Contains("default(float)", output);
    }

    [Fact]
    public void SanitizerKeepsEqualityWhenTheReinterpretArgumentIsAReferenceCast()
    {
        // `Reinterpret<MyRef>((object)Asm("…")) == null`: the replacement would be the object cast,
        // which does not compare against 0L.
        var typed = Invoke("Reinterpret", new CastExpression(new PrimitiveType("object"),
            Invoke("Asm", new PrimitiveExpression("y"))), typeArgument: new SimpleType("MyRef"));
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(typed, BinaryOperatorType.Equality, new NullReferenceExpression()),
            new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("== null", output);
        Assert.DoesNotContain("== 0L", output);
    }

    [Fact]
    public void RetargetOpaqueCastsKeepsIntegralCastsOfRawLongValues()
    {
        // `(byte)Asm("…")` is a legal conversion from the raw long denoting the same bits;
        // only casts C# cannot prove (here: to a reference type) become reinterpretations.
        ExpressionStatement Assign(Expression value) => new(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign, value));
        var tree = Tree(
            Assign(new CastExpression(new PrimitiveType("byte"),
                Invoke("Asm", new PrimitiveExpression("stack[8]")))),
            Assign(new CastExpression(new SimpleType("MyRef"),
                Invoke("Asm", new PrimitiveExpression("stack[16]")))));

        CastFixups.RetargetOpaqueCasts(tree);

        var output = Render(tree);
        Assert.Contains("(byte)NativeIntrinsics.Asm(\"stack[8]\")", output);
        Assert.Contains("Reinterpret<MyRef>(NativeIntrinsics.Asm(\"stack[16]\"))", output);
    }

    [Fact]
    public void SanitizerDropsIdentityReinterpretOfLongLocal()
    {
        // `Reinterpret<long>(x)` where x already is a long local is a no-op wrapper; dropping it
        // must not fire for values merely reinterpreted from another type (object local here).
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("long"), "slot", new PrimitiveExpression(0L)),
            new VariableDeclarationStatement(new PrimitiveType("long"), "value", new PrimitiveExpression(0L)),
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Invoke("Reinterpret", new IdentifierExpression("slot"), typeArgument: new PrimitiveType("long")))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Invoke("Reinterpret", new IdentifierExpression("obj"), typeArgument: new PrimitiveType("long")))));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("value = slot", output);
        Assert.DoesNotContain("Reinterpret<long>(slot)", output);
        Assert.Contains("Reinterpret<long>(obj)", output);
    }

    [Fact]
    public void SanitizerCastsNativeInterchangeReinterpretInsteadOfDroppingConversion()
    {
        // Reinterpret<long>(handle) over an IntPtr local: same bits, but a
        // consumer taking long cannot accept the bare IntPtr (CS1503), so the
        // wrapper becomes the explicit cast. Mirror form likewise.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("IntPtr"), "handle"),
            new VariableDeclarationStatement(new PrimitiveType("long"), "slot", new PrimitiveExpression(0L)),
            new VariableDeclarationStatement(new PrimitiveType("long"), "value", new PrimitiveExpression(0L)),
            new VariableDeclarationStatement(new SimpleType("IntPtr"), "result"),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Invoke("Reinterpret", new IdentifierExpression("handle"), typeArgument: new PrimitiveType("long")))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"), AssignmentOperatorType.Assign,
                Invoke("Reinterpret", new IdentifierExpression("slot"), typeArgument: new PrimitiveType("nint")))));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("value = (long)handle", output);
        Assert.Contains("result = (nint)slot", output);
        Assert.DoesNotContain("Reinterpret", output);
    }

    [Fact]
    public void BoolLiteralNullableMemberRestoresRawBitsReinterpret()
    {
        // false.HasValue / true.value are raw nullable storage bits folded to a
        // bool literal; the reinterpretation, not a bool conversion, is exact.
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("bool"), "a",
                new MemberReferenceExpression(new PrimitiveExpression(false), "HasValue")),
            new VariableDeclarationStatement(new PrimitiveType("bool"), "b",
                new MemberReferenceExpression(new PrimitiveExpression(true), "value")));

        CompileFixups.RepairBoolLiteralNullableMembers(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<bool?>(false).HasValue", output);
        Assert.Contains("Reinterpret<bool?>(true).value", output);
    }

    [Fact]
    public void OutVarReadBeforeDeclarationSwapsCommutativeOperands()
    {
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(
                new IdentifierExpression("value"),
                BinaryOperatorType.BitwiseAnd,
                new InvocationExpression(new IdentifierExpression("TryGet"),
                    new IdentifierExpression("key"),
                    new DirectionExpression(FieldDirection.Out,
                        new DeclarationExpression
                        {
                            Type = new PrimitiveType("bool"),
                            Designation = new SingleVariableDesignation { Identifier = "value" },
                        }))),
            new BlockStatement()));

        CompileFixups.RepairOutVarUseBeforeDeclaration(tree);

        var output = Render(tree);
        Assert.True(output.IndexOf("out bool value", StringComparison.Ordinal)
            < output.LastIndexOf("& value", StringComparison.Ordinal), output);
    }

    [Fact]
    public void OutVarReadBeforeDeclarationSwapsConditionalAndUnaryOperands()
    {
        // !value && TryGet(key, out var value): the call ran before the read,
        // so it was not short-circuited by it; swapping declares value first.
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(
                new UnaryOperatorExpression(UnaryOperatorType.Not, new IdentifierExpression("value")),
                BinaryOperatorType.ConditionalAnd,
                new InvocationExpression(new IdentifierExpression("TryGet"),
                    new IdentifierExpression("key"),
                    new DirectionExpression(FieldDirection.Out,
                        new DeclarationExpression
                        {
                            Type = new PrimitiveType("bool"),
                            Designation = new SingleVariableDesignation { Identifier = "value" },
                        }))),
            new BlockStatement()));

        CompileFixups.RepairOutVarUseBeforeDeclaration(tree);

        var output = Render(tree);
        Assert.True(output.IndexOf("out bool value", StringComparison.Ordinal)
            < output.IndexOf("!value", StringComparison.Ordinal), output);
    }

    [Fact]
    public void OutVarReadBeforeDeclarationSwapsCastWrappedCall()
    {
        // value & ((bool)TryGet(key, out var value)): cast-wrapped call on
        // the right; the printed shape is use-before-declaration and must
        // swap regardless of node locations.
        var declaration = new DeclarationExpression
        {
            Type = new SimpleType("var"),
            Designation = new SingleVariableDesignation { Identifier = "value" },
        };
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(
                new IdentifierExpression("value"),
                BinaryOperatorType.BitwiseAnd,
                new CastExpression(new PrimitiveType("bool"),
                    new InvocationExpression(new IdentifierExpression("TryGet"),
                        new IdentifierExpression("key"),
                        new DirectionExpression(FieldDirection.Out, declaration)))),
            new BlockStatement()));

        CompileFixups.RepairOutVarUseBeforeDeclaration(tree);

        var output = Render(tree);
        Assert.True(output.IndexOf("out var value", StringComparison.Ordinal)
            < output.LastIndexOf("& value", StringComparison.Ordinal), output);
    }

    [Fact]
    public void OutVarReadBeforeDeclarationSwapsDecompilerOutVarNode()
    {
        // The decompiler spells `out var value` as OutVarDeclarationExpression,
        // not DeclarationExpression; the swap must recognize that node or the
        // printed shape stays use-before-declaration.
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(
                new IdentifierExpression("value"),
                BinaryOperatorType.BitwiseAnd,
                new CastExpression(new PrimitiveType("bool"),
                    new InvocationExpression(new IdentifierExpression("TryGet"),
                        new IdentifierExpression("key"),
                        new OutVarDeclarationExpression(new SimpleType("var"), "value")))),
            new BlockStatement()));

        CompileFixups.RepairOutVarUseBeforeDeclaration(tree);

        var output = Render(tree);
        Assert.True(output.IndexOf("out var value", StringComparison.Ordinal)
            < output.LastIndexOf("& value", StringComparison.Ordinal), output);
    }

    [Fact]
    public void UndeclaredSiblingLocalDeclaredWithVisiblePlaceholder()
    {
        // value5 read as a member receiver beside a declared value2: the
        // declaration was lost. It is declared with the sibling's type and a
        // visible native placeholder, never renamed to the sibling.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "valueAngles2"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"),
                new MemberReferenceExpression(new IdentifierExpression("value5"), "x"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("Vec value5 = ", output);
        Assert.Contains("Reinterpret<Vec>(", output);
        Assert.Contains("Asm(\"value5\")", output);
        Assert.Contains("Use(value5.x);", output);
    }

    [Fact]
    public void UndeclaredSiblingLocalDeclinesWhenSiblingsDisagree()
    {
        // Numbered siblings of different types do not prove the lost type.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value2"),
            new VariableDeclarationStatement(new PrimitiveType("int"), "value3"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("value5"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        Assert.DoesNotContain("value5 =", Render(tree));
    }

    [Fact]
    public void UndeclaredSiblingLocalOutOfScopeReadGetsFreshPlaceholderName()
    {
        // value5 is declared only inside a branch; the read after the branch
        // names no visible variable, and redeclaring value5 at body top
        // would be shadow-illegal against the branch declaration. Only the
        // out-of-scope read moves to a fresh placeholder.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value2"),
            new IfElseStatement(new PrimitiveExpression(true), new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("Vec"), "value5"),
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("Use"), new IdentifierExpression("value5"))),
            }),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("value5"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("Vec value5_lost = ", output);
        Assert.Contains("Asm(\"value5\")", output);
        Assert.Contains("Use(value5_lost);", output);
        Assert.Contains("Use(value5);", output);
    }

    [Fact]
    public void UndeclaredNamedLocalDeclaredWithVisiblePlaceholder()
    {
        // A named capture whose declaration block was inlined away carries
        // no numeric suffix and is declared nowhere in the body: it still
        // earns a placeholder typed by its numbered sibling.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value2"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"),
                new MemberReferenceExpression(new IdentifierExpression("value"), "x"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("Vec value = ", output);
        Assert.Contains("Asm(\"value\")", output);
        Assert.Contains("Use(value.x);", output);
    }

    [Fact]
    public void NumberedForeachVariableReadsRetargetToIterationVariable()
    {
        // The second loop's declaration was uniquified to item3 because the
        // first loop declared item, but its body reads keep the slot's
        // original name, which is out of scope there (CS0103). The read can
        // only mean the iteration variable. A write declines: the iteration
        // variable is read-only.
        static ForeachStatement Loop(string name, params Statement[] body)
        {
            var block = new BlockStatement();
            foreach (var statement in body) block.Statements.Add(statement);
            return new ForeachStatement
            {
                VariableType = new SimpleType("Widget"),
                VariableDesignation = new SingleVariableDesignation { Identifier = name },
                InExpression = new IdentifierExpression("widgets"),
                EmbeddedStatement = block,
            };
        }
        static ExpressionStatement Use(string name) => new(new InvocationExpression(
            new IdentifierExpression("Use"), new IdentifierExpression(name)));

        var tree = Tree(
            Loop("item", Use("item")),
            Loop("item3",
                Use("item"),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("item"), new IdentifierExpression("other")))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("foreach (Widget item in widgets)", output);
        Assert.Contains("foreach (Widget item3 in widgets)", output);
        Assert.Contains("Use(item3);", output);
        Assert.Contains("item = other;", output);
        Assert.DoesNotContain("Asm(", output);
    }

    [Fact]
    public void SiblingLocalLambdaParameterIsNotRedeclared()
    {
        // value2 is a lambda parameter: its reads are declared, and a
        // placeholder at body top would collide with the parameter.
        var lambda = new LambdaExpression
        {
            Body = new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("value2"))),
        };
        lambda.Parameters.Add(new ParameterDeclaration { Type = new SimpleType("Vec"), Name = "value2" });
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value3"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Register"), lambda)));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Asm(\"value2\")", output);
        Assert.Contains("Use(value2);", output);
    }

    [Fact]
    public void SiblingLocalPatternAndDeconstructionDesignationsAreNotRedeclared()
    {
        // value2/value3 are declared by tuple deconstruction; their reads
        // must not mint placeholders that shadow-collide with them.
        var deconstruction = new DeclarationExpression
        {
            Type = new SimpleType("var"),
            Designation = new ParenthesizedVariableDesignation
            {
                VariableDesignations =
                {
                    new SingleVariableDesignation { Identifier = "value2" },
                    new SingleVariableDesignation { Identifier = "value3" },
                },
            },
        };
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value4"),
            new ExpressionStatement(new AssignmentExpression(deconstruction,
                new IdentifierExpression("pair"))),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"),
                new IdentifierExpression("value2"),
                new IdentifierExpression("value3"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Asm(", output);
    }

    [Fact]
    public void SiblingLocalForInitializerScopesToLoopOnly()
    {
        // value2 declared in the for initializer declares reads inside the
        // loop; the read after the loop is lost and moves to a fresh name
        // instead of colliding with the initializer declaration.
        var loop = new ForStatement
        {
            Condition = new PrimitiveExpression(true),
            EmbeddedStatement = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("Use"), new IdentifierExpression("value2"))),
            },
        };
        loop.Initializers.Add(new VariableDeclarationStatement(new SimpleType("Vec"), "value2"));
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value3"),
            loop,
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("value2"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("Vec value2_lost = ", output);
        Assert.Contains("Use(value2_lost);", output);
        Assert.Contains("Use(value2);", output);
    }

    [Fact]
    public void SiblingLocalOutVariableReadOutsideScopeGetsFreshName()
    {
        // value2 is declared by an out variable inside a branch; the read
        // after the branch is lost, but a same-named placeholder at body
        // top would make the out declaration shadow-illegal.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value3"),
            new IfElseStatement(new PrimitiveExpression(true), new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("TryGet"),
                    new DirectionExpression(FieldDirection.Out, new DeclarationExpression
                    {
                        Type = new SimpleType("Vec"),
                        Designation = new SingleVariableDesignation { Identifier = "value2" },
                    }))),
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("Use"), new IdentifierExpression("value2"))),
            }),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("value2"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("out Vec value2", output);
        Assert.Contains("Vec value2_lost = ", output);
        Assert.Contains("Use(value2_lost);", output);
    }

    [Fact]
    public void SiblingLocalDecompilerOutVariableIsNotRedeclared()
    {
        // The decompiler spells `out Vec value2` as
        // OutVarDeclarationExpression, not a designation. Its reads are
        // declared; minting a same-named placeholder at body top collides
        // with the out declaration itself.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value3"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("TryGet"),
                new OutVarDeclarationExpression(new SimpleType("Vec"), "value2"))),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"),
                new MemberReferenceExpression(new IdentifierExpression("value2"), "x"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("out Vec value2", output);
        Assert.DoesNotContain("value2 =", output);
        Assert.DoesNotContain("_lost", output);
    }

    [Fact]
    public void SiblingLocalDecompilerOutVariableReadOutsideScopeGetsFreshName()
    {
        // Same node form inside a branch: the read after the branch is
        // lost, but a same-named placeholder at body top would make the
        // out declaration shadow-illegal, so only that read moves.
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Vec"), "value3"),
            new IfElseStatement(new PrimitiveExpression(true), new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("TryGet"),
                    new OutVarDeclarationExpression(new SimpleType("Vec"), "value2"))),
                new ExpressionStatement(new InvocationExpression(
                    new IdentifierExpression("Use"), new IdentifierExpression("value2"))),
            }),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("value2"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.Contains("out Vec value2", output);
        Assert.Contains("Vec value2_lost = ", output);
        Assert.Contains("Use(value2_lost);", output);
    }

    [Fact]
    public void SiblingLocalDeclinesWhenObjectSiblingServesMemberRead()
    {
        // Siblings agree on object, but the lost read accesses a member
        // object does not declare: the placeholder would only trade one
        // error for a cascade, so the read stays visible.
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "value2"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"),
                new MemberReferenceExpression(new IdentifierExpression("value5"), "width"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        Assert.DoesNotContain("value5 =", Render(tree));
    }

    [Fact]
    public void SiblingLocalExactOutContextOverridesSiblingType()
    {
        // The lost local is the out argument of a lookup on a printed
        // string-keyed object-valued map: the exact parameter type is
        // object, so a string placeholder from the numbered sibling would
        // not bind at the argument. The placeholder takes the exact type.
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var mapType = new SimpleType("Dictionary")
        {
            TypeArguments = { new PrimitiveType("string"), new PrimitiveType("object") },
        };
        var tree = Tree(
            new VariableDeclarationStatement(mapType, "map"),
            new VariableDeclarationStatement(new PrimitiveType("string"), "value"),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
                new PrimitiveExpression("key"),
                new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value2")))),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("value2"), "ToString"))));
        tree.Members.InsertBefore(tree.Members.First(), new UsingDeclaration("System.Collections.Generic"));

        CompileFixups.RepairUndeclaredSiblingLocals(tree, compilation);

        var output = Render(tree);
        Assert.Contains("object value2 = ", output);
        Assert.Contains("Reinterpret<object>(", output);
        Assert.DoesNotContain("string value2", output);
    }

    [Fact]
    public void SiblingLocalUnboundGenericSiblingTypeIsNotSpelled()
    {
        // The numbered sibling is a var whose inferred type mentions a type
        // parameter this body does not bind (an erased generic
        // instantiation). Spelling it on the placeholder would not bind;
        // the exact out context proves the placeholder type instead.
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sequenceDef = compilation.FindType(
            new FullTypeName("System.Collections.Generic.IEnumerable`1")).GetDefinition()!;
        var erased = new ParameterizedType(sequenceDef, [sequenceDef.TypeParameters[0]]);
        var siblingInitializer = new IdentifierExpression("source");
        siblingInitializer.AddAnnotation(new ResolveResult(erased));
        var mapType = new SimpleType("Dictionary")
        {
            TypeArguments = { new PrimitiveType("string"), new PrimitiveType("object") },
        };
        var tree = Tree(
            new VariableDeclarationStatement(mapType, "map"),
            new VariableDeclarationStatement(new SimpleType("var"), "value", siblingInitializer),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
                new PrimitiveExpression("key"),
                new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value2")))),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("value2"), "ToString"))));
        tree.Members.InsertBefore(tree.Members.First(), new UsingDeclaration("System.Collections.Generic"));

        CompileFixups.RepairUndeclaredSiblingLocals(tree, compilation);

        var output = Render(tree);
        Assert.Contains("object value2 = ", output);
        Assert.DoesNotContain("IEnumerable<T>", output);
    }

    [Fact]
    public void SiblingLocalUnboundGenericSiblingWithoutContextDeclines()
    {
        // Same erased sibling type, but no bound context proves the lost
        // local's type: no placeholder is minted rather than spelling a
        // type parameter that is not in scope.
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sequenceDef = compilation.FindType(
            new FullTypeName("System.Collections.Generic.IEnumerable`1")).GetDefinition()!;
        var erased = new ParameterizedType(sequenceDef, [sequenceDef.TypeParameters[0]]);
        var siblingInitializer = new IdentifierExpression("source");
        siblingInitializer.AddAnnotation(new ResolveResult(erased));
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("var"), "value", siblingInitializer),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"),
                new MemberReferenceExpression(new IdentifierExpression("value5"), "Count"))));

        CompileFixups.RepairUndeclaredSiblingLocals(tree, compilation);

        Assert.DoesNotContain("value5 =", Render(tree));
    }

    [Fact]
    public void MintedPlaceholderLocalRetypesToExactOutContext()
    {
        // The placeholder was already minted with the sibling type before
        // the exact out context was provable; it retypes to the printed
        // receiver's parameter type when its other uses allow it.
        using var pe = new PEFile(typeof(CompilePatternTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var mapType = new SimpleType("Dictionary")
        {
            TypeArguments = { new PrimitiveType("string"), new PrimitiveType("object") },
        };
        var tree = Tree(
            new VariableDeclarationStatement(mapType, "map"),
            new VariableDeclarationStatement(new PrimitiveType("string"), "value2",
                NativeIntrinsicsAst.Reinterpret(new PrimitiveType("string"),
                    new InvocationExpression(NativeIntrinsicsAst.Member("Asm"),
                        new PrimitiveExpression("value2")))),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("map"), "TryGetValue"),
                new PrimitiveExpression("key"),
                new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value2")))),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("value2"), "ToString"))));
        tree.Members.InsertBefore(tree.Members.First(), new UsingDeclaration("System.Collections.Generic"));

        CompileFixups.RetypePlaceholderLocalsForExactContexts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("object value2 = ", output);
        Assert.Contains("Reinterpret<object>(", output);
        Assert.DoesNotContain("string value2", output);
    }

    [Fact]
    public void ByRefTypeOfRewritesToMakeByRefType()
    {
        var tree = Tree(new ExpressionStatement(new InvocationExpression(
            new IdentifierExpression("Load"),
            new TypeOfExpression(new ComposedType
            {
                BaseType = new SimpleType("Widget"),
                HasRefSpecifier = true,
            }))));

        CompileFixups.RewriteByRefTypeOf(tree);

        var output = Render(tree);
        Assert.Contains("typeof(Widget).MakeByRefType()", output);
        Assert.DoesNotContain("typeof(ref", output);
    }

    [Fact]
    public void CrossTypeCoroutineAllocationCollapsesToFactoryCall()
    {
        // Direct allocation of another type's hidden state machine, primed
        // at the initial state with its this store, is the inlined factory.
        var machine = new MemberType(new SimpleType("Outer"), "_Run_d__1");
        var tree = Tree(
            new VariableDeclarationStatement(machine.Clone(), "obj",
                new CastExpression(machine.Clone(), new InvocationExpression(
                    new MemberReferenceExpression(
                        new TypeReferenceExpression(new SimpleType("RuntimeHelpers")),
                        "GetUninitializedObject"),
                    new TypeOfExpression(machine.Clone())))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("obj"), "__1__state"),
                new PrimitiveExpression(0))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("obj"), "__4__this"),
                new IdentifierExpression("owner"))),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("owner"), "Start"),
                new IdentifierExpression("obj"))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("owner.Start(owner.Run());", output);
        Assert.DoesNotContain("_Run_d__1", output);
    }

    [Fact]
    public void CrossTypeCoroutineAllocationWithCapturedParameterStaysVisible()
    {
        // A captured-parameter store proves the factory takes arguments
        // whose order this tree cannot see; collapsing would invent them.
        var machine = new MemberType(new SimpleType("Outer"), "_Run_d__1");
        var tree = Tree(
            new VariableDeclarationStatement(machine.Clone(), "obj",
                new CastExpression(machine.Clone(), new InvocationExpression(
                    new MemberReferenceExpression(
                        new TypeReferenceExpression(new SimpleType("RuntimeHelpers")),
                        "GetUninitializedObject"),
                    new TypeOfExpression(machine.Clone())))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("obj"), "__1__state"),
                new PrimitiveExpression(0))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("obj"), "__4__this"),
                new IdentifierExpression("owner"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("obj"), "count"),
                new PrimitiveExpression(3))),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("owner"), "Start"),
                new IdentifierExpression("obj"))));

        CompileFixups.ApplyLateCleanups(tree);

        Assert.Contains("_Run_d__1", Render(tree));
    }

    [Fact]
    public void SanitizerKeepsGlobalAsmOperandsVisibleInPredicates()
    {
        // An unresolved global read stays visible in its predicate; only the bit-test
        // reinterpretation wrapper drops, never the native provenance itself.
        var globalValue = Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("global_123")),
            typeArgument: new SimpleType("MyRef"));
        var tree = Tree(new IfElseStatement(
            new BinaryOperatorExpression(globalValue, BinaryOperatorType.InEquality, new NullReferenceExpression()),
            new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Asm(\"global_123\") != 0L", output);
        Assert.DoesNotContain("default(MyRef)", output);
    }

    [Fact]
    public void SanitizerKeepsAReinterpretInValuePositionVisible()
    {
        // An unresolved reinterpretation in value position keeps its Asm source instead of
        // turning into default(MyRef), which the program never produced.
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign,
            Invoke("Reinterpret", Invoke("Asm", new PrimitiveExpression("*(local + 0x90)")),
                typeArgument: new SimpleType("MyRef")))));
        AddLocal(tree, new SimpleType("MyRef"), "value");

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<MyRef>(NativeIntrinsics.Asm(\"*(local + 0x90)\"))", output);
        Assert.DoesNotContain("Reinterpret<MyRef>(default", output);
    }

    [Fact]
    public void SanitizerKeepsNativeStatementsAndSpilledReinterpretsVisible()
    {
        // Stmt statements stay in place, integral casts of Asm stay legal casts, and a spilled
        // Asm local keeps its declaration and its Reinterpret read instead of collapsing to default.
        var tree = Tree(
            new ExpressionStatement(Invoke("Stmt", new PrimitiveExpression("mov byte ptr [rdx], 0"))),
            new VariableDeclarationStatement(new PrimitiveType("long"), "slot",
                Invoke("Asm", new PrimitiveExpression("stack[8]"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Invoke("Reinterpret", new IdentifierExpression("slot"), typeArgument: new SimpleType("MyRef")))));
        AddLocal(tree, new SimpleType("MyRef"), "value");

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Stmt(\"mov byte ptr [rdx], 0\")", output);
        Assert.Contains("long slot = NativeIntrinsics.Asm(\"stack[8]\")", output);
        Assert.Contains("value = NativeIntrinsics.Reinterpret<MyRef>(slot);", output);
    }

    [Fact]
    public void SanitizerRewritesACastReceiverAsAReinterpret()
    {
        // `(MyRef)Asm("…")` cannot be a receiver -- a long does not cast to a managed type -- so the
        // member-target cast becomes the reinterpretation spelling instead of default(MyRef).
        var member = new MemberReferenceExpression(
            new CastExpression(new SimpleType("MyRef"), Invoke("Asm", new PrimitiveExpression("*(local + 0x90)"))), "Member");
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), AssignmentOperatorType.Assign, member)));
        AddLocal(tree, new PrimitiveType("int"), "value");

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<MyRef>", output);
        Assert.Contains("Asm(", output);
        Assert.DoesNotContain("default(MyRef)", output);
    }

    private static CastExpression PointerCast(AstType baseType, string asmText) =>
        new(new ComposedType { BaseType = baseType, PointerRank = 1 },
            Invoke("Asm", new PrimitiveExpression(asmText)));

    [Fact]
    public void SanitizerKeepsPointerDirectionWritesAimedAtOriginalStorage()
    {
        var call = new InvocationExpression(new IdentifierExpression("ComputeValue"),
            new DirectionExpression(FieldDirection.Ref,
                new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                    PointerCast(new SimpleType("Widget"), "ptr"))));
        var tree = Tree(new ExpressionStatement(call));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("ComputeValue(ref Il2CppStudio.Native.NativeIntrinsics.AsRef<Widget>(NativeIntrinsics.Asm(\"ptr\")))", output);
        Assert.DoesNotContain("_outSlot", output);
        Assert.DoesNotContain("default(Widget)", output);
    }

    [Fact]
    public void SanitizerKeepsDereferenceStoresAndTheirRightSides()
    {
        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                    PointerCast(new PrimitiveType("int"), "ptr")),
                new InvocationExpression(new IdentifierExpression("ComputeValue")))),
            new ExpressionStatement(new AssignmentExpression(
                new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                    PointerCast(new PrimitiveType("int"), "other")),
                new PrimitiveExpression(5))),
            new ExpressionStatement(new AssignmentExpression(
                new PointerReferenceExpression(PointerCast(new SimpleType("Widget"), "widgetPtr"), "Value"),
                new PrimitiveExpression(7))));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("AsRef<int>(NativeIntrinsics.Asm(\"ptr\")) = ComputeValue();", output);
        Assert.Contains("AsRef<int>(NativeIntrinsics.Asm(\"other\")) = 5;", output);
        Assert.Contains("AsRef<Widget>(NativeIntrinsics.Asm(\"widgetPtr\")).Value = 7;", output);
        Assert.DoesNotContain("_ptrSlot", output);
    }

    [Fact]
    public void SanitizerKeepsDereferenceReadVisibleInsteadOfDefault()
    {
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"),
            new UnaryOperatorExpression(UnaryOperatorType.Dereference,
                PointerCast(new SimpleType("Widget"), "ptr")))));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("value = Il2CppStudio.Native.NativeIntrinsics.Reinterpret<Widget>(NativeIntrinsics.Asm(\"ptr\"));", output);
        Assert.DoesNotContain("default(Widget)", output);
    }

    [Fact]
    public void SanitizerDoesNotAssumeIdentifierIsIntegralForEquality()
    {
        var comparison = new BinaryOperatorExpression(
            Invoke("Reinterpret", new IdentifierExpression("text"), typeArgument: new SimpleType("Widget")),
            BinaryOperatorType.Equality, new NullReferenceExpression());
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("string"), "text",
                new PrimitiveExpression("hi")),
            new IfElseStatement(comparison, new BlockStatement()));

        NativeEscapeSanitizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Widget>(text) == null", output);
        Assert.DoesNotContain("text == 0L", output);
    }

    [Fact]
    public void RepairRefReturns_KeepsLocalVisibleInsteadOfFabricatingStorage()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "value",
                new PrimitiveExpression(5)),
            new ReturnStatement(new DirectionExpression(FieldDirection.Ref,
                new IdentifierExpression("value"))));

        CompilePatterns.Apply(tree, default, null);

        var output = Render(tree);
        Assert.Contains("return ref Il2CppStudio.Native.NativeIntrinsics.AsRef<int>(value);", output);
        Assert.DoesNotContain("new int[1][0]", output);
    }

    private static ComposedType ByteArrayType()
    {
        var t = new ComposedType { BaseType = new SimpleType("byte") };
        t.ArraySpecifiers.Add(new ArraySpecifier(1));
        return t;
    }

    private static InvocationExpression HashCoreCall()
    {
        var call = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"));
        call.Arguments.Add(new PrimitiveExpression("inaccessible:HMAC.HashCore"));
        call.Arguments.Add(new PrimitiveExpression(0L));
        call.Arguments.Add(new PrimitiveExpression(0L));
        return call;
    }

    private static SyntaxTree HashTree(bool twoStage, bool withByteArrayParam)
    {
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"), new IdentifierExpression("key"))));
        body.Statements.Add(new ExpressionStatement(HashCoreCall()));
        body.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result",
            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("hash"), "CaptureHashCodeAndReinitialize"))));
        if (twoStage)
        {
            body.Statements.Add(new ExpressionStatement(HashCoreCall()));
            body.Statements.Add(new VariableDeclarationStatement(
                ByteArrayType(), "result2",
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("hash"), "CaptureHashCodeAndReinitialize"))));
        }
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = ByteArrayType(),
            Body = body,
        };
        if (withByteArrayParam)
            method.Parameters.Add(new ParameterDeclaration { Type = ByteArrayType(), Name = "data" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    [Fact]
    public void InlinedHashCoreBecomesComputeHash()
    {
        // The inlined ComputeHash shape: an inaccessible HashCore intrinsic whose data argument was
        // lost, then CaptureHashCodeAndReinitialize on the algorithm local. The method's single
        // byte[] parameter is the data.
        var tree = HashTree(twoStage: false, withByteArrayParam: true);

        CompilePatterns.Apply(tree, default, null);
        var once = Render(tree);
        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("hash.ComputeHash(data)", once);
        Assert.DoesNotContain("HashCore", once);
        Assert.DoesNotContain("CaptureHashCodeAndReinitialize", once);
        Assert.Equal(once, Render(tree));
    }

    [Fact]
    public void DirectHashCoreBecomesComputeHash()
    {
        // The remapped form an earlier repair produces: a direct ((HMAC)h).HashCore(data, 0, len)
        // call whose data argument survived. The pair still collapses to ComputeHash(data), and
        // the recorded declaring type "HMAC" matches the derived HMACSHA256 local.
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"), new IdentifierExpression("key"))));
        var direct = new InvocationExpression(new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(new SimpleType("HMAC"), new IdentifierExpression("hash"))), "HashCore"));
        direct.Arguments.Add(new IdentifierExpression("data"));
        direct.Arguments.Add(new PrimitiveExpression(0));
        direct.Arguments.Add(new MemberReferenceExpression(new IdentifierExpression("data"), "Length"));
        body.Statements.Add(new ExpressionStatement(direct));
        body.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result",
            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("hash"), "CaptureHashCodeAndReinitialize"))));
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration { Name = "Run", ReturnType = ByteArrayType(), Body = body };
        method.Parameters.Add(new ParameterDeclaration { Type = ByteArrayType(), Name = "data" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompilePatterns.Apply(tree, default, null);

        var output = Render(tree);
        Assert.Contains("hash.ComputeHash(data)", output);
        Assert.DoesNotContain("HashCore", output);
        Assert.DoesNotContain("CaptureHashCodeAndReinitialize", output);
    }

    private static InvocationExpression InaccessibleCaptureCall(bool wrapped)
    {
        var call = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"));
        call.Arguments.Add(new PrimitiveExpression("inaccessible:HashAlgorithm.CaptureHashCodeAndReinitialize"));
        call.Arguments.Add(new PrimitiveExpression(0L));
        call.Arguments.Add(new PrimitiveExpression(0L));
        if (!wrapped) return call;
        var reference = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        reference.TypeArguments.Add(ByteArrayType());
        return new InvocationExpression(reference, call);
    }

    [Fact]
    public void InaccessibleCaptureBecomesComputeHash()
    {
        // The shape current exports actually produce: the capture itself was rewritten to the
        // inaccessible-intrinsic form and wrapped in Reinterpret<byte[]> because it is used as
        // a value, so its receiver identifier is gone. The single HMACSHA256 local in the
        // method is the receiver; the pair still collapses to ComputeHash(data).
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"), new IdentifierExpression("key"))));
        body.Statements.Add(new ExpressionStatement(HashCoreCall()));
        body.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result", InaccessibleCaptureCall(wrapped: true)));
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration { Name = "Run", ReturnType = ByteArrayType(), Body = body };
        method.Parameters.Add(new ParameterDeclaration { Type = ByteArrayType(), Name = "data" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompilePatterns.Apply(tree, default, null);
        var once = Render(tree);
        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("hash.ComputeHash(data)", once);
        Assert.DoesNotContain("HashCore", once);
        Assert.DoesNotContain("CaptureHashCodeAndReinitialize", once);
        Assert.Equal(once, Render(tree));
    }

    [Fact]
    public void InaccessibleCaptureWithAliasedAlgorithmLocalBecomesComputeHash()
    {
        // The real inlined shape declares the algorithm twice: the constructed local plus a
        // same-typed alias initialized from it, and the capture receiver was read from the
        // alias. The alias initializer identifies the constructed instance.
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"), new IdentifierExpression("key"))));
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "alias",
            new IdentifierExpression("hash")));
        body.Statements.Add(new ExpressionStatement(HashCoreCall()));
        body.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result", InaccessibleCaptureCall(wrapped: true)));
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration { Name = "Run", ReturnType = ByteArrayType(), Body = body };
        method.Parameters.Add(new ParameterDeclaration { Type = ByteArrayType(), Name = "data" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompilePatterns.Apply(tree, default, null);

        var output = Render(tree);
        Assert.Contains("hash.ComputeHash(data)", output);
        Assert.DoesNotContain("HashCore", output);
        Assert.DoesNotContain("CaptureHashCodeAndReinitialize", output);
    }

    [Fact]
    public void InaccessibleCaptureWithTwoAlgorithmLocalsIsLeftAlone()
    {
        // The intrinsic capture lost its receiver; with two locals matching the recorded
        // algorithm type the receiver is ambiguous, so the pair must stay untouched.
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"), new IdentifierExpression("key"))));
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "other",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"), new IdentifierExpression("key"))));
        body.Statements.Add(new ExpressionStatement(HashCoreCall()));
        body.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result", InaccessibleCaptureCall(wrapped: true)));
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration { Name = "Run", ReturnType = ByteArrayType(), Body = body };
        method.Parameters.Add(new ParameterDeclaration { Type = ByteArrayType(), Name = "data" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompilePatterns.Apply(tree, default, null);

        var output = Render(tree);
        Assert.Contains("HashCore", output);
        Assert.DoesNotContain("ComputeHash", output);
    }

    [Fact]
    public void MultiStageHashCoreIsLeftAlone()
    {
        // Two HashCore/capture pairs are a manual multi-stage construction (hand-rolled HMAC),
        // not one ComputeHash: the repair must not fire.
        var tree = HashTree(twoStage: true, withByteArrayParam: true);

        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("HashCore", Render(tree));
        Assert.Contains("CaptureHashCodeAndReinitialize", Render(tree));
    }

    [Fact]
    public void InaccessibleCaptureInNestedElseBlockBecomesComputeHash()
    {
        // Real shape: the data local is declared before an outer conditional, the
        // HashCore sits as the first statement of a nested else block, and the null
        // check on the data local is the condition crossed to reach it. The method
        // has no byte[] parameter, so the data argument is recovered from the byte[]
        // declaration reached by climbing index-0 edges: adjacency across block
        // entry is the witness, and the crossed null check corroborates it.
        var elseBody = new BlockStatement();
        elseBody.Statements.Add(new ExpressionStatement(HashCoreCall()));
        elseBody.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result", InaccessibleCaptureCall(wrapped: true)));
        var inner = new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("payload"), BinaryOperatorType.Equality, new NullReferenceExpression()),
            new BlockStatement { new ThrowStatement(new ObjectCreateExpression(new SimpleType("ArgumentNullException"))) })
        {
            FalseStatement = elseBody,
        };
        var outerBody = new BlockStatement();
        outerBody.Statements.Add(inner);
        var outer = new IfElseStatement(
            new UnaryOperatorExpression(UnaryOperatorType.Not,
                new MemberReferenceExpression(new IdentifierExpression("hash"), "_disposed")),
            outerBody);
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(ByteArrayType(), "bytes",
            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Encoding"), "GetBytes"))));
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"))));
        body.Statements.Add(new VariableDeclarationStatement(ByteArrayType(), "payload",
            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Encoding"), "GetBytes"))));
        body.Statements.Add(outer);
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration { Name = "Run", ReturnType = ByteArrayType(), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompilePatterns.Apply(tree, default, null);
        var once = Render(tree);
        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("hash.ComputeHash(payload)", once);
        Assert.DoesNotContain("HashCore", once);
        Assert.DoesNotContain("CaptureHashCodeAndReinitialize", once);
        Assert.Equal(once, Render(tree));
    }

    [Fact]
    public void InaccessibleCaptureInNestedElseBlockWithoutCrossedWitnessIsLeftAlone()
    {
        // Same nesting, but no condition on the climb path names the byte[] local:
        // the crossed-boundary candidate has no witness, so the pair stays untouched
        // rather than guessing which byte[] local was hashed.
        var elseBody = new BlockStatement();
        elseBody.Statements.Add(new ExpressionStatement(HashCoreCall()));
        elseBody.Statements.Add(new VariableDeclarationStatement(
            ByteArrayType(), "result", InaccessibleCaptureCall(wrapped: true)));
        var inner = new IfElseStatement(
            new BinaryOperatorExpression(new IdentifierExpression("flag"), BinaryOperatorType.Equality, new PrimitiveExpression(true)),
            new BlockStatement { new ThrowStatement(new ObjectCreateExpression(new SimpleType("ArgumentNullException"))) })
        {
            FalseStatement = elseBody,
        };
        var outerBody = new BlockStatement();
        outerBody.Statements.Add(inner);
        var outer = new IfElseStatement(
            new UnaryOperatorExpression(UnaryOperatorType.Not,
                new MemberReferenceExpression(new IdentifierExpression("hash"), "_disposed")),
            outerBody);
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("HMACSHA256"), "hash",
            new ObjectCreateExpression(new SimpleType("HMACSHA256"))));
        body.Statements.Add(new VariableDeclarationStatement(ByteArrayType(), "payload",
            new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Encoding"), "GetBytes"))));
        body.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("bool"), "flag", new PrimitiveExpression(true)));
        body.Statements.Add(outer);
        body.Statements.Add(new ReturnStatement(new IdentifierExpression("result")));
        var method = new MethodDeclaration { Name = "Run", ReturnType = ByteArrayType(), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompilePatterns.Apply(tree, default, null);

        var output = Render(tree);
        Assert.Contains("HashCore", output);
        Assert.DoesNotContain("ComputeHash", output);
    }

    [Fact]
    public void HashCoreWithoutByteArrayParameterIsLeftAlone()
    {
        // Without a byte[] parameter to infer the lost data argument from, the pair stays as-is
        // rather than guessing an argument.
        var tree = HashTree(twoStage: false, withByteArrayParam: false);

        CompilePatterns.Apply(tree, default, null);

        Assert.Contains("HashCore", Render(tree));
        Assert.Contains("CaptureHashCodeAndReinitialize", Render(tree));
    }

    private static void AddLocal(SyntaxTree tree, AstType type, string name)
    {
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.Body!.Statements.InsertAfter(method.Body.Statements.FirstOrDefault(),
            new VariableDeclarationStatement(type, name, new DefaultValueExpression(type.Clone())));
    }

    [Fact]
    public void BareLambdaStatementIsRemoved()
    {
        // A lifted delegate argument whose call was inlined away reaches the tree
        // as a bare lambda statement; a lambda is not a valid statement (CS0201),
        // so the orphan is dropped and its neighbours survive.
        var lambda = new LambdaExpression();
        lambda.Parameters.Add(new ParameterDeclaration { Type = new SimpleType("HandlerArg"), Name = "p" });
        lambda.Body = new BlockStatement(
            new ExpressionStatement(new MemberReferenceExpression(new IdentifierExpression("Console"), "WriteLine")));
        var tree = Tree(
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Before"))),
            new ExpressionStatement(lambda),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("After"))));

        CompilePatterns.Apply(tree, default, null);
        var rendered = Render(tree);

        Assert.Contains("Before()", rendered);
        Assert.Contains("After()", rendered);
        Assert.DoesNotContain("=>", rendered);
    }

    private static InvocationExpression Invoke(string name, Expression argument, AstType? typeArgument = null)
    {
        var target = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), name);
        if (typeArgument is not null) target.TypeArguments.Add(typeArgument);
        var call = new InvocationExpression(target);
        call.Arguments.Add(argument);
        return call;
    }

    [Fact]
    public void FieldOffsetMembersRestoreExplicitStructLayout()
    {
        // [FieldOffset] is only legal on an explicit-layout type; when the
        // layout attribute was lost the union offsets prove it, so it is
        // restored instead of emitting CS0636.
        var field = new FieldDeclaration { ReturnType = new PrimitiveType("int") };
        field.Variables.Add(new VariableInitializer("key"));
        var offset = new ICSharpCode.Decompiler.CSharp.Syntax.Attribute
        {
            Type = new SimpleType("FieldOffset"),
        };
        offset.Arguments.Add(new PrimitiveExpression(0));
        field.Attributes.Add(new AttributeSection(offset));
        var type = new TypeDeclaration { Name = "Union", ClassType = ClassType.Struct };
        type.Members.Add(field);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.RemoveUnbindableStructLayoutAttributes(tree, null);

        var output = Render(tree);
        Assert.Contains("StructLayout(System.Runtime.InteropServices.LayoutKind.Explicit)", output);
        Assert.Contains("[FieldOffset(0)]", output);
    }

    [Fact]
    public void SetterValueParameterIsNotRedeclaredAsLostLocal()
    {
        var setterBody = new BlockStatement
        {
            new ExpressionStatement(new AssignmentExpression(
                new IndexerExpression(new IdentifierExpression("items"), new IdentifierExpression("index")),
                new IdentifierExpression("value"))),
        };
        var indexer = new IndexerDeclaration
        {
            ReturnType = new SimpleType("Widget"),
            Getter = new Accessor { Body = new BlockStatement() },
            Setter = new Accessor { Body = setterBody },
        };
        indexer.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "index" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(indexer);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.RepairUndeclaredSiblingLocals(tree);

        var output = Render(tree);
        Assert.DoesNotContain("value_lost", output);
        Assert.DoesNotContain("Widget value =", output);
        Assert.Contains("items[index] = value;", output);
    }

    [Fact]
    public void RefReadonlyReloadDropsAndRefBindingBecomesReadonly()
    {
        static VariableDeclarationStatement RefLocal(string name, bool readOnly, string target) =>
            new(new ComposedType
            {
                BaseType = new SimpleType("Widget"),
                HasRefSpecifier = true,
                HasReadOnlySpecifier = readOnly,
            }, name,
                new DirectionExpression(FieldDirection.Ref, new IdentifierExpression(target)));
        var tree = Tree(
            RefLocal("reference", true, "source"),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("reference"), new IdentifierExpression("source"))),
            RefLocal("alias", false, "reference"),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("alias"))));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.DoesNotContain("reference = source;", output);
        Assert.Contains("Widget alias = reference;", output);
    }

    [Fact]
    public void RefReadonlyAliasCopyDeclinesWhenAliasWrittenThrough()
    {
        static VariableDeclarationStatement RefLocal(string name, bool readOnly, string target) =>
            new(new ComposedType
            {
                BaseType = new SimpleType("Widget"),
                HasRefSpecifier = true,
                HasReadOnlySpecifier = readOnly,
            }, name,
                new DirectionExpression(FieldDirection.Ref, new IdentifierExpression(target)));
        var tree = Tree(
            RefLocal("reference", true, "source"),
            RefLocal("alias", false, "reference"),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("alias"), "Field"),
                new IdentifierExpression("other"))));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("ref Widget alias", output);
    }

    [Fact]
    public void InParameterCopyDoesNotRenameLambdaShadow()
    {
        var lambda = new LambdaExpression();
        lambda.Parameters.Add(new ParameterDeclaration
        {
            Type = new PrimitiveType("int"),
            Name = "count",
        });
        lambda.Body = new AssignmentExpression(
            new IdentifierExpression("count"), new IdentifierExpression("other"));
        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("count"), new IdentifierExpression("other"))),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), lambda)));
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.Parameters.Add(new ParameterDeclaration
        {
            Type = new PrimitiveType("int"),
            Name = "count",
            ParameterModifier = ReferenceKind.In,
        });

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("count_copy = other;", output);
        Assert.Contains("count = other", output);
    }

    [Fact]
    public void AssignedInParameterGetsLocalCopy()
    {
        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("count"), new IdentifierExpression("other"))),
            new ExpressionStatement(new InvocationExpression(
                new IdentifierExpression("Use"), new IdentifierExpression("count"))));
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.Parameters.Add(new ParameterDeclaration
        {
            Type = new PrimitiveType("int"),
            Name = "count",
            ParameterModifier = ReferenceKind.In,
        });

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("in int count)", output);
        Assert.Contains("int count_copy = count;", output);
        Assert.Contains("count_copy = other;", output);
    }

    [Fact]
    public void LdtokenAssignedToHandleLocalBecomesPlaceholder()
    {
        var tree = Tree(new VariableDeclarationStatement(
            new SimpleType("RuntimeFieldHandle"), "handle",
            new InvocationExpression(new IdentifierExpression("__ldtoken"),
                new MemberReferenceExpression(new IdentifierExpression("Row"), "Field"))));

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("__ldtoken", output);
        Assert.Contains("Reinterpret<RuntimeFieldHandle>(\"ldtoken Row.Field\")", output);
    }

    [Fact]
    public void GenericCallDropsErasedNullTypeBeforeNamedArgument()
    {
        var member = new MemberReferenceExpression(
            new IdentifierExpression("Finder"), "Find", new SimpleType("Widget"));
        var inv = new InvocationExpression(member,
            new CastExpression(new MemberType(new SimpleType("System"), "Type"),
                new NullReferenceExpression()),
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(true)));
        inv.AddAnnotation(new InvocationResolveResult(null, ResolvedFixtureMethod("Find")));
        var tree = Tree(new ExpressionStatement(inv));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("Find<Widget>(includeInactive: true)", output);
        Assert.DoesNotContain("System.Type", output);
    }

    [Fact]
    public void ErasedGenericNullCastArgumentBecomesPlainNull()
    {
        var member = new MemberReferenceExpression(
            new IdentifierExpression("Finder"), "FindAll", new SimpleType("Widget"));
        var listObject = new MemberType(
            new MemberType(new MemberType(new SimpleType("System"), "Collections"), "Generic"),
            "List", new PrimitiveType("object"));
        var inv = new InvocationExpression(member,
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(false)),
            new CastExpression(listObject, new NullReferenceExpression()));
        inv.AddAnnotation(new InvocationResolveResult(null, ResolvedFixtureMethod("FindAll")));
        var tree = Tree(new ExpressionStatement(inv));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("FindAll<Widget>(includeInactive: false, null)", output);
        Assert.DoesNotContain("List<object>", output);
    }

    [Fact]
    public void ErasedGenericNullCastDropsWhenCallValueConsumed()
    {
        var member = new MemberReferenceExpression(
            new IdentifierExpression("Finder"), "FindAll", new SimpleType("Widget"));
        var listObject = new MemberType(
            new MemberType(new MemberType(new SimpleType("System"), "Collections"), "Generic"),
            "List", new PrimitiveType("object"));
        var inv = new InvocationExpression(member,
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(false)),
            new CastExpression(listObject, new NullReferenceExpression()));
        inv.AddAnnotation(new InvocationResolveResult(null, ResolvedFixtureMethod("FindAll")));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("found"), inv)));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("found = Finder.FindAll<Widget>(includeInactive: false);", output);
        Assert.DoesNotContain("null", output);
    }

    [Fact]
    public void GenericIdentifierCallDropsErasedNullTypeBeforeNamedArgument()
    {
        var identifier = new IdentifierExpression("Find");
        identifier.TypeArguments.Add(new SimpleType("Widget"));
        var inv = new InvocationExpression(identifier,
            new CastExpression(new MemberType(new SimpleType("System"), "Type"),
                new NullReferenceExpression()),
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(true)));
        inv.AddAnnotation(new InvocationResolveResult(null, ResolvedFixtureMethod("Find")));
        var tree = Tree(new ExpressionStatement(inv));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("Find<Widget>(includeInactive: true)", output);
        Assert.DoesNotContain("System.Type", output);
    }

    [Fact]
    public void GenuineGenericObjectNullArgumentDeclinesErasedPlaceholderDrop()
    {
        var member = new MemberReferenceExpression(
            new IdentifierExpression("Finder"), "Genuine");
        var dictionaryObject = new MemberType(
            new MemberType(new MemberType(new SimpleType("System"), "Collections"), "Generic"),
            "Dictionary", new PrimitiveType("string"), new PrimitiveType("object"));
        var inv = new InvocationExpression(member,
            new CastExpression(dictionaryObject, new NullReferenceExpression()));
        inv.AddAnnotation(new InvocationResolveResult(null, ResolvedFixtureMethod("Genuine")));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("found"), inv)));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("Dictionary", output);
        Assert.Contains(")null", output);
    }

    [Fact]
    public void GenuineTypeFirstArgumentDeclinesPlaceholderDrop()
    {
        var member = new MemberReferenceExpression(
            new IdentifierExpression("Finder"), "FindByType", new SimpleType("Widget"));
        var inv = new InvocationExpression(member,
            new CastExpression(new MemberType(new SimpleType("System"), "Type"),
                new NullReferenceExpression()),
            new NamedArgumentExpression("includeInactive", new PrimitiveExpression(true)));
        inv.AddAnnotation(new InvocationResolveResult(null, ResolvedFixtureMethod("FindByType")));
        var tree = Tree(new ExpressionStatement(inv));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("System.Type", output);
    }

    [Fact]
    public void UnresolvedErasedPlaceholderShapeDeclines()
    {
        var member = new MemberReferenceExpression(
            new IdentifierExpression("Finder"), "FindAll", new SimpleType("Widget"));
        var listObject = new MemberType(
            new MemberType(new MemberType(new SimpleType("System"), "Collections"), "Generic"),
            "List", new PrimitiveType("object"));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("found"),
            new InvocationExpression(member,
                new NamedArgumentExpression("includeInactive", new PrimitiveExpression(false)),
                new CastExpression(listObject, new NullReferenceExpression())))));

        CompileFixups.RepairRefReadonlyAndInAssignments(tree);

        var output = Render(tree);
        Assert.Contains("List<object>", output);
        Assert.Contains(")null", output);
    }

    [Fact]
    public void ShortenGlobalQualificationDeclinesWithoutWholeCompilationBinding()
    {
        static SyntaxTree MakeTree(bool shadow)
        {
            var spec = new MemberType
            {
                Target = new MemberType
                {
                    Target = new MemberType
                    {
                        Target = new SimpleType("global"),
                        IsDoubleColon = true,
                        MemberName = "System",
                    },
                    MemberName = "Collections",
                },
                MemberName = "IEnumerator",
            };
            var tree = new SyntaxTree();
            var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
            type.Members.Add(new PropertyDeclaration
            {
                Name = "Current",
                ReturnType = new PrimitiveType("object"),
                PrivateImplementationType = spec,
                Getter = new Accessor { Body = new BlockStatement(new ReturnStatement(new NullReferenceExpression())) },
            });
            tree.Members.Add(type);
            if (shadow)
                tree.Members.Add(new TypeDeclaration { Name = "System", ClassType = ClassType.Class });
            return tree;
        }

        var unproven = MakeTree(shadow: false);
        CompileFixups.ShortenGlobalQualification(unproven);
        Assert.Contains("global::System.Collections.IEnumerator.Current", Render(unproven));

        var shadowed = MakeTree(shadow: true);
        CompileFixups.ShortenGlobalQualification(shadowed);
        Assert.Contains("global::System.Collections.IEnumerator.Current", Render(shadowed));
    }

    [Theory]
    [InlineData(false)]
    [InlineData(true)]
    public void ShortenGlobalQualificationKeepsBothFormsWhenAnotherFileCanCaptureTheRoot(bool partialType)
    {
        var root = new MemberType(new SimpleType("global"), "System") { IsDoubleColon = true };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(new FieldDeclaration
        {
            ReturnType = new MemberType(root, "Guid"),
            Variables = { new VariableInitializer("id") },
        });
        type.Members.Add(new FieldDeclaration
        {
            ReturnType = new SimpleType("global::System.Collections.Generic.IEnumerable<int>"),
            Variables = { new VariableInitializer("items") },
        });
        var tree = new SyntaxTree();
        if (partialType)
        {
            type.Modifiers = Modifiers.Partial;
            tree.Members.Add(type);
        }
        else
            tree.Members.Add(new NamespaceDeclaration("Sample.Inner") { Members = { type } });

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("global::System.Guid id;", output);
        Assert.Contains("global::System.Collections.Generic.IEnumerable<int> items;", output);
        var gate = CompileGate.Check(new Dictionary<string, string>
        {
            ["Target.cs"] = output,
            ["Sibling.cs"] = partialType
                ? "partial class Target { class System { } }"
                : "namespace Sample.System { class Sibling { } }",
        });
        Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(gate.Note)));
    }

    [Fact]
    public void ShortenGlobalQualificationPreservesRootAgainstSiblingGlobalAlias()
    {
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(new FieldDeclaration
        {
            ReturnType = new MemberType(new MemberType(new SimpleType("global"), "Library") { IsDoubleColon = true }, "Entry"),
            Variables = { new VariableInitializer("first") },
        });
        type.Members.Add(new FieldDeclaration
        {
            ReturnType = new SimpleType("global::Library.Entry"),
            Variables = { new VariableInitializer("second") },
        });
        var tree = new SyntaxTree { Members = { type } };

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("global::Library.Entry first;", output);
        Assert.Contains("global::Library.Entry second;", output);
        var gate = CompileGate.Check(new Dictionary<string, string>
        {
            ["Target.cs"] = output,
            ["Sibling.cs"] = "global using Library = Other; namespace Other { class Entry {} } namespace Library { class Entry {} }",
        });
        Assert.True(gate.Passed, string.Join("\n", gate.Diagnostics.Prepend(gate.Note)));
    }

    [Fact]
    public void ShortenGlobalQualificationPreservesSingleSegmentsAndGenericRoots()
    {
        var single = new MemberType(new SimpleType("global"), "Widget") { IsDoubleColon = true };
        var generic = new MemberType(new SimpleType("global"), "Outer", new PrimitiveType("int")) { IsDoubleColon = true };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        var tree = new SyntaxTree { Members = { type } };
        type.Members.Add(new FieldDeclaration { ReturnType = single, Variables = { new VariableInitializer("value") } });
        type.Members.Add(new FieldDeclaration { ReturnType = new MemberType(generic, "Inner"), Variables = { new VariableInitializer("nested") } });
        type.Members.Add(new FieldDeclaration { ReturnType = new SimpleType("global::System.Guid"), Variables = { new VariableInitializer("id") } });

        CompileFixups.ShortenGlobalQualification(tree);

        var output = Render(tree);
        Assert.Contains("global::Widget value;", output);
        Assert.Contains("global::Outer<int>.Inner nested;", output);
        Assert.Contains("global::System.Guid id;", output);
    }

    [Fact]
    public void ShortenGlobalQualificationPreservesUnboundTypeArgument()
    {
        var argument = new SimpleType();
        Assert.Null(argument.Identifier);
        var open = new SimpleType("Holder") { TypeArguments = { argument } };
        var tree = Tree(new ExpressionStatement(new InvocationExpression(
            new IdentifierExpression("Use"), new TypeOfExpression(open))));

        CompileFixups.ApplyLateCleanups(tree);

        Assert.Same(argument, open.TypeArguments.Single());
        Assert.Contains("typeof(Holder<>)", Render(tree));
    }

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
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
    // The reference profile's Dictionary has no FindEntry member to bind
    // against; the proxy supplies exactly the identity the branch reads.
    private class FindEntryProxy : DispatchProxy
    {
        private IType _returnType = null!;
        private IParameter _parameter = null!;

        private IType _dictionary = null!;

        public static IMethod Create(IType dictionary, IType returnType, IType? key = null)
        {
            var proxy = Create<IMethod, FindEntryProxy>();
            var self = (FindEntryProxy)(object)proxy;
            self._returnType = returnType;
            self._dictionary = dictionary;
            self._parameter = new DefaultParameter(key ?? dictionary.TypeArguments[0], "key");
            return proxy;
        }

        protected override object? Invoke(MethodInfo? targetMethod, object?[]? args) =>
            targetMethod?.Name switch
            {
                "get_Name" => "FindEntry",
                "get_DeclaringType" => _dictionary,
                "get_DeclaringTypeDefinition" => _dictionary.GetDefinition(),
                "get_ParentModule" => _dictionary.GetDefinition()!.ParentModule,
                "get_TypeParameters" => Array.Empty<ITypeParameter>(),
                "Equals" => ReferenceEquals(this, args![0]),
                "get_IsStatic" => false,
                "get_ReturnType" => _returnType,
                "get_Parameters" => new[] { _parameter },
                _ => targetMethod?.ReturnType.IsValueType == true
                    ? Activator.CreateInstance(targetMethod.ReturnType)
                    : null,
            };
    }
}
