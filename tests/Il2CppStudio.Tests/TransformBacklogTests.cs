using System.Collections;
using System.Text;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

/// <summary>Behavioral coverage for the transform files the backlog listed as name-only untested.</summary>
public sealed class TransformBacklogTests
{
    [Fact]
    public void InheritedStaticSimplifierDropsBaseQualifierAndKeepsShadowedMemberQualified()
    {
        using var pe = new PEFile(typeof(BacklogStaticBase).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var baseDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogStaticBase));
        var derivedDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogStaticDerived));
        var shadowedDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogShadowDerived));
        var compute = baseDef.Methods.Single(m => m.Name == nameof(BacklogStaticBase.Compute));

        var simplified = BuildStaticCallTree(derivedDef, baseDef, compute);
        InheritedStaticSimplifier.Apply(simplified);
        var simplifiedText = Render(simplified);
        Assert.Contains("Compute(1);", simplifiedText);
        Assert.DoesNotContain("BacklogStaticBase.Compute", simplifiedText);

        var shadowed = BuildStaticCallTree(shadowedDef, baseDef, compute);
        InheritedStaticSimplifier.Apply(shadowed);
        Assert.Contains("BacklogStaticBase.Compute(1);", Render(shadowed));
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryNamesAUniqueVoidMethodAndLeavesAmbiguity()
    {
        using var pe = new PEFile(typeof(BacklogInterfaceSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogInterfaceSink));
        var ambiguousDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogAmbiguousSink));
        var stringType = compilation.FindType(KnownTypeCode.String);

        var tree = Tree(new ExpressionStatement(IndirectCall("sink", sinkDef, stringType)));
        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Report(\"hello\");", output);
        Assert.DoesNotContain("indirect@", output);

        var ambiguousTree = Tree(new ExpressionStatement(IndirectCall("sink", ambiguousDef, stringType)));
        IndirectInterfaceCallRecovery.Apply(ambiguousTree);
        Assert.Contains("indirect@", Render(ambiguousTree));
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryTrimsTrailingPlaceholders()
    {
        using var pe = new PEFile(typeof(BacklogInterfaceSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogInterfaceSink));
        var stringType = compilation.FindType(KnownTypeCode.String);
        PrimitiveExpression Message()
        {
            var message = new PrimitiveExpression("hello");
            message.AddAnnotation(new ResolveResult(stringType));
            return message;
        }

        var nullTree = Tree(new ExpressionStatement(IndirectCallWithArguments("sink", sinkDef, Message(), new NullReferenceExpression())));
        IndirectInterfaceCallRecovery.Apply(nullTree);
        Assert.Contains("sink.Report(\"hello\");", Render(nullTree));

        var asmPlaceholder = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm"),
            new PrimitiveExpression("*(LocalExpr + 0x8)"));
        var asmTree = Tree(new ExpressionStatement(IndirectCallWithArguments("sink", sinkDef, Message(), asmPlaceholder)));
        IndirectInterfaceCallRecovery.Apply(asmTree);
        Assert.Contains("sink.Report(\"hello\");", Render(asmTree));
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryDropsTrailingRealArgumentToFindShorterArity()
    {
        using var pe = new PEFile(typeof(BacklogInterfaceSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogInterfaceSink));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var message = new PrimitiveExpression("hello");
        message.AddAnnotation(new ResolveResult(stringType));
        var count = new PrimitiveExpression(42);
        count.AddAnnotation(new ResolveResult(intType));

        // No two-argument candidate exists, so the arity walk falls back to the unique one-argument method
        // and drops the unmatched trailing argument (characterization of the current fallback).
        var tree = Tree(new ExpressionStatement(IndirectCallWithArguments("sink", sinkDef, message, count)));
        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Report(\"hello\");", output);
        Assert.DoesNotContain("42", output);
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryFallsBackPastAmbiguousFullArity()
    {
        using var pe = new PEFile(typeof(BacklogArityFallbackSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogArityFallbackSink));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var message = new PrimitiveExpression("hello");
        message.AddAnnotation(new ResolveResult(stringType));
        var count = new PrimitiveExpression(42);
        count.AddAnnotation(new ResolveResult(intType));

        // Both two-argument candidates convert from string, so the full arity ties; the walk falls back to the
        // unique one-argument method and drops the second argument (characterization of the current fallback).
        var tree = Tree(new ExpressionStatement(IndirectCallWithArguments("sink", sinkDef, message, count)));
        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Report(\"hello\");", output);
        Assert.DoesNotContain("42", output);
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryLeavesConcreteReceiversAndNamedCallsUntouched()
    {
        using var pe = new PEFile(typeof(BacklogConcreteSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var concreteDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogConcreteSink));
        var stringType = compilation.FindType(KnownTypeCode.String);

        var indirectTree = Tree(new ExpressionStatement(IndirectCall("sink", concreteDef, stringType)));
        IndirectInterfaceCallRecovery.Apply(indirectTree);
        Assert.Contains("indirect@", Render(indirectTree));

        var stringArg = new PrimitiveExpression("hello");
        stringArg.AddAnnotation(new ResolveResult(stringType));
        var namedTree = Tree(new ExpressionStatement(new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("sink"), "Report"), stringArg)));
        var before = Render(namedTree);
        IndirectInterfaceCallRecovery.Apply(namedTree);
        Assert.Equal(before, Render(namedTree));
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryLeavesUnsupportedReturnAndPropertyContextsUntouched()
    {
        using var pe = new PEFile(typeof(BacklogValueSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var valueDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogValueSink));
        var propertyDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogPropertySink));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var longType = compilation.FindType(KnownTypeCode.Int64);
        PrimitiveExpression IntArg()
        {
            var argument = new PrimitiveExpression(7);
            argument.AddAnnotation(new ResolveResult(intType));
            return argument;
        }

        // A non-void method in statement position cannot be rewritten to a side-effect call.
        var statementTree = Tree(new ExpressionStatement(IndirectCall("sink", valueDef, stringType)));
        IndirectInterfaceCallRecovery.Apply(statementTree);
        Assert.Contains("indirect@", Render(statementTree));

        // A value-position rewrite requires the surrounding Reinterpret cast to name the exact return type.
        var wrongCastCall = IndirectCall("sink", valueDef, stringType);
        var wrongCast = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("long")),
            wrongCastCall);
        wrongCast.AddAnnotation(new ResolveResult(longType));
        var wrongCastTree = Tree(new ExpressionStatement(wrongCast));
        IndirectInterfaceCallRecovery.Apply(wrongCastTree);
        Assert.Contains("indirect@", Render(wrongCastTree));

        // Parameterless dispatch is never recovered, leaving property getters untouched.
        var getterTree = Tree(new ExpressionStatement(IndirectCallWithArguments("sink", propertyDef)));
        IndirectInterfaceCallRecovery.Apply(getterTree);
        Assert.Contains("indirect@", Render(getterTree));

        // A setter in value position cannot become an assignment expression.
        var setterCall = IndirectCallWithArguments("sink", propertyDef, IntArg());
        var setterCast = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("int")),
            setterCall);
        setterCast.AddAnnotation(new ResolveResult(intType));
        var setterTree = Tree(new ExpressionStatement(setterCast));
        IndirectInterfaceCallRecovery.Apply(setterTree);
        Assert.Contains("indirect@", Render(setterTree));
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryRecoversValuePositionWithExactReturnCast()
    {
        using var pe = new PEFile(typeof(BacklogValueSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var valueDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogValueSink));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);

        var cast = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("int")),
            IndirectCall("sink", valueDef, stringType));
        cast.AddAnnotation(new ResolveResult(intType));
        var tree = Tree(new ExpressionStatement(cast));

        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Compute(\"hello\");", output);
        Assert.DoesNotContain("indirect@", output);
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryDropsPrecedingDispatchLookup()
    {
        using var pe = new PEFile(typeof(BacklogInterfaceSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogInterfaceSink));
        var stringType = compilation.FindType(KnownTypeCode.String);

        var lookup = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"),
            new PrimitiveExpression("sub_4365C0"),
            new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("long")),
                new IdentifierExpression("sink")));
        var tree = Tree(
            new ExpressionStatement(lookup),
            new ExpressionStatement(IndirectCall("sink", sinkDef, stringType)));

        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Report(\"hello\");", output);
        Assert.DoesNotContain("sub_4365C0", output);
        Assert.DoesNotContain("indirect@", output);
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryWritesStatementPropertySetter()
    {
        using var pe = new PEFile(typeof(BacklogPropertySink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var propertyDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogPropertySink));
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var value = new PrimitiveExpression(7);
        value.AddAnnotation(new ResolveResult(intType));

        var tree = Tree(new ExpressionStatement(IndirectCallWithArguments("sink", propertyDef, value)));
        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Value = 7;", output);
        Assert.DoesNotContain("indirect@", output);
    }

    [Fact]
    public void IndirectInterfaceCallRecoveryTrimsMultipleTrailingPlaceholders()
    {
        using var pe = new PEFile(typeof(BacklogInterfaceSink).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sinkDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogInterfaceSink));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var message = new PrimitiveExpression("hello");
        message.AddAnnotation(new ResolveResult(stringType));
        var asmPlaceholder = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm"),
            new PrimitiveExpression("*(LocalExpr + 0x8)"));

        var tree = Tree(new ExpressionStatement(IndirectCallWithArguments(
            "sink", sinkDef, message, new PrimitiveExpression(0L), asmPlaceholder)));
        IndirectInterfaceCallRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("sink.Report(\"hello\");", output);
        Assert.DoesNotContain("indirect@", output);
        Assert.DoesNotContain("Asm", output);
    }

    [Fact]
    public void InlinedGetterRestorerRenamesAFieldReadToMatchingPublicProperty()
    {
        using var pe = new PEFile(typeof(BacklogGetterSource).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var sourceDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogGetterSource));
        var field = sourceDef.Fields.Single(f => f.Name == "m_Size");

        var sink = new IdentifierExpression("source");
        sink.AddAnnotation(new ResolveResult(sourceDef));
        var access = new MemberReferenceExpression(sink, "m_Size");
        access.AddAnnotation(new MemberResolveResult(null, field));
        var tree = Tree(new ExpressionStatement(access));

        InlinedGetterRestorer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("source.Size;", output);
        Assert.DoesNotContain("m_Size", output);
    }

    [Fact]
    public void InterfaceImplementationWidenerMakesANonPublicImplicitImplementationPublic()
    {
        using var pe = new PEFile(typeof(BacklogWidenImpl).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var settings = DecompilerService.CreateSettings();
        var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
        var decompiler = new CSharpDecompiler(typeSystem, settings);
        var tree = decompiler.DecompileType(new FullTypeName("Il2CppStudio.Tests.BacklogWidenImpl"));
        var ping = tree.Descendants.OfType<MethodDeclaration>().Single(m => m.Name == "Ping");
        ping.Modifiers = Modifiers.Protected;

        InterfaceImplementationWidener.Apply(tree);

        Assert.True(ping.Modifiers.HasFlag(Modifiers.Public));
        Assert.False(ping.Modifiers.HasFlag(Modifiers.Protected));
        Assert.Contains("public void Ping", Render(tree));
    }

    [Fact]
    public void InlinedCallTemplatesTemplateExtractorFindsPureExpressionAndPropertyGetterTemplates()
    {
        using var pe = new PEFile(typeof(BacklogTemplates).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var settings = DecompilerService.CreateSettings();
        var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
        var decompiler = new CSharpDecompiler(typeSystem, settings);
        var tree = decompiler.DecompileType(new FullTypeName("Il2CppStudio.Tests.BacklogTemplates"));

        var templates = TemplateExtractor.ExtractFromType(tree);

        Assert.Contains(templates, t => t.Name == nameof(BacklogTemplates.Double) && t.IsStatic
            && t.Parameters.Count == 1 && t.PureReturnExpression is not null);
        Assert.Contains(templates, t => t.Name == nameof(BacklogTemplates.Value) && t.IsPropertyGetter
            && t.PureReturnExpression is not null);
        var merged = TemplateExtractor.MergeTemplates(templates, templates);
        Assert.Equal(templates.Count, merged.Count);
    }

    [Fact]
    public void InlinedCallTemplatesExtractFromTypesMatchesTreeExtraction()
    {
        using var pe = new PEFile(typeof(BacklogTemplates).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var settings = DecompilerService.CreateSettings();
        var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
        var decompiler = new CSharpDecompiler(typeSystem, settings);
        var tree = decompiler.DecompileType(new FullTypeName("Il2CppStudio.Tests.BacklogTemplates"));
        var types = AstWalk.Collect<TypeDeclaration>(tree);

        var fromTree = TemplateExtractor.ExtractFromType(tree);
        var fromTypes = TemplateExtractor.ExtractFromTypes(types);

        Assert.Equal(
            fromTree.Select(t => (t.DeclaringTypeFullName, t.Name, t.IsPropertyGetter)),
            fromTypes.Select(t => (t.DeclaringTypeFullName, t.Name, t.IsPropertyGetter)));
    }

    [Fact]
    public void StructPropertyStoreHoisterHoistsRepeatedStoresAndWritesBackOnce()
    {
        using var pe = new PEFile(typeof(BacklogVector).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BacklogHolder));
        var property = holderDef.Properties.Single(p => p.Name == nameof(BacklogHolder.MoveDirection));

        var movement = new IdentifierExpression("movement");
        movement.AddAnnotation(new ResolveResult(holderDef));
        Statement Store(string field, int value)
        {
            var propertyAccess = new MemberReferenceExpression(new IdentifierExpression("movement"), nameof(BacklogHolder.MoveDirection));
            propertyAccess.AddAnnotation(new MemberResolveResult(null, property));
            return new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(propertyAccess, field),
                AssignmentOperatorType.Assign,
                new PrimitiveExpression(value)));
        }
        var tree = Tree(Store("x", 1), Store("y", 2));

        StructPropertyStoreHoister.Apply(tree);

        var output = Render(tree);
        Assert.Contains("BacklogVector moveDirection = movement.MoveDirection;", output);
        Assert.Contains("moveDirection.x = 1;", output);
        Assert.Contains("moveDirection.y = 2;", output);
        Assert.Contains("movement.MoveDirection = moveDirection;", output);
    }

    private static SyntaxTree BuildStaticCallTree(ITypeDefinition enclosing, ITypeDefinition baseDef, IMethod compute)
    {
        var baseRef = new TypeReferenceExpression(new SimpleType(nameof(BacklogStaticBase)));
        baseRef.AddAnnotation(new TypeResolveResult(baseDef));
        var member = new MemberReferenceExpression(baseRef, nameof(BacklogStaticBase.Compute));
        member.AddAnnotation(new MemberResolveResult(null, compute));
        var call = new InvocationExpression(member, new PrimitiveExpression(1));
        call.AddAnnotation(new InvocationResolveResult(null, compute));
        var tree = Tree(new ExpressionStatement(call));
        ((TypeDeclaration)tree.Members.First()).Name = enclosing.Name;
        ((TypeDeclaration)tree.Members.First()).AddAnnotation(new TypeResolveResult(enclosing));
        return tree;
    }

    private static InvocationExpression IndirectCall(string receiverName, ITypeDefinition receiverDef, IType stringType)
    {
        var argument = new PrimitiveExpression("hello");
        argument.AddAnnotation(new ResolveResult(stringType));
        return IndirectCallWithArguments(receiverName, receiverDef, argument);
    }

    private static InvocationExpression IndirectCallWithArguments(string receiverName, ITypeDefinition receiverDef, params Expression[] callArgs)
    {
        var receiver = new IdentifierExpression(receiverName);
        receiver.AddAnnotation(new ResolveResult(receiverDef));
        var reinterpret = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("long")),
            receiver);
        var call = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"),
            new PrimitiveExpression("indirect@1234"), reinterpret);
        foreach (var argument in callArgs) call.Arguments.Add(argument);
        call.Arguments.Add(new PrimitiveExpression(0L));
        return call;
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
}

internal class BacklogStaticBase
{
    public static int Compute(int value) => value + 1;
}

internal class BacklogStaticDerived : BacklogStaticBase
{
}

internal class BacklogShadowDerived : BacklogStaticBase
{
    public static new int Compute(int value) => value;
}

internal interface BacklogInterfaceSink
{
    void Report(string message);
}

internal interface BacklogAmbiguousSink
{
    void Report(IComparable value);
    void Report(IEnumerable<char> value);
}

internal interface BacklogArityFallbackSink
{
    void Report(string message);
    void Report(IComparable value, int count);
    void Report(IConvertible value, int count);
}

internal class BacklogConcreteSink
{
    public void Report(string message) { }
}

internal interface BacklogValueSink
{
    int Compute(string value);
}

internal interface BacklogPropertySink
{
    int Value { get; set; }
}

internal class BacklogGetterSource
{
    private int m_Size = 1;
    public int Size => m_Size;
}

internal interface IBacklogWiden
{
    void Ping();
}

internal class BacklogWidenImpl : IBacklogWiden
{
    public void Ping() { }
}

internal class BacklogTemplates
{
    private int _value = 1;
    public int Value => _value;
    public static int Double(int value) => value * 2;
}

internal struct BacklogVector
{
    public int x;
    public int y;
    public BacklogVector(int x, int y) { this.x = x; this.y = y; }
}

internal class BacklogHolder
{
    public BacklogVector MoveDirection { get; set; }
}
