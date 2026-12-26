using System.Collections.Generic;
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
using Il2CppStudio.Core.Decompilation.Transforms.Casts;
using Il2CppStudio.Core.Decompilation.Transforms.Iterators;
using Il2CppStudio.Core.Decompilation.Transforms.Reinterprets;

namespace Il2CppStudio.Tests;

/// <summary>
/// The two call-site repairs that took the assembly from 103 to 87 unique errors: a stale argument label that names
/// nothing, and a <c>ref</c> literal where C# needs an assignable variable. Each test also pins the near miss, because
/// both repairs are only correct when the shape proves it.
/// </summary>
public sealed class CompileFixupTests
{
    [Theory]
    [InlineData(typeof(StringBuilder), "throw Il2CppStudio.Native.NativeIntrinsics.Reinterpret<System.Exception>(this);")]
    [InlineData(typeof(Exception), "throw this;")]
    [InlineData(typeof(InvalidOperationException), "throw this;")]
    public void WrapThrowOperands_RepairsOnlyNonExceptionThis(Type receiverType, string expected)
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var receiver = new ThisReferenceExpression();
        receiver.AddAnnotation(new ResolveResult(compilation.FindType(receiverType)));
        var tree = Tree(new ThrowStatement(receiver));

        CompileFixups.Apply(tree);

        Assert.Contains(expected, Render(tree));
    }

    [Fact]
    public void StringHashMemberCallIsNotRewrittenToGetHashCode()
    {
        // A member named like a string-hash computation is a different algorithm from
        // the randomized managed hash; the original call stays visible.
        var call = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeLib"), "ComputeStringHash"),
            new IdentifierExpression("text"));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("hash"), call)));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("NativeLib.ComputeStringHash(text)", output);
        Assert.DoesNotContain("GetHashCode", output);
    }

    [Fact]
    public void DiscardedPositionReadsDoNotInventADistanceCallOrBranch()
    {
        var tree = Tree(
            new ExpressionStatement(new MemberReferenceExpression(
                new IdentifierExpression("alpha"), "position")),
            new ExpressionStatement(new MemberReferenceExpression(
                new IdentifierExpression("beta"), "position")));
        var type = (TypeDeclaration)tree.Members.First();
        type.Members.Add(new FieldDeclaration
        {
            ReturnType = new PrimitiveType("float"),
            Variables = { new VariableInitializer("nearDistance") },
        });

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("Distance(", output);
        Assert.DoesNotContain("if (", output);
    }

    [Fact]
    public void WrapThrowOperands_PreservesStringAndGetterOperands()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var stringType = compilation.FindType(KnownTypeCode.String);

        var text = new IdentifierExpression("message");
        text.AddAnnotation(new ResolveResult(stringType));
        var getter = new MemberReferenceExpression(new IdentifierExpression("widget"), "Message");
        getter.AddAnnotation(new ResolveResult(stringType));
        var tree = Tree(new ThrowStatement(text), new ThrowStatement(getter));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<System.Exception>(message)", output);
        Assert.Contains("Reinterpret<System.Exception>(widget.Message)", output);
        Assert.DoesNotContain("new System.Exception", output);
    }

    [Fact]
    public void FixNumericReferenceCasts_KeepsIdentityAndReinterpretsUnknown()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var stringType = compilation.FindType(KnownTypeCode.String);
        var widgetType = compilation.FindType(typeof(StringBuilder));

        CastExpression Cast(AstType type, Expression operand, IType target)
        {
            type.AddAnnotation(new TypeResolveResult(target));
            return new CastExpression(type, operand);
        }

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"),
                Cast(new PrimitiveType("string"), new PrimitiveExpression("hi"), stringType))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"),
                Cast(new SimpleType("Widget"), new PrimitiveExpression(0), widgetType))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("c"),
                Cast(new PrimitiveType("string"), new PrimitiveExpression(5), stringType))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("d"),
                Cast(new PrimitiveType("int"), new NullReferenceExpression(),
                    compilation.FindType(KnownTypeCode.Int32)))));

        CompileFixups.FixNumericReferenceCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("a = (string)\"hi\";", output);
        Assert.Contains("Reinterpret<Widget>(0)", output);
        Assert.Contains("Reinterpret<string>(5)", output);
        Assert.Contains("Reinterpret<int>(null)", output);
        Assert.DoesNotContain("default(", output);
    }

    [Fact]
    public void ZeroMemberReceiverBecomesReinterpretNotFabricatedStorage()
    {
        using var pe = new PEFile(typeof(StringBuilder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var builder = compilation.FindType(typeof(StringBuilder));
        var length = builder.GetProperties(p => p.Name == "Length").Single();
        var member = new MemberReferenceExpression(new PrimitiveExpression(0), "Length");
        member.AddAnnotation(new MemberResolveResult(null, length));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("value"), member)));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<global::System.Text.StringBuilder>(0).Length", output);
        Assert.DoesNotContain("AsRef", output);
        Assert.DoesNotContain("null", output);
    }

    [Fact]
    public void MaterializeRefArguments_CopiesBackIntoMemberAndStaticStorage()
    {
        using var pe = new PEFile(typeof(WidgetHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(WidgetHolder));
        var prop = td.GetProperties(p => p.Name == "Value").Single();
        var member = new MemberReferenceExpression(new IdentifierExpression("widget"), "Value");
        member.AddAnnotation(new MemberResolveResult(null, prop));
        var tree = Tree(
            new ExpressionStatement(Invoke("ComputeValue",
                new DirectionExpression(FieldDirection.Ref, member))),
            new ExpressionStatement(Invoke("ComputeValue",
                new DirectionExpression(FieldDirection.Out,
                    new MemberReferenceExpression(
                        new TypeReferenceExpression(new SimpleType("Widget")), "Shared")))));

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        var callAt = output.IndexOf("Helper.ComputeValue(ref __ref", StringComparison.Ordinal);
        var copyBackAt = output.IndexOf("widget.Value = __ref", StringComparison.Ordinal);
        Assert.True(callAt >= 0 && copyBackAt > callAt, output);
        Assert.Contains("Widget.Shared = __ref", output);
    }

    [Fact]
    public void MaterializeRefArguments_RefusesNestedStorageAndGetOnlyProperty()
    {
        using var pe = new PEFile(typeof(PropertyHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(PropertyHolder));
        var prop = td.GetProperties(p => p.Name == "Rotation").Single();
        var getOnly = new MemberReferenceExpression(new IdentifierExpression("holder"), "Rotation");
        getOnly.AddAnnotation(new MemberResolveResult(null, prop));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("result"),
                Invoke("ComputeValue", new DirectionExpression(FieldDirection.Ref,
                    new MemberReferenceExpression(new IdentifierExpression("widget"), "Value"))))),
            new ExpressionStatement(Invoke("ComputeValue",
                new DirectionExpression(FieldDirection.Ref, getOnly))));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        // Nested in an assignment and get-only respectively: no copy-back can carry
        // the callee's writes home, so both by-ref expressions stay visible.
        Assert.Contains("ref widget.Value", output);
        Assert.Contains("ref holder.Rotation", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Theory]
    [InlineData("?", "object")]
    [InlineData("_", "_")]
    public void RepairsOnlyUnresolvedGenericArgumentPlaceholder(string placeholder, string expected)
    {
        var castType = new MemberType(new SimpleType("Library"), "Holder")
        {
            TypeArguments = { new PrimitiveType("int"), new SimpleType(placeholder) },
        };
        var call = new IdentifierExpression("Read") { TypeArguments = { new SimpleType(placeholder) } };
        var tree = Tree(new ExpressionStatement(new InvocationExpression(call,
            new CastExpression(castType, new IdentifierExpression("value")))));

        IdentifierEscaper.Apply(tree);

        var output = Render(tree);
        Assert.Contains($"Read<{expected}>", output);
        Assert.Contains($"Library.Holder<int, {expected}>", output);
    }

    [Fact]
    public void PreservesPointerFallbackForUnresolvedBaseType()
    {
        var pointerType = new ComposedType { BaseType = new SimpleType("?"), PointerRank = 1 };
        var tree = Tree(new ExpressionStatement(Invoke("Use", new CastExpression(pointerType, new IdentifierExpression("value")))));

        CompileFixups.Apply(tree);
        IdentifierEscaper.Apply(tree);

        Assert.Contains("(void*)value", Render(tree));
    }

    [Theory]
    [InlineData("pointer", true)]
    [InlineData("namedPointer", true)]
    [InlineData("object", false)]
    [InlineData("unresolved", false)]
    [InlineData("numericCast", false)]
    [InlineData("inaccessible", false)]
    [InlineData("otherHelper", false)]
    public void UnsafeAsPointer_PreservesAddressOnlyForProvenPointerArgument(string context, bool preservesPointer)
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var owner = compilation.FindType(context == "object" ? typeof(GC) : typeof(System.Runtime.InteropServices.NativeMemory));
        var method = owner.GetMethods(candidate => candidate.Name == (context == "object" ? "KeepAlive" : "Free")).Single();
        AstType unsafeType = context == "otherHelper"
            ? new SimpleType("CustomUnsafe")
            : new MemberType(new MemberType(new MemberType(new SimpleType("System"), "Runtime"), "CompilerServices"), "Unsafe");
        var reference = new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("storage"));
        var address = new InvocationExpression(new MemberReferenceExpression(new TypeReferenceExpression(unsafeType), "AsPointer"), reference);
        Expression argument = context switch
        {
            "namedPointer" => new NamedArgumentExpression(method.Parameters[0].Name, new ParenthesizedExpression(address)),
            "numericCast" => new CastExpression(new PrimitiveType("long"), address),
            _ => address,
        };
        var call = Invoke(method.Name, argument);
        if (context != "unresolved") call.AddAnnotation(new InvocationResolveResult(new ResolveResult(owner), method));
        var tree = Tree(new ExpressionStatement(call));

        var flags = AstWalk.ScanFlags(tree);
        CompileFixups.Apply(tree, in flags, _ => context != "inaccessible", compilation);

        Assert.True(preservesPointer == tree.Descendants.Contains(address), Render(tree));
        if (preservesPointer) Assert.Same(reference, address.Arguments.Single());
        else Assert.Contains(context == "numericCast" ? "Reinterpret<long>(storage)" : "Reinterpret<nint>(storage)", Render(tree));
    }

    [Fact]
    public void PreservesUnboundTypeOfArgument()
    {
        var placeholder = new SimpleType();
        var openType = new SimpleType("Holder") { TypeArguments = { placeholder } };
        var tree = Tree(new ExpressionStatement(Invoke("Use", new TypeOfExpression(openType))));

        IdentifierEscaper.Apply(tree);

        Assert.Same(placeholder, openType.TypeArguments.Single());
    }

    [Fact]
    public void DropsTheOnlyStaleLabel()
    {
        // The declaration lost the parameter but the IL still passed the argument by name.
        var tree = Tree(new ExpressionStatement(Invoke("SetConsumeActive", Named("value", new PrimitiveExpression(1)))));

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        var output = Render(tree);
        Assert.Contains("Helper.SetConsumeActive(1);", output);
        Assert.DoesNotContain("value:", output);
    }

    [Fact]
    public void DropsLabelThatNamesTheParameterAPositionalArgumentAlreadyFilled()
    {
        // `AssignLocal(SymbolRef symref, DynValue value)` called as `AssignLocal(get(), symref: x)` — CS1744.
        var tree = Tree(new ExpressionStatement(Invoke("AssignLocal",
            Invoke("GetStoreValue", new IdentifierExpression("i")), Named("symref", new IdentifierExpression("x")))));
        var assignLocal = new MethodDeclaration
        {
            Name = "AssignLocal",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement(),
        };
        assignLocal.Parameters.Add(new ParameterDeclaration { Type = new SimpleType("SymbolRef"), Name = "symref" });
        assignLocal.Parameters.Add(new ParameterDeclaration { Type = new SimpleType("DynValue"), Name = "value" });
        ((TypeDeclaration)tree.Members.First()).Members.Add(assignLocal);

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        var output = Render(tree);
        Assert.DoesNotContain("symref:", output);
    }

    [Fact]
    public void KeepsLabelBehindAnotherNamedArgument()
    {
        // Dropping `value:` here would shift it onto the parameter that `index` already fills (CS8323).
        var tree = Tree(new ExpressionStatement(Invoke("SetConsumeActive",
            Named("index", new PrimitiveExpression(1)), Named("value", new PrimitiveExpression(2)))));

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        Assert.Contains("value: 2", Render(tree));
    }

    [Theory]
    [InlineData(nameof(ArgumentLabelFixture.SetFlag), "stale", false)]
    [InlineData(nameof(ArgumentLabelFixture.SetFlag), "enabled", true)]
    [InlineData(nameof(ArgumentLabelFixture.SetOverloadedFlag), "stale", true)]
    public void SingleArgumentLabelUsesTypedReceiverSignature(string member, string label, bool staysNamed)
    {
        using var pe = new PEFile(typeof(ArgumentLabelFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var type = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ArgumentLabelFixture));
        var receiver = new IdentifierExpression("receiver");
        receiver.AddAnnotation(new ResolveResult(type));
        var call = new InvocationExpression(new MemberReferenceExpression(receiver, member),
            Named(label, new PrimitiveExpression(false)));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        Assert.Equal(staysNamed, call.Arguments.Single() is NamedArgumentExpression);
    }

    private sealed class ArgumentLabelFixture
    {
        public void SetFlag(bool enabled) { }
        public void SetOverloadedFlag(bool enabled) { }
        public void SetOverloadedFlag(int flags) { }
    }

    [Theory]
    [InlineData("stale", "stale", true)]
    [InlineData("second", "second", false)]
    public void DuplicateArgumentLabelsAreDroppedOnlyWhenPositionalOrderFits(
        string firstLabel, string secondLabel, bool dropped)
    {
        var call = new InvocationExpression(new IdentifierExpression("Configure"),
            Named(firstLabel, new PrimitiveExpression(false)), Named(secondLabel, new PrimitiveExpression(true)));
        var tree = Tree(new ExpressionStatement(call));
        var method = new MethodDeclaration { Name = "Configure", ReturnType = new PrimitiveType("void") };
        method.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "first" });
        method.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("bool"), Name = "second" });
        ((TypeDeclaration)tree.Members.First()).Members.Add(method);

        CompileFixups.DropUnmatchedArgumentLabels(tree);

        Assert.Equal(dropped ? 0 : 2, call.Arguments.OfType<NamedArgumentExpression>().Count());
        var output = Render(tree);
        Assert.Contains(dropped ? "Configure(false, true)" : "Configure(second: false, second: true)", output);
    }

    [Fact]
    public void MaterializesRefLiteralInsideElseIf()
    {
        // `else if (F(ref 0f))`: the temp has to be declared before the whole `if`, not inside the else branch.
        var call = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0f)));
        var tree = Tree(new IfElseStatement
        {
            Condition = new IdentifierExpression("ready"),
            TrueStatement = new BlockStatement(),
            FalseStatement = new IfElseStatement { Condition = call, TrueStatement = new BlockStatement() },
        });

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        Assert.DoesNotContain("ref 0f", output);
        Assert.Contains("ref ", output);
        Assert.Contains("= 0f;", output);
    }

    [Fact]
    public void LeavesAssignableRefArgumentAlone()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("float"), "value", new PrimitiveExpression(0f)),
            new ExpressionStatement(Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("value")))));

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        Assert.Contains("TryParse(ref value)", output);
        Assert.DoesNotContain("= 0f;\n\t\tfloat", output);
    }

    [Theory]
    [InlineData(ClassType.Struct, Modifiers.None, Modifiers.None, true)]
    [InlineData(ClassType.Struct, Modifiers.Readonly, Modifiers.None, false)]
    [InlineData(ClassType.Struct, Modifiers.None, Modifiers.Readonly, false)]
    [InlineData(ClassType.Struct, Modifiers.None, Modifiers.Static, false)]
    [InlineData(ClassType.Class, Modifiers.None, Modifiers.None, false)]
    public void MaterializeRefArguments_PreservesOnlyAssignableThis(ClassType kind, Modifiers typeModifiers, Modifiers methodModifiers, bool writable)
    {
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Modifiers = methodModifiers,
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Write"),
                    new DirectionExpression(FieldDirection.Ref, new ThisReferenceExpression()))),
            },
        };
        var type = new TypeDeclaration { Name = "Sample", ClassType = kind, Modifiers = typeModifiers, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        // A writable `this` is passed by ref directly. A non-writable `this` cannot be
        // copied into a temp either: the callee's writes would land in the copy, so the
        // original by-ref expression stays visible instead.
        Assert.Contains("Write(ref this)", output);
        Assert.DoesNotContain("__ref", output);
        _ = writable;
    }

    [Fact]
    public void MaterializeRefArguments_DeclaresTempInsideExpressionLambda()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var delegateType = compilation.FindType(typeof(Func<int, int>));

        var lambda = new LambdaExpression();
        lambda.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "value" });
        lambda.Body = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        lambda.AddAnnotation(new ResolveResult(delegateType));

        var tree = Tree(new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("handler"), lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        var lambdaStart = output.IndexOf("=>", StringComparison.Ordinal);
        var declaration = output.IndexOf("var __ref", StringComparison.Ordinal);
        Assert.True(lambdaStart >= 0, output);
        Assert.True(declaration > lambdaStart, output);
        Assert.Contains("return Helper.TryParse(ref __ref", output);
        Assert.DoesNotContain("ref 0", output);
    }

    [Fact]
    public void MaterializeRefArguments_NamedArgumentSelectsDelegateParameter()
    {
        using var pe = new PEFile(typeof(LambdaNamedArgumentFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(LambdaNamedArgumentFixture));
        var run = fixture.Methods.Single(m => m.Name == "Run");

        var lambda = new LambdaExpression();
        lambda.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "value" });
        lambda.Body = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        var call = new InvocationExpression(new IdentifierExpression("Run"),
            new NamedArgumentExpression("callback", lambda));
        call.AddAnnotation(new InvocationResolveResult(new ResolveResult(fixture), run));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        Assert.Contains("callback: (int value) =>", output);
        Assert.Contains("return Helper.TryParse(ref __ref", output);
    }

    private static class LambdaNamedArgumentFixture
    {
        public static void Run(int mode, Func<int, int> callback) { }
    }

    [Fact]
    public void MaterializeRefArguments_TreatsUnsafeAsReferenceAsAssignableInsideLambda()
    {
        var unsafeType = new MemberType(new MemberType(new MemberType(new SimpleType("System"), "Runtime"),
            "CompilerServices"), "Unsafe");
        var asMethod = new MemberReferenceExpression(new TypeReferenceExpression(unsafeType), "As",
            new PrimitiveType("char"), new PrimitiveType("byte"));
        var member = new MemberReferenceExpression(new IdentifierExpression("data"), "firstChar");
        var asRef = new InvocationExpression(asMethod, new DirectionExpression(FieldDirection.Ref, member));
        var call = Invoke("Check", new DirectionExpression(FieldDirection.Ref, asRef));
        var body = new BinaryOperatorExpression(new IdentifierExpression("hasData"),
            BinaryOperatorType.ConditionalAnd, call);
        var lambda = new LambdaExpression { Body = body };
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("handler"), lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        Assert.Same(body, lambda.Body);
        Assert.Same(asRef, Assert.IsType<DirectionExpression>(call.Arguments.Single()).Expression);
        Assert.DoesNotContain("__ref", Render(tree));
    }

    [Fact]
    public void MaterializeRefArguments_DoesNotExpandShortCircuitLambdaForRefLiteral()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var delegateType = compilation.FindType(typeof(Func<bool>));

        var call = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        var body = new BinaryOperatorExpression(new IdentifierExpression("ready"),
            BinaryOperatorType.ConditionalAnd, call);
        var lambda = new LambdaExpression { Body = body };
        lambda.AddAnnotation(new ResolveResult(delegateType));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("handler"), lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        Assert.Same(body, lambda.Body);
        var output = Render(tree);
        Assert.Contains("ref 0", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void MaterializeRefArguments_DoesNotExpandExpressionTreeLambda()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, resolver);
        var delegateType = compilation.FindType(typeof(Func<bool>));
        var expressionType = compilation.FindType(typeof(System.Linq.Expressions.Expression<Func<bool>>));
        Assert.NotNull(expressionType);

        var call = Invoke("TryParse", new DirectionExpression(FieldDirection.Ref, new PrimitiveExpression(0)));
        var lambda = new LambdaExpression { Body = call };
        lambda.AddAnnotation(new ResolveResult(delegateType));
        var expressionAstType = new SimpleType("Expression", new SimpleType("Func", new PrimitiveType("bool")));
        expressionAstType.AddAnnotation(new TypeResolveResult(expressionType));
        var tree = Tree(new ExpressionStatement(new CastExpression(expressionAstType, lambda)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        Assert.Same(call, lambda.Body);
        var output = Render(tree);
        Assert.Contains("ref 0", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void DisambiguateMathRound_CastsIntegerArgsForCeilingAndFloor()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "n", new PrimitiveExpression(5)),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"), new IdentifierExpression("n"))),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"), new IdentifierExpression("n"))));

        CompileFixups.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("Math.Ceiling((double)n)", output);
        Assert.Contains("Math.Floor((double)n)", output);
    }

    [Fact]
    public void DisambiguateMathRound_CastsLongValuedNativeOperands()
    {
        var tree = Tree(
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Ceiling"),
                Invoke("Asm", new PrimitiveExpression("xmm0")))),
            new ExpressionStatement(new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Math"), "Floor"),
                Invoke("CallNative", new PrimitiveExpression("sub_1")))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Math.Ceiling((double)Helper.Asm(\"xmm0\"))", output);
        Assert.Contains("Math.Floor((double)Helper.CallNative(\"sub_1\"))", output);
    }

    [Fact]
    public void ApplyLateCleanups_RemovesZeroByteCopyBlockUnaligned_And_FoldsINumberBase()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new ComposedType { BaseType = new PrimitiveType("int"), ArraySpecifiers = { new ArraySpecifier() } }, "arr",
                new ArrayCreateExpression { Type = new PrimitiveType("int"), Arguments = { new PrimitiveExpression(4) } }),
            new VariableDeclarationStatement(new PrimitiveType("int"), "byteCount",
                new BinaryOperatorExpression(new PrimitiveExpression(0), BinaryOperatorType.Multiply, new MemberReferenceExpression(new IdentifierExpression("arr"), "Length"))),
            new VariableDeclarationStatement(new PrimitiveType("byte"), "s1", new PrimitiveExpression((byte)0)),
            new VariableDeclarationStatement(new PrimitiveType("byte"), "s2", new PrimitiveExpression((byte)0)),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "CopyBlockUnaligned"),
                new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("s1")),
                new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("s2")),
                new CastExpression(new PrimitiveType("uint"), new IdentifierExpression("byteCount")))),
            new VariableDeclarationStatement(new PrimitiveType("long"), "z1",
                new InvocationExpression(new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(new SimpleType("global::System.Numerics.INumberBase<long>"), new TypeReferenceExpression(new PrimitiveType("long")))),
                    "get_Zero"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "o1",
                new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(
                        new MemberType(new SimpleType("System.Numerics"), "INumberBase") { TypeArguments = { new PrimitiveType("int") } },
                        new TypeReferenceExpression(new PrimitiveType("int")))),
                    "One")));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.DoesNotContain("CopyBlockUnaligned", output);
        Assert.Contains("long z1 = 0L;", output);
        Assert.Contains("int o1 = 1;", output);
    }

    [Fact]
    public void ApplyLateCleanups_UnwrapsOnlySingleArgumentReadOnlyRefHelper()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "wrapped",
                new InvocationExpression(new IdentifierExpression("ILSpyHelper_AsRefReadOnly"), new IdentifierExpression("value"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "other",
                new InvocationExpression(new IdentifierExpression("ILSpyHelper_AsRefReadOnly"), new PrimitiveExpression(1), new PrimitiveExpression(2))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("int wrapped = value;", output);
        Assert.Contains("int other = ILSpyHelper_AsRefReadOnly(1, 2);", output);
    }

    [Theory]
    [InlineData(typeof(ExplicitList), true)]
    [InlineData(typeof(ExplicitOnly), false)]
    public void ExplicitInterfaceFlattening_PreservesIndexerThatWouldHideBase(Type fixture, bool staysExplicit)
    {
        using var pe = new PEFile(fixture.Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixtureType = compilation.FindType(new FullTypeName(fixture.FullName!));
        var implementation = fixtureType.GetDefinition()!.Properties.Single(property => property.IsExplicitInterfaceImplementation);
        var indexer = new IndexerDeclaration
        {
            ReturnType = new PrimitiveType("object"),
            PrivateImplementationType = new SimpleType(nameof(IExplicitIndexer)),
        };
        indexer.AddAnnotation(implementation);
        var tree = new SyntaxTree();
        tree.Members.Add(new TypeDeclaration { Name = fixture.Name, ClassType = ClassType.Class,
            BaseTypes = { new SimpleType(nameof(IExplicitIndexer)) }, Members = { indexer } });

        ExplicitInterfaceFlattening.Apply(tree);

        Assert.Equal(staysExplicit, indexer.PrivateImplementationType is not null);
    }

    private interface IExplicitIndexer
    {
        object this[int index] { get; }
    }

    private sealed class ExplicitList : List<string>, IExplicitIndexer
    {
        object IExplicitIndexer.this[int index] => base[index];
    }

    private sealed class ExplicitOnly : IExplicitIndexer
    {
        object IExplicitIndexer.this[int index] => index;
    }

    [Fact]
    public void Apply_FixesOverflowEnumCast_UnityEventDelegateMismatch_And_Canon()
    {
        var tree = Tree(
            new VariableDeclarationStatement(
                new MemberType(new SimpleType("System"), "__Canon"),
                "c",
                new PrimitiveExpression(null!)),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("k"),
                new CastExpression(new SimpleType("KeyCode"), new PrimitiveExpression(1387274436608L)))),
            new VariableDeclarationStatement(
                new SimpleType("UnityAction") { TypeArguments = { new PrimitiveType("char"), new PrimitiveType("int") } },
                "cb",
                new NullReferenceExpression()),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(
                        new SimpleType("UnityEvent") { TypeArguments = { new PrimitiveType("object") } },
                        new NullReferenceExpression())),
                    "RemoveListener"),
                new IdentifierExpression("cb"))));

        CompileFixups.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.DoesNotContain("__Canon", output);
        Assert.Contains("unchecked((KeyCode)1387274436608L)", output);
        Assert.Contains("UnityEvent<char, int>", output);
    }

    [Fact]
    public void Apply_RetargetsManagedPointerCasts_And_StringIntRoundTrip()
    {
        var tree = Tree(
            new ExpressionStatement(new InvocationExpression(
                new PointerReferenceExpression
                {
                    Target = new ParenthesizedExpression(new CastExpression(
                        new ComposedType { BaseType = new SimpleType("MeshInfo"), PointerRank = 1 },
                        new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf, new MemberReferenceExpression(new IdentifierExpression("info"), "meshInfo"))))),
                    MemberName = "SortGeometry",
                })),
            new VariableDeclarationStatement(new PrimitiveType("string"), "s",
                new CastExpression(new PrimitiveType("string"),
                    new CastExpression(new PrimitiveType("int"), new PrimitiveExpression("ok")))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("deg"),
                new MemberReferenceExpression(
                    new ParenthesizedExpression(new UnaryOperatorExpression(
                        UnaryOperatorType.Dereference,
                        new CastExpression(new ComposedType { BaseType = new SimpleType("Quaternion"), PointerRank = 1 }, new ThisReferenceExpression()))),
                    "eulerAngles"))));

        CompileFixups.Apply(tree);
        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.AsRef<MeshInfo>(info.meshInfo).SortGeometry()", output);
        Assert.Contains("string s = \"ok\";", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<Quaternion>(this)", output);
        Assert.Contains(".eulerAngles", output);
        Assert.DoesNotContain("Quaternion*", output);
    }

    [Fact]
    public void Apply_RetargetsAddressOfCastThroughObjectToAsRef()
    {
        // Shape: ((IFoo)(object)(&writer._accessor)).Value
        // The (object)(&field) step is unbindable (CS0030); AsRef<fieldType>(field)
        // supplies the managed reference the outer cast then member-accesses.
        var fieldAccess = new MemberReferenceExpression(new IdentifierExpression("writer"), "_accessor");
        var pointerCast = new CastExpression(
            new ComposedType { BaseType = new SimpleType("Accessor"), PointerRank = 1 },
            new ParenthesizedExpression(new UnaryOperatorExpression(UnaryOperatorType.AddressOf, fieldAccess)));
        var objectCast = new CastExpression(new PrimitiveType("object"), pointerCast);
        var outerCastType = new SimpleType("IFoo");
        var outerCast = new CastExpression(outerCastType, objectCast);
        var assign = new AssignmentExpression(
            new MemberReferenceExpression(outerCast, "_Value_k__BackingField"),
            new PrimitiveExpression("99"));
        var tree = Tree(new ExpressionStatement(assign));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("AsRef<Accessor>(writer._accessor)", output);
        Assert.DoesNotContain("(object)", output);
        Assert.DoesNotContain("Accessor*", output);
    }

    [Fact]
    public void DropBaseCastThisReceivers_OnlyRetargetsThisReceivers()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-basecast-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            AccessRelaxerTests.BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new AccessRelaxerTests.TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var tree = decompiler.DecompileType(new FullTypeName("Proto.Derived"));
            var derived = tree.Descendants.OfType<TypeDeclaration>().First(t => t.Name == "Derived");
            var baseDef = typeSystem.MainModule.TypeDefinitions.First(t => t.Name == "Base");
            var hidden = baseDef.Methods.First(m => m.Name == "Hidden");

            MemberReferenceExpression Access(Expression inner)
            {
                var castType = new SimpleType("Base");
                castType.AddAnnotation(new TypeResolveResult(baseDef));
                var mr = new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(castType, inner)), "Hidden");
                mr.AddAnnotation(new MemberResolveResult(null, hidden));
                return mr;
            }

            var probe = new MethodDeclaration
            {
                Name = "Probe",
                ReturnType = new PrimitiveType("void"),
                Body = new BlockStatement
                {
                    new ExpressionStatement(new InvocationExpression(
                        Access(new ThisReferenceExpression()))),
                    new ExpressionStatement(new InvocationExpression(
                        Access(new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression())))),
                    new ExpressionStatement(new InvocationExpression(
                        Access(new IdentifierExpression("other"))))
                }
            };
            derived.Members.Add(probe);

            CompileFixups.DropBaseCastThisReceivers(tree);

            var output = Render(tree);
            Assert.Contains("this.Hidden();", output);
            Assert.Contains("((Proto.Derived)(object)this).Hidden();", output);
            Assert.Contains("((Base)other).Hidden();", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void DropBaseCastThisReceivers_KeepsCastToPublicHiddenMemberWithoutResolveResult()
    {
        using var pe = new PEFile(typeof(BaseCastPublicLeaf).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var leaf = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicLeaf));
        var baseDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicBase));

        var castType = new SimpleType(nameof(BaseCastPublicBase));
        castType.AddAnnotation(new TypeResolveResult(baseDef));
        var member = new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(castType, new ThisReferenceExpression())), "hasSelection");
        var type = new TypeDeclaration { Name = nameof(BaseCastPublicLeaf), ClassType = ClassType.Class };
        type.AddAnnotation(new TypeResolveResult(leaf));
        type.Members.Add(new MethodDeclaration
        {
            Name = "OnSelect",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(member, AssignmentOperatorType.Assign, new PrimitiveExpression(true)))
            }
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.DropBaseCastThisReceivers(tree);

        var output = Render(tree);
        Assert.Contains("((BaseCastPublicBase)this).hasSelection = true;", output);
    }

    [Fact]
    public void DropBaseCastThisReceivers_DropsCastToAccessibleBaseMemberWhenNotHidden()
    {
        using var pe = new PEFile(typeof(BaseCastPublicLeaf).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var leaf = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicLeaf));
        var objectDef = compilation.FindType(KnownTypeCode.Object).GetDefinition();
        Assert.NotNull(objectDef);

        var castType = new PrimitiveType("object");
        castType.AddAnnotation(new TypeResolveResult(objectDef));
        var member = new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(castType, new ThisReferenceExpression())), "MemberwiseClone");
        var type = new TypeDeclaration { Name = nameof(BaseCastPublicLeaf), ClassType = ClassType.Class };
        type.AddAnnotation(new TypeResolveResult(leaf));
        type.Members.Add(new MethodDeclaration
        {
            Name = "Copy",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new InvocationExpression(member))
            }
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.DropBaseCastThisReceivers(tree);

        var output = Render(tree);
        Assert.Contains("this.MemberwiseClone()", output);
        Assert.DoesNotContain("((object)this)", output);
    }

    [Fact]
    public void DropBaseCastThisReceivers_DropsCastForExternalProtectedVirtualMethod()
    {
        using var pe = new PEFile(typeof(BaseCastPublicLeaf).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var leaf = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(BaseCastPublicLeaf));
        var objectDef = compilation.FindType(KnownTypeCode.Object).GetDefinition();
        Assert.NotNull(objectDef);

        var castType = new PrimitiveType("object");
        castType.AddAnnotation(new TypeResolveResult(objectDef));
        var member = new MemberReferenceExpression(
            new ParenthesizedExpression(new CastExpression(castType, new ThisReferenceExpression())), "Finalize");
        var type = new TypeDeclaration { Name = nameof(BaseCastPublicLeaf), ClassType = ClassType.Class };
        type.AddAnnotation(new TypeResolveResult(leaf));
        type.Members.Add(new MethodDeclaration
        {
            Name = "Cleanup",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement { new ExpressionStatement(new InvocationExpression(member)) }
        });
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.DropBaseCastThisReceivers(tree);

        var output = Render(tree);
        Assert.Contains("this.Finalize()", output);
        Assert.DoesNotContain("((object)this).Finalize", output);
    }

    private class BaseCastPublicBase
    {
        public bool hasSelection { get; set; }
    }

    private class BaseCastPublicMiddle : BaseCastPublicBase
    {
        public new bool hasSelection => false;
    }

    private sealed class BaseCastPublicLeaf : BaseCastPublicMiddle
    {
    }

    [Fact]
    public void DropParameterShadowingDeclarations_CollapsesNestedAncestorBlockShadowing()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("string"), "text2", new NullReferenceExpression()),
            new SwitchStatement
            {
                Expression = new IdentifierExpression("state"),
                SwitchSections =
                {
                    new SwitchSection
                    {
                        CaseLabels = { new CaseLabel(new PrimitiveExpression(1)) },
                        Statements =
                        {
                            new IfElseStatement(
                                new IdentifierExpression("flag"),
                                new BlockStatement
                                {
                                    new VariableDeclarationStatement(new PrimitiveType("string"), "text2", new IdentifierExpression("text")),
                                }),
                            new BreakStatement(),
                        },
                    },
                },
            });

        var repaired = LocalNameCollisionRepair.DropParameterShadowingDeclarations(tree);

        Assert.Equal(1, repaired);
        var output = Render(tree);
        Assert.Single(System.Text.RegularExpressions.Regex.Matches(output, @"string text2\b"));
        Assert.Contains("text2 = text;", output);
    }

    [Fact]
    public void BoolNormalizer_ReducesBitwiseNotLowBitCondition()
    {
        var cond = new BinaryOperatorExpression(
            new BinaryOperatorExpression(
                new UnaryOperatorExpression(UnaryOperatorType.BitNot,
                    new ConditionalExpression(
                        new IdentifierExpression("flag"),
                        new PrimitiveExpression(1u),
                        new PrimitiveExpression(0u))),
                BinaryOperatorType.BitwiseAnd,
                new PrimitiveExpression(1)),
            BinaryOperatorType.InEquality,
            new PrimitiveExpression(0));
        var tree = Tree(new IfElseStatement(cond, new BlockStatement { new ReturnStatement() }));

        BoolNormalizer.Apply(tree);

        var output = Render(tree);
        Assert.Contains("!flag", output);
        Assert.DoesNotContain("~", output);
    }

    [Fact]
    public void ApplyLateCleanups_StripsDeadPreOverwriteStructFieldStores_And_KeepsDependentOverwrite()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new SimpleType("Handler"), "handler", new DefaultValueExpression(new SimpleType("Handler"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("handler"), "_provider"),
                new NullReferenceExpression())),
            new UnsafeStatement
            {
                Body = new BlockStatement
                {
                    new ExpressionStatement(new AssignmentExpression(
                        new MemberReferenceExpression(
                            new MemberReferenceExpression(new IdentifierExpression("handler"), "_chars"),
                            "_reference"),
                        new IdentifierExpression("slot"))),
                },
            },
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("handler"), "_pos"),
                new PrimitiveExpression(0))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("handler"),
                new ObjectCreateExpression(new SimpleType("Handler"), new PrimitiveExpression(53), new PrimitiveExpression(3)))),
            new VariableDeclarationStatement(new SimpleType("Handler"), "kept", new DefaultValueExpression(new SimpleType("Handler"))),
            new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("kept"), "_pos"),
                new PrimitiveExpression(7))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("kept"),
                new ObjectCreateExpression(new SimpleType("Handler"), new MemberReferenceExpression(new IdentifierExpression("kept"), "_pos")))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.DoesNotContain("_provider", output);
        Assert.DoesNotContain("_reference", output);
        Assert.DoesNotContain("handler._pos", output);
        Assert.Contains("handler = new Handler(53, 3);", output);
        Assert.Contains("kept._pos = 7;", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_BoxesThroughObjectForTypeParameterValueTypeAndDelegateTargets()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var kvp = compilation.FindType(typeof(KeyValuePair<,>)).GetDefinition() is { } kvpDef
            ? (IType)new ParameterizedType(kvpDef, [intType, intType])
            : compilation.FindType(typeof(KeyValuePair<int, int>));
        var streamType = compilation.FindType(typeof(Stream));
        var actionType = compilation.FindType(typeof(Action));

        Expression Annotated(string name, IType type)
        {
            var id = new IdentifierExpression(name);
            id.AddAnnotation(new ResolveResult(type));
            return id;
        }

        // (T)stringExpression inside a generic type.
        var genericType = new TypeDeclaration { Name = "Holder", ClassType = ClassType.Class };
        genericType.TypeParameters.Add(new TypeParameterDeclaration { Name = "T" });
        var genericMethod = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("t"),
                    new CastExpression(new SimpleType("T"), Annotated("s", stringType))))
            }
        };
        genericType.Members.Add(genericMethod);
        var genericTree = new SyntaxTree();
        genericTree.Members.Add(new NamespaceDeclaration("Proto") { Members = { genericType } });

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("e"),
                new CastExpression(new MemberType(new SimpleType("System"), "Enum"), Annotated("pair", kvp)))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("a"),
                new CastExpression(new MemberType(new SimpleType("System"), "Action"), Annotated("stream", streamType)))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("b"),
                new CastExpression(new MemberType(new SimpleType("System"), "Action"),
                    new ConditionalExpression(new IdentifierExpression("cond"),
                        new NullReferenceExpression(),
                        Annotated("stream", streamType))))));

        CastFixups.RetargetInvalidValueCasts(genericTree, compilation);
        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var genericOutput = Render(genericTree);
        Assert.Contains("(T)(object)s", genericOutput);
        var output = Render(tree);
        Assert.Contains("(System.Enum)(object)pair", output);
        Assert.True(output.Contains("Il2CppStudio.Native.NativeIntrinsics.Reinterpret<System.Action>(stream)"), output);
        Assert.True(output.Contains("Il2CppStudio.Native.NativeIntrinsics.Reinterpret<System.Action>(cond ? null : stream)"), output);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesDottedNestedTypeName()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var printed = new MemberType(new MemberType(new SimpleType("System"), "Environment"), "SpecialFolder");
        var resolved = CompileFixups.TypeFromPrinted(printed, compilation, "");

        Assert.NotNull(resolved);
        Assert.Equal(TypeKind.Enum, resolved!.Kind);
        Assert.Equal("SpecialFolder", resolved.Name);
        Assert.Equal("Environment", resolved.GetDefinition()?.DeclaringTypeDefinition?.Name);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesUnqualifiedTypeFromUsingDirective()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var printed = new SimpleType("Action");
        var tree = Tree(new VariableDeclarationStatement(printed, "callback", new NullReferenceExpression()));
        tree.Members.Add(new UsingDeclaration("System"));
        var resolved = CompileFixups.TypeFromPrinted(printed, compilation, "");

        Assert.NotNull(resolved);
        Assert.Equal(TypeKind.Delegate, resolved!.Kind);
        Assert.Equal("Action", resolved.Name);
    }

    [Fact]
    public void RetargetInvalidValueCasts_NullMixedConditionalPrefersDeclaredLocalTypeOverStaleAnnotation()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var delegateType = compilation.FindType(KnownTypeCode.Delegate);

        // The branch reads a local declared as a concrete class (`Stream asset`), while the
        // conditional carries a stale Delegate annotation that would hide CS0030.
        var branch = new IdentifierExpression("asset");
        branch.AddAnnotation(new ResolveResult(delegateType));
        var cond = new ConditionalExpression(new IdentifierExpression("cond"),
            new NullReferenceExpression(), branch);
        cond.AddAnnotation(new ResolveResult(delegateType));
        var streamAst = new MemberType(new MemberType(new SimpleType("System"), "IO"), "Stream");

        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(streamAst, "asset", new DefaultValueExpression(streamAst.Clone())),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("a"),
                    new CastExpression(new MemberType(new SimpleType("System"), "Action"), cond)))
            }
        };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Proto") { Members = { method } });

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.True(output.Contains("NativeIntrinsics.Reinterpret<System.Action>(cond ? null : asset)"), output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_NonPrimitiveStructFromCastOperandReinterprets()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(intType));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("dt"),
                new CastExpression(
                    new MemberType(new SimpleType("System"), "DateTime"),
                    new CastExpression(new PrimitiveType("long"), value)))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<System.DateTime>((long)value)", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_DisjointCastOnGenericAddComponent()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("floatingText"),
                new CastExpression(
                    new MemberType(new MemberType(new SimpleType("System"), "Text"), "StringBuilder"),
                    new InvocationExpression(
                        new MemberReferenceExpression(
                            new IdentifierExpression("go"),
                            "AddComponent",
                            new MemberType(new SimpleType("System"), "Exception")))))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<System.Text.StringBuilder>(go.AddComponent<System.Exception>())", output);
    }

    [Fact]
    public void RetargetDisjointFieldReceivers_RewritesArrayAndAssignmentReceiverToDeclaringType()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var listDef = compilation.FindType(typeof(List<>)).GetDefinition()!;
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var listInt = new ParameterizedType(listDef, [intType]);
        var versionField = listInt.GetFields(f => !f.IsStatic && !f.DeclaringType.IsKnownType(KnownTypeCode.Object)).First();
        var exArray = new ArrayType(compilation, compilation.FindType(KnownTypeCode.Object).GetDefinition()!
            .Equals(compilation.FindType(typeof(Exception))) ? intType : compilation.FindType(typeof(Exception)));

        var readTarget = new IdentifierExpression("arr");
        readTarget.AddAnnotation(new ResolveResult(exArray));
        var readMember = new MemberReferenceExpression(readTarget, versionField.Name);
        readMember.AddAnnotation(new MemberResolveResult(null, versionField));

        var writeTarget = new IdentifierExpression("arr");
        writeTarget.AddAnnotation(new ResolveResult(exArray));
        var writeMember = new MemberReferenceExpression(writeTarget, versionField.Name);
        writeMember.AddAnnotation(new MemberResolveResult(null, versionField));

        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "v", readMember),
            new ExpressionStatement(new AssignmentExpression(writeMember, new PrimitiveExpression(1))));

        CompileFixups.RetargetDisjointFieldReceivers(tree);

        var output = Render(tree);
        Assert.Contains($"NativeIntrinsics.Reinterpret<System.Collections.Generic.List<int>>(arr).{versionField.Name}", output);
        Assert.Contains($"NativeIntrinsics.AsRef<System.Collections.Generic.List<int>>(arr).{versionField.Name} = 1;", output);
    }

    [Fact]
    public void RetargetDisjointFieldReceivers_MaterializesObjectTypeArgsForUnparameterizedGeneric()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var listDef = compilation.FindType(typeof(List<>)).GetDefinition()!;
        var unboundField = listDef.GetFields(f => !f.IsStatic && f.DeclaringTypeDefinition == listDef).First();
        var exArray = new ArrayType(compilation, compilation.FindType(typeof(Exception)));

        var target = new IdentifierExpression("arr");
        target.AddAnnotation(new ResolveResult(exArray));
        var member = new MemberReferenceExpression(target, unboundField.Name);
        member.AddAnnotation(new MemberResolveResult(null, unboundField));

        var tree = Tree(new VariableDeclarationStatement(new PrimitiveType("int"), "v", member));

        CompileFixups.RetargetDisjointFieldReceivers(tree);

        var output = Render(tree);
        Assert.Contains($"NativeIntrinsics.Reinterpret<System.Collections.Generic.List<object>>(arr).{unboundField.Name}", output);
        Assert.DoesNotContain("<>", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_OverridesStaleObjectAnnotation_And_StructPrimitiveCasts()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var addComp = new InvocationExpression(
            new MemberReferenceExpression(
                new IdentifierExpression("go"),
                "AddComponent",
                new MemberType(new SimpleType("System"), "Exception")));
        var genericMethod = compilation.FindType(typeof(Interlocked))
            .GetMethods(m => m.Name == "Exchange" && m.TypeParameters.Count == 1)
            .First()
            .Specialize(new TypeParameterSubstitution(null, [compilation.FindType(KnownTypeCode.Object)]));
        addComp.AddAnnotation(new InvocationResolveResult(null, genericMethod));

        var guidTypeAst = new MemberType(new SimpleType("System"), "Guid");
        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("floatingText"),
                new CastExpression(
                    new MemberType(new MemberType(new SimpleType("System"), "Text"), "StringBuilder"),
                    addComp))),
            new VariableDeclarationStatement(
                new PrimitiveType("double"),
                "d",
                new CastExpression(new PrimitiveType("double"), new DefaultValueExpression(guidTypeAst.Clone()))),
            new VariableDeclarationStatement(
                guidTypeAst.Clone(),
                "g",
                new CastExpression(guidTypeAst, new PrimitiveExpression(0.0))));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<System.Text.StringBuilder>(go.AddComponent<System.Exception>())", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<double>(default(System.Guid))", output);
        Assert.Contains("System.Guid g = default(System.Guid);", output);
    }

    [Fact]
    public void RetargetsErasedLambdaParameterInsideDelegateCast()
    {
        var actionOfT = new SimpleType("Action", new SimpleType("T"));
        var lambda = new LambdaExpression
        {
            Parameters = { new ParameterDeclaration { Type = new PrimitiveType("object"), Name = "v" } },
            Body = new BlockStatement
            {
                new ExpressionStatement(Invoke("Use", new IdentifierExpression("v"))),
            },
        };
        var tree = Tree(new ExpressionStatement(
            Invoke("Register", new CastExpression(actionOfT, new ParenthesizedExpression(lambda)))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("(Action<T>)((T v) =>", output);
        Assert.DoesNotContain("(object v)", output);
    }

    [Fact]
    public void LeavesLambdaParameterAloneWhenMutatedOrNonObject()
    {
        var funcType = new SimpleType("Func", new SimpleType("T"), new PrimitiveType("int"), new PrimitiveType("bool"));
        var lambda = new LambdaExpression
        {
            Parameters =
            {
                new ParameterDeclaration { Type = new PrimitiveType("object"), Name = "v" },
                new ParameterDeclaration { Type = new PrimitiveType("string"), Name = "other" },
            },
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("v"), new NullReferenceExpression())),
                new ReturnStatement(new PrimitiveExpression(true)),
            },
        };
        var tree = Tree(new ExpressionStatement(
            Invoke("Register", new CastExpression(funcType, new ParenthesizedExpression(lambda)))));

        CompileFixups.ApplyLateCleanups(tree);

        var output = Render(tree);
        Assert.Contains("(object v, string other)", output);
    }

    [Fact]
    public void RetargetArrayStoreCastsPreservesJaggedRankAndSpecializesErasedField()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var byteType = compilation.FindType(KnownTypeCode.Byte);
        var objectType = compilation.FindType(KnownTypeCode.Object);
        var byteArrayType = new ArrayType(compilation, byteType);
        var byteJaggedType = new ArrayType(compilation, byteArrayType);
        var objectArrayType = new ArrayType(compilation, objectType);
        var listDef = compilation.FindType(new FullTypeName("System.Collections.Generic.List`1")).GetDefinition()!;
        var listOfByteArray = new ParameterizedType(listDef, [byteArrayType]);

        // Case 1: already-typed jagged field (byte[][]) with outer cast byte[][] must not become byte[][][].
        var recv1 = new IdentifierExpression("l1");
        recv1.AddAnnotation(new ResolveResult(listOfByteArray));
        var lhs1 = new MemberReferenceExpression(recv1, "_items");
        lhs1.AddAnnotation(new ResolveResult(byteJaggedType));
        var rhs1 = new CastExpression(
            new TypeSystemAstBuilder().ConvertType(byteJaggedType),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("arr")));

        // Case 2: erased shared-generic field annotation (object[]) on List<byte[]> specializes to byte[][].
        var recv2 = new IdentifierExpression("l2");
        recv2.AddAnnotation(new ResolveResult(listOfByteArray));
        var lhs2 = new MemberReferenceExpression(recv2, "_items");
        lhs2.AddAnnotation(new ResolveResult(objectArrayType));
        var rhs2 = new CastExpression(
            new TypeSystemAstBuilder().ConvertType(objectArrayType),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("arr")));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(lhs1, rhs1)),
            new ExpressionStatement(new AssignmentExpression(lhs2, rhs2)));

        CastFixups.RetargetArrayStoreCasts(tree);

        var output = Render(tree);
        Assert.Contains("l1._items = Il2CppStudio.Native.NativeIntrinsics.Reinterpret<byte[][]>(arr);", output);
        Assert.Contains("l2._items = Il2CppStudio.Native.NativeIntrinsics.Reinterpret<byte[][]>(arr);", output);
        Assert.DoesNotContain("byte[][][]", output);
    }

    [Fact]
    public void MaterializeRefArguments_DropsInModifierOnNonRefPropertyAccess()
    {
        using var pe = new PEFile(typeof(PropertyHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(PropertyHolder));
        var prop = td.GetProperties(p => p.Name == "Rotation").Single();
        var field = td.GetFields(f => f.Name == "Direct").Single();

        // Non-ref property passed with `in` inside an assignment expression: `in` must be dropped.
        var propAccess = new MemberReferenceExpression(new IdentifierExpression("holder"), "Rotation");
        propAccess.AddAnnotation(new MemberResolveResult(null, prop));
        var call1 = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Helper"), "Inverse"),
            new DirectionExpression(FieldDirection.In, propAccess));

        // Field passed with `in`: stays `in holder.Direct`.
        var fieldAccess = new MemberReferenceExpression(new IdentifierExpression("holder"), "Direct");
        fieldAccess.AddAnnotation(new MemberResolveResult(null, field));
        var call2 = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Helper"), "Inverse"),
            new DirectionExpression(FieldDirection.In, fieldAccess));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"), call1)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"), call2)));

        CompileFixups.MaterializeRefArguments(tree, materializeAllNonAssignable: true);

        var output = Render(tree);
        Assert.Contains("a = Helper.Inverse(holder.Rotation);", output);
        Assert.Contains("b = Helper.Inverse(in holder.Direct);", output);
    }

    private sealed class PropertyHolder
    {
        public int Direct = 0;
        public int Rotation => Direct;
    }

    private sealed class WidgetHolder
    {
        public int Value { get; set; }
    }

    [Fact]
    public void RetargetInvalidValueCasts_ValueTupleScalarCastRecoversItem1()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(
            corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var tupleType = new TupleType(compilation, [intType, intType], default);

        // Exact-match scalar cast: `(int)(pair)` -> `pair.Item1`.
        var pair1 = new IdentifierExpression("pair");
        pair1.AddAnnotation(new ResolveResult(tupleType));
        var cast1 = new CastExpression(new PrimitiveType("int"), new ParenthesizedExpression(pair1));

        // Different-width scalar cast: `(long)(pair)` -> `(long)pair.Item1`.
        var pair2 = new IdentifierExpression("pair");
        pair2.AddAnnotation(new ResolveResult(tupleType));
        var cast2 = new CastExpression(new PrimitiveType("long"), new ParenthesizedExpression(pair2));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"), cast1)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"), cast2)));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("a = pair.Item1;", output);
        Assert.Contains("b = (long)pair.Item1;", output);
        Assert.DoesNotContain("(int)", output);
    }

    [Fact]
    public void Apply_AnonymousMethodInObjectCreate_OnlySpellsEmptyParamsForZeroArgDelegate()
    {
        using var pe = new PEFile(typeof(DelegateCtorHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(DelegateCtorHolder));
        var unaryCtor = td.GetConstructors().Single(c => c.Parameters.Count == 1 && c.Parameters[0].Type.TypeArguments.Count == 1);
        var nullaryCtor = td.GetConstructors().Single(c => c.Parameters.Count == 1 && c.Parameters[0].Type.TypeArguments.Count == 0);

        // The current decompiler AST has no empty-parameter-list flag: an empty parameter list
        // always prints as `delegate { … }`, so parenthesization is no longer controllable here.
        var unaryAnon = new AnonymousMethodExpression { Body = new BlockStatement() };
        var unaryOce = new ObjectCreateExpression(new SimpleType(nameof(DelegateCtorHolder)), unaryAnon);
        unaryOce.AddAnnotation(new InvocationResolveResult(null, unaryCtor));

        var nullaryAnon = new AnonymousMethodExpression { Body = new BlockStatement() };
        var nullaryOce = new ObjectCreateExpression(new SimpleType(nameof(DelegateCtorHolder)), nullaryAnon);
        nullaryOce.AddAnnotation(new InvocationResolveResult(null, nullaryCtor));

        var tree = Tree(
            new ExpressionStatement(unaryOce),
            new ExpressionStatement(nullaryOce));

        CompileFixups.Apply(tree);

        // The bare object-create statements are dead stores and Apply may drop them; what matters
        // is that the anonymous methods still render in the parameterless form.
        Assert.Contains("delegate {", unaryAnon.ToString());
        Assert.DoesNotContain("delegate()", unaryAnon.ToString());
        Assert.Contains("delegate {", nullaryAnon.ToString());
    }

    [Fact]
    public void Apply_IteratorFactoryFold_LeavesOrdinaryResultFieldStoreAlone()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(FactoryHolder));
        var getSetting = td.GetMethods(m => m.Name == nameof(FactoryHolder.GetSetting)).Single();

        var call = Invoke("GetSetting", new IdentifierExpression("id"));
        call.AddAnnotation(new InvocationResolveResult(null, getSetting));
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "setting", call);
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("setting"), "id"),
            new IdentifierExpression("id")));

        var tree = Tree(decl, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("GetSetting(id)", output);
        Assert.DoesNotContain("GetSetting(id, id)", output);
        Assert.Contains("setting.id = id", output);
    }

    [Fact]
    public void Apply_IteratorFactoryFold_FoldsMissingArgumentsIntoIteratorFactoryCall()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(FactoryHolder));
        var makeEnumerator = td.GetMethods(m => m.Name == nameof(FactoryHolder.MakeEnumerator)).Single();

        var call = Invoke("MakeEnumerator");
        call.AddAnnotation(new InvocationResolveResult(null, makeEnumerator));
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "routine", call);
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("routine"), "id"),
            new IdentifierExpression("id")));

        var tree = Tree(decl, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("MakeEnumerator(id)", output);
        Assert.DoesNotContain("routine.id = id", output);
    }

    [Fact]
    public void Apply_UnresolvedDelegateWithAsmTargetKeepsAsmProvenance()
    {
        var call = new ObjectCreateExpression(new SimpleType("Callback"),
            new ThisReferenceExpression(),
            new CastExpression(new PrimitiveType("nint"),
                Invoke("Asm", new PrimitiveExpression("vtable[14].method"))));
        var tree = Tree(new ExpressionStatement(Invoke("Register", call)));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Callback>", output);
        Assert.Contains("Asm(\"vtable[14].method\")", output);
        Assert.DoesNotContain("new Callback", output);
    }

    [Fact]
    public void Apply_IteratorFactoryFold_SkipsNativeHousekeepingGuard()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(FactoryHolder));
        var makeEnumerator = td.GetMethods(m => m.Name == nameof(FactoryHolder.MakeEnumerator)).Single();

        var call = Invoke("MakeEnumerator");
        call.AddAnnotation(new InvocationResolveResult(null, makeEnumerator));
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "routine", call);
        var guardBody = new BlockStatement();
        guardBody.Statements.Add(new ExpressionStatement(new IdentifierExpression("routine")));
        var guard = new IfElseStatement
        {
            Condition = new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("int"), Invoke("Asm", new PrimitiveExpression("global_123"))),
                BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
            TrueStatement = guardBody,
        };
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("routine"), "id"),
            new IdentifierExpression("id")));

        var tree = Tree(decl, guard, store);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("MakeEnumerator(id)", output);
        Assert.DoesNotContain("routine.id = id", output);
    }

    [Fact]
    public void RestoreBaseConstructorInitializers_SkipsNativeHousekeepingPrefix()
    {
        var type = new TypeDeclaration { Name = "Derived", ClassType = ClassType.Class };
        var ctor = new ConstructorDeclaration { Name = "Derived", Modifiers = Modifiers.Public };
        ctor.Parameters.Add(new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "x" });
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(Invoke("Stmt", new PrimitiveExpression("native init"))));
        body.Statements.Add(new IfElseStatement
        {
            Condition = new BinaryOperatorExpression(
                new CastExpression(new PrimitiveType("int"), Invoke("Asm", new PrimitiveExpression("global_123"))),
                BinaryOperatorType.InEquality, new PrimitiveExpression(0)),
            TrueStatement = new BlockStatement(),
        });
        var baseCall = new InvocationExpression(new MemberReferenceExpression(new BaseReferenceExpression(), "_ctor"));
        baseCall.Arguments.Add(new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("x")));
        baseCall.Arguments.Add(new NamedArgumentExpression("flag", new PrimitiveExpression(true)));
        body.Statements.Add(new ExpressionStatement(baseCall));
        ctor.Body = body;
        type.Members.Add(ctor);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.RestoreBaseConstructorInitializers(tree);

        var output = Render(tree);
        Assert.Contains(": base(ref x, flag: true)", output);
        Assert.DoesNotContain("_ctor", output);
    }

    [Fact]
    public void RepairErasedArguments_CastsReinterpretedObjectForPointerReceiver()
    {
        InvocationExpression Reinterpret(Expression argument, AstType typeArgument)
        {
            var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Reinterpret");
            target.TypeArguments.Add(typeArgument);
            return new InvocationExpression(target, argument);
        }
        var floatRep = Reinterpret(Invoke("Asm", new PrimitiveExpression("*(V_5 + 0x8)")), new PrimitiveType("float"));
        var objectArg = Reinterpret(floatRep, new PrimitiveType("object"));
        var listType = CollectionType("UnsafeList", new PrimitiveType("int"));
        var receiver = new CastExpression(new ComposedType { BaseType = listType, PointerRank = 1 },
            new IdentifierExpression("list"));
        var call = new InvocationExpression(new PointerReferenceExpression { Target = receiver, MemberName = "Add" });
        call.Arguments.Add(objectArg);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree);

        var output = Render(tree);
        Assert.Contains("Add((int)", output);
        Assert.DoesNotContain("Reinterpret<object>", output);
        Assert.Contains("Asm(\"*(V_5 + 0x8)\")", output);
    }

    [Fact]
    public void RepairErasedArguments_CastsReinterpretedObjectForResolvedGenericPointerReceiver()
    {
        using var pe = new PEFile(typeof(GenericPointerList<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var td = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericPointerList<>));
        var add = td.GetMethods(m => m.Name == nameof(GenericPointerList<int>.Add)).Single();

        InvocationExpression Reinterpret(Expression argument, AstType typeArgument)
        {
            var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Reinterpret");
            target.TypeArguments.Add(typeArgument);
            return new InvocationExpression(target, argument);
        }
        var floatRep = Reinterpret(Invoke("Asm", new PrimitiveExpression("*(V_5 + 0x8)")), new PrimitiveType("float"));
        var objectArg = Reinterpret(floatRep, new PrimitiveType("object"));
        var listType = CollectionType(nameof(GenericPointerList<>), new PrimitiveType("int"));
        var receiver = new CastExpression(new ComposedType { BaseType = listType, PointerRank = 1 },
            new IdentifierExpression("list"));
        var target = new PointerReferenceExpression { Target = receiver, MemberName = "Add" };
        target.AddAnnotation(new MemberResolveResult(null, add));
        var call = new InvocationExpression(target);
        call.Arguments.Add(objectArg);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Add((int)", output);
        Assert.DoesNotContain("Reinterpret<object>", output);
        Assert.Contains("Asm(\"*(V_5 + 0x8)\")", output);
    }

    [Fact]
    public void Apply_DelegateCreationOnTypeParameterCast_KeepsAsmTarget()
    {
        var method = new MethodDeclaration { Name = "Make", ReturnType = new PrimitiveType("void"), Modifiers = Modifiers.Public };
        method.TypeParameters.Add(new TypeParameterDeclaration { Name = "T" });
        var cast = new CastExpression(new SimpleType("T"),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("num")));
        var group = new MemberReferenceExpression(cast, "GetAllObjectsAsyncInternal");
        var oce = new ObjectCreateExpression(new SimpleType("Func"), group);
        method.Body = new BlockStatement();
        method.Body.Statements.Add(new VariableDeclarationStatement(new SimpleType("Func"), "callback", oce));
        var type = new TypeDeclaration { Name = "Holder", ClassType = ClassType.Class };
        type.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Func>", output);
        Assert.Contains("Asm(\"(T)(object)num.GetAllObjectsAsyncInternal\")", output);
        Assert.DoesNotContain("new Func", output);
    }

    [Fact]
    public void Apply_StateMachineBackPointerReadOnInterfaceLocal_UsesThis()
    {
        var machine = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Class };
        var backPtrField = new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Machine"),
        };
        backPtrField.Variables.Add(new VariableInitializer("__4__this"));
        machine.Members.Add(backPtrField);
        var method = new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Modifiers = Modifiers.Public };
        var body = new BlockStatement();
        var decl = new VariableDeclarationStatement(new SimpleType("IEnumerator"), "routine", new DefaultValueExpression(new SimpleType("IEnumerator")));
        body.Statements.Add(decl);
        body.Statements.Add(new ReturnStatement(new BinaryOperatorExpression(
            new MemberReferenceExpression(new IdentifierExpression("routine"), "__4__this"),
            BinaryOperatorType.InEquality, new NullReferenceExpression())));
        method.Body = body;
        machine.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(machine);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("this.__4__this", output);
        Assert.DoesNotContain("routine.__4__this", output);
    }

    [Fact]
    public void Apply_StateMachineBackPointerReadOnConcreteLocal_StaysOnReceiver()
    {
        var machine = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Class };
        var backPtrField = new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Machine"),
        };
        backPtrField.Variables.Add(new VariableInitializer("__4__this"));
        machine.Members.Add(backPtrField);
        var method = new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Modifiers = Modifiers.Public };
        var body = new BlockStatement();
        var decl = new VariableDeclarationStatement(new SimpleType("Machine"), "other", new DefaultValueExpression(new SimpleType("Machine")));
        body.Statements.Add(decl);
        body.Statements.Add(new ReturnStatement(new BinaryOperatorExpression(
            new MemberReferenceExpression(new IdentifierExpression("other"), "__4__this"),
            BinaryOperatorType.InEquality, new NullReferenceExpression())));
        method.Body = body;
        machine.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(machine);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("other.__4__this", output);
        Assert.DoesNotContain("this.__4__this", output);
    }

    [Fact]
    public void Apply_StateMachineBackPointerReadOnAnnotatedConcreteTarget_UsesDeclaredInterface()
    {
        var machine = new TypeDeclaration { Name = "Machine", ClassType = ClassType.Class };
        var backPtrField = new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Machine"),
        };
        backPtrField.Variables.Add(new VariableInitializer("__4__this"));
        machine.Members.Add(backPtrField);
        var method = new MethodDeclaration { Name = "MoveNext", ReturnType = new PrimitiveType("bool"), Modifiers = Modifiers.Public };
        var body = new BlockStatement();
        body.Statements.Add(new VariableDeclarationStatement(new SimpleType("System.Collections.IEnumerator"), "routine",
            new DefaultValueExpression(new SimpleType("System.Collections.IEnumerator"))));
        var target = new IdentifierExpression("routine");
        // A stale concrete annotation must not hide the interface-typed local declaration.
        using (var pe = new PEFile(typeof(GenericPointerList<>).Assembly.Location))
        {
            var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
            var compilation = new DecompilerTypeSystem(pe, resolver);
            target.AddAnnotation(new ResolveResult(
                compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericHolder<>))));
        }
        body.Statements.Add(new ReturnStatement(new BinaryOperatorExpression(
            new MemberReferenceExpression(target, "__4__this"),
            BinaryOperatorType.InEquality, new NullReferenceExpression())));
        method.Body = body;
        machine.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(machine);

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("this.__4__this", output);
        Assert.DoesNotContain("routine.__4__this", output);
    }

    [Fact]
    public void RepairErasedGenericInference_CastsIntrinsicArgumentToGenericCastArgument()
    {
        var itemType = new SimpleType("Item");
        var poolType = CollectionType("Pool", itemType);
        var receiver = new CastExpression(poolType, new IdentifierExpression("pool"));
        var intrinsic = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Helper"), "Asm"),
            new PrimitiveExpression("*(V_36 + 0x0)"));
        var erased = new CastExpression(new PrimitiveType("object"), intrinsic);
        var call = Invoke("Recycle", receiver, erased);

        var tree = Tree(new ExpressionStatement(call));
        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Item>", output);
        Assert.Contains("Asm(\"*(V_36 + 0x0)\"))", output);
        Assert.DoesNotContain("(object)Helper.Asm", output);
    }

    [Fact]
    public void RepairErasedGenericInference_HandlesErasedObjectTypeArgument()
    {
        var itemType = new SimpleType("Item");
        var poolType = CollectionType("Pool", itemType);
        var receiver = new CastExpression(poolType, new IdentifierExpression("pool"));
        var intrinsic = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Helper"), "Asm"),
            new PrimitiveExpression("*(V_36 + 0x0)"));
        var erased = new CastExpression(new PrimitiveType("object"), intrinsic);
        var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Recycle");
        target.TypeArguments.Add(new PrimitiveType("object"));
        var call = new InvocationExpression(target, receiver, erased);

        var tree = Tree(new ExpressionStatement(call));
        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<Item>", output);
        Assert.DoesNotContain("(object)Helper.Asm", output);
    }

    [Fact]
    public void ApplyLateCleanups_RetargetsInterfaceLocalToStateMachineType()
    {
        var tree = new SyntaxTree();
        var target = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Modifiers = Modifiers.Static };
        var body = new BlockStatement();
        var castType = new SimpleType("RoutineHolder");
        var declaredType = new SimpleType("System.Collections.IEnumerator");
        var init = new InvocationExpression(
            new MemberReferenceExpression(new ParenthesizedExpression(new CastExpression(castType, new IdentifierExpression("obj"))), "MakeRoutine"));
        var decl = new VariableDeclarationStatement(declaredType, "routine", init);
        body.Statements.Add(decl);
        body.Statements.Add(new ExpressionStatement(new MemberReferenceExpression(new IdentifierExpression("routine"), "__4__this")));
        body.Statements.Add(new ExpressionStatement(new MemberReferenceExpression(new IdentifierExpression("routine"), "format")));
        method.Body = body;
        target.Members.Add(method);
        tree.Members.Add(target);

        using var pe = new PEFile(typeof(GenericHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(RoutineHolder));
        var enumeratorDef = compilation.FindType(new FullTypeName("System.Collections.IEnumerator"));
        castType.AddAnnotation(new TypeResolveResult(holderDef));
        declaredType.AddAnnotation(new TypeResolveResult(enumeratorDef));

        CompileFixups.ApplyLateCleanups(tree, compilation);

        var output = Render(tree);
        Assert.Contains("_MakeRoutine_d__0", output);
        Assert.DoesNotContain("System.Collections.IEnumerator routine", output);
        Assert.Contains("routine.__4__this", output);
        Assert.Contains("routine.format", output);
    }

    [Fact]
    public void UnwrapObjectCastsInRelationalComparisons_RemovesBoxingCast()
    {
        var left = new CastExpression(new PrimitiveType("object"), new IdentifierExpression("distance"));
        var right = new IdentifierExpression("range");
        var condition = new BinaryOperatorExpression(left, BinaryOperatorType.LessThanOrEqual, right);
        var body = new BlockStatement();
        body.Statements.Add(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"),
            AssignmentOperatorType.Assign, new PrimitiveExpression(1))));
        var tree = Tree(new IfElseStatement { Condition = condition, TrueStatement = body });

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("if (distance <= range)", output);
        Assert.DoesNotContain("(object)distance", output);
    }

    [Fact]
    public void FixNumericReferenceCasts_ReinterpretsErasedAsOnNumericEscape()
    {
        var target = new MemberReferenceExpression(new IdentifierExpression("Helper"), "Reinterpret");
        target.TypeArguments.Add(new PrimitiveType("double"));
        var reinterp = new InvocationExpression(target,
            Invoke("Asm", new PrimitiveExpression("*(V_36 + 0x20)")));
        var asExpr = new AsExpression(reinterp, new SimpleType("IObjPooled"));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
            AssignmentOperatorType.Assign, asExpr)));

        CompileFixups.FixNumericReferenceCasts(tree);

        var output = Render(tree);
        Assert.Contains("Reinterpret<IObjPooled>", output);
        Assert.Contains("Reinterpret<double>(Helper.Asm", output);
        Assert.DoesNotContain(" as IObjPooled", output);
    }

    [Fact]
    public void FixNumericReferenceCasts_ReinterpretsUnconvertibleAsOnBoxedValue()
    {
        // `((object)value) as IDisposable` where the value's resolved type implements
        // nothing convertible (CS0039): the boxing cast proves nothing, so the pass
        // resolves through it and reinterprets instead of emitting the invalid `as`.
        using var pe = new PEFile(typeof(GenericHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var int32 = compilation.FindType(KnownTypeCode.Int32);
        var disposable = compilation.FindType(KnownTypeCode.IDisposable);

        var inner = new IdentifierExpression("value");
        inner.AddAnnotation(new ResolveResult(int32));
        var boxed = new CastExpression(new PrimitiveType("object"), inner);
        boxed.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var asExpr = new AsExpression(boxed, new SimpleType("IDisposable"));
        asExpr.AddAnnotation(new TypeResolveResult(disposable));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("target"),
            AssignmentOperatorType.Assign, asExpr)));

        CompileFixups.FixNumericReferenceCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Reinterpret<IDisposable>", output);
        Assert.DoesNotContain(" as IDisposable", output);
    }

    [Fact]
    public void RetargetUnboundParameterCasts_KeepsResolvedCastTypeAndRetargetsLeakedTypeParameter()
    {
        using var pe = new PEFile(typeof(GenericHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var plainResult = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(PlainResult));
        var holderTd = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericHolder<>));
        var leakedParam = holderTd.TypeParameters[0];

        // A real cast type (`(PlainResult)value`) assigned to an object slot must keep its cast.
        var realCastType = new SimpleType(nameof(PlainResult));
        realCastType.AddAnnotation(new TypeResolveResult(plainResult));
        var target = new IdentifierExpression("target");
        target.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var realAssign = new AssignmentExpression(target,
            new CastExpression(realCastType, new IdentifierExpression("value")));

        // A cast to a shared generic body's type parameter that the enclosing declaration does not
        // declare (a closed instantiation) is retargeted to the assignment target's type.
        var leakedCastType = new SimpleType("TLeak");
        leakedCastType.AddAnnotation(new TypeResolveResult(leakedParam));
        var slot = new IdentifierExpression("slot");
        slot.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Int32)));
        var leakedAssign = new AssignmentExpression(slot,
            new CastExpression(leakedCastType, new PrimitiveExpression(0)));

        var tree = Tree(
            new ExpressionStatement(realAssign),
            new ExpressionStatement(leakedAssign));

        CompileFixups.RetargetUnboundParameterCasts(tree, compilation);

        var output = Render(tree);
        Assert.Contains("target = (PlainResult)value;", output);
        Assert.Contains("slot = (int)0;", output);
        Assert.DoesNotContain("TLeak", output);
    }

    [Fact]
    public void CastsNarrowIntegralAssignmentsFromLongValues()
    {
        var callNative = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "CallNative"),
            new PrimitiveExpression("indirect@FF"));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "num", new PrimitiveExpression(0)),
            new VariableDeclarationStatement(new PrimitiveType("long"), "total", new PrimitiveExpression(0L)),
            new VariableDeclarationStatement(new PrimitiveType("long"), "wide", new PrimitiveExpression(0L)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, new PrimitiveExpression(0L))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, new PrimitiveExpression(5245157857653001032L))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, new IdentifierExpression("total"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("num"),
                AssignmentOperatorType.Assign, callNative)));

        ErasedCollectionRepairs.CastNarrowIntegralAssignments(tree);

        var output = Render(tree);
        Assert.Contains("num = (int)0L;", output);
        Assert.Contains("num = unchecked((int)5245157857653001032L);", output);
        Assert.Contains("num = (int)total;", output);
        Assert.Contains("num = (int)NativeIntrinsics.CallNative(\"indirect@FF\");", output);
        Assert.Contains("long wide = 0L;", output);
        Assert.DoesNotContain("long wide = (int)", output);
    }

    [Fact]
    public void CastsNarrowIntegralAssignmentEvenWhenTheLeftNodeCarriesAStaleWideAnnotation()
    {
        using var pe = new PEFile(typeof(FactoryHolder).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var int64 = compilation.FindType(KnownTypeCode.Int64);
        var left = new IdentifierExpression("staleNum");
        left.AddAnnotation(new ResolveResult(int64));
        var assign = new AssignmentExpression(left,
            AssignmentOperatorType.Assign, new PrimitiveExpression(1L));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "staleNum", new PrimitiveExpression(0)),
            new ExpressionStatement(assign));

        ErasedCollectionRepairs.CastNarrowIntegralAssignments(tree);

        Assert.Contains("staleNum = (int)1L;", Render(tree));
    }

    [Fact]
    public void CastsDictionaryMembersOnErasedObjectReceiversFromSurroundingCollectionCast()
    {
        var values = new MemberReferenceExpression(new IdentifierExpression("obj"), "Values");
        var erased = new CastExpression(new PrimitiveType("object"), values);
        var keyCollectionCast = new CastExpression(KeyCollectionType(), erased);
        var count = new MemberReferenceExpression(keyCollectionCast, "Count");
        var keys = new MemberReferenceExpression(new IdentifierExpression("other"), "Keys");
        var otherErased = new CastExpression(new PrimitiveType("object"), keys);
        var otherCast = new CastExpression(KeyCollectionType(), otherErased);
        var plain = new MemberReferenceExpression(new IdentifierExpression("plain"), "Values");
        var nested = new MemberReferenceExpression(new IdentifierExpression("nested"), "Values");
        var unrelatedCast = new CastExpression(KeyCollectionType(),
            new InvocationExpression(new IdentifierExpression("Wrap"), nested));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "other", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "plain", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "nested", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
                AssignmentOperatorType.Assign, count)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
                AssignmentOperatorType.Assign, otherCast)),
            new ExpressionStatement(unrelatedCast),
            new ExpressionStatement(plain));

        ErasedCollectionRepairs.FixErasedDictionaryMemberAccess(tree);

        var output = Render(tree);
        Assert.True(output.Contains("((Dictionary<string, object>)obj).Values"), output);
        Assert.Contains("((Dictionary<string, object>)other).Keys", output);
        Assert.Contains("plain.Values;", output);
        Assert.Contains("(Dictionary<string, object>.KeyCollection)Wrap(nested.Values)", output);
        Assert.DoesNotContain("((Dictionary<string, object>)nested)", output);
        Assert.DoesNotContain("((Dictionary<string, object>)plain)", output);
    }

    [Fact]
    public void ApplyEarlyRepairsDictionaryMembersAndCollectionMismatchesTogether()
    {
        var values = new MemberReferenceExpression(new IdentifierExpression("obj"), "Values");
        var erased = new CastExpression(new PrimitiveType("object"), values);
        var keyCollectionCast = new CastExpression(KeyCollectionType(), erased);
        var count = new MemberReferenceExpression(keyCollectionCast, "Count");
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj", new NullReferenceExpression()),
            new VariableDeclarationStatement(CollectionType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object")), "dictionary2", new NullReferenceExpression()),
            new VariableDeclarationStatement(CollectionType("List", new PrimitiveType("object")), "list2", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("value"),
                AssignmentOperatorType.Assign, count)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("list2"),
                AssignmentOperatorType.Assign, new IdentifierExpression("dictionary2"))));

        ErasedCollectionRepairs.ApplyEarly(tree);

        var output = Render(tree);
        Assert.Contains("((Dictionary<string, object>)obj).Values", output);
        Assert.Contains("list2 = (List<object>)((object)dictionary2);", output);
    }

    [Fact]
    public void CastsIncompatibleCollectionAssignmentsReturnsAndInitializersThroughObject()
    {
        var tree = Tree(
            new VariableDeclarationStatement(CollectionType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object")), "dictionary2", new NullReferenceExpression()),
            new VariableDeclarationStatement(CollectionType("List", new PrimitiveType("object")), "list2", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("object"), "plain", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("list2"),
                AssignmentOperatorType.Assign, new IdentifierExpression("dictionary2"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("list2"),
                AssignmentOperatorType.Assign, new IdentifierExpression("list2"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("plain"),
                AssignmentOperatorType.Assign, new IdentifierExpression("dictionary2"))),
            new ReturnStatement(new IdentifierExpression("dictionary2")));
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.ReturnType = CollectionType("List", new PrimitiveType("object"));

        ErasedCollectionRepairs.CastIncompatibleCollectionMismatches(tree);

        var output = Render(tree);
        Assert.Contains("list2 = (List<object>)((object)dictionary2);", output);
        Assert.Contains("return (List<object>)((object)dictionary2);", output);
        Assert.Contains("list2 = list2;", output);
        Assert.Contains("plain = dictionary2;", output);
    }

    [Fact]
    public void CastIncompatibleCollectionMismatchesLeavesLambdaReturnAlone()
    {
        var lambda = new LambdaExpression
        {
            Body = new BlockStatement
            {
                new ReturnStatement(new IdentifierExpression("dictionary2")),
            },
        };
        var tree = Tree(
            new VariableDeclarationStatement(CollectionType("Dictionary", new PrimitiveType("string"), new PrimitiveType("object")), "dictionary2", new NullReferenceExpression()),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("callback"),
                AssignmentOperatorType.Assign, lambda)));
        var method = (MethodDeclaration)((TypeDeclaration)tree.Members.First()).Members.First();
        method.ReturnType = CollectionType("List", new PrimitiveType("object"));

        ErasedCollectionRepairs.CastIncompatibleCollectionMismatches(tree);

        var output = Render(tree);
        Assert.Contains("return dictionary2;", output);
        Assert.DoesNotContain("(List<object>)((object)dictionary2)", output);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesPrimitiveAndGenericTypeArguments()
    {
        using var corePe = new PEFile(typeof(object).Assembly.Location);
        var coreResolver = new UniversalAssemblyResolver(corePe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(corePe, coreResolver);

        var primitive = CompileFixups.TypeFromPrinted(new PrimitiveType("int"), compilation, "");
        Assert.NotNull(primitive);
        Assert.True(primitive!.IsKnownType(KnownTypeCode.Int32));

        var listAst = CollectionType("List", new PrimitiveType("int"));
        var tree = Tree(new VariableDeclarationStatement(listAst, "items", new NullReferenceExpression()));
        tree.Members.Add(new UsingDeclaration("System.Collections.Generic"));
        var resolved = CompileFixups.TypeFromPrinted(listAst, compilation, "");
        Assert.IsType<ParameterizedType>(resolved);
        Assert.True(((ParameterizedType)resolved!).TypeArguments.Single().IsKnownType(KnownTypeCode.Int32));
    }

    [Fact]
    public void RepairErasedArguments_NamedContainerInfersGenericArgumentsAndDropsErasedWrappers()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var insert = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.TryInsert)).Single();
        var stringType = compilation.FindType(KnownTypeCode.String);
        var sbDef = compilation.FindType(new FullTypeName("System.Text.StringBuilder")).GetDefinition()!;
        var dictDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "Dictionary", 2)).GetDefinition()!;
        var dictType = new ParameterizedType(dictDef, [stringType, sbDef]);

        var dictId = new IdentifierExpression("dict");
        dictId.AddAnnotation(new ResolveResult(dictType));
        var keyId = new IdentifierExpression("key");
        keyId.AddAnnotation(new ResolveResult(stringType));
        var valueId = new IdentifierExpression("value");
        valueId.AddAnnotation(new ResolveResult(sbDef));
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("ErasedArgumentsFixture")), "TryInsert");
        target.AddAnnotation(new MemberResolveResult(null, insert));
        var call = new InvocationExpression(target,
            Named("dict", dictId),
            Named("key", new CastExpression(new PrimitiveType("object"), keyId)),
            Named("value", new CastExpression(new PrimitiveType("object"), valueId)),
            Named("behavior", new PrimitiveExpression(false)));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("TryInsert(", output);
        Assert.DoesNotContain("(object)key", output);
        Assert.DoesNotContain("(object)value", output);
        Assert.Contains("key:", output);
        Assert.Contains("value:", output);
    }

    [Fact]
    public void RepairErasedArguments_ResolvesPointerFieldReceiverAndCastsErasedArgument()
    {
        using var pe = new PEFile(typeof(ErasedPointerFieldFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType(nameof(ErasedPointerFieldFixture)), "holder", new NullReferenceExpression()),
                new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(1)),
                new ExpressionStatement(new InvocationExpression(
                    new PointerReferenceExpression
                    {
                        Target = new MemberReferenceExpression(new IdentifierExpression("holder"), "items"),
                        MemberName = "Add",
                    },
                    new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")))),
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("items->Add(", output);
        Assert.DoesNotContain("(object)value", output);
    }

    [Fact]
    public void RepairErasedArguments_AlignsSharedUnsafeAsTypeArgumentsOnReceiver()
    {
        AstType Generic(string name, params AstType[] args) => CollectionType(name, args);
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(Generic("NativeMap", new PrimitiveType("int"), new PrimitiveType("long")));
        asTarget.TypeArguments.Add(Generic("SharedMap", new PrimitiveType("int"), new PrimitiveType("int")));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("ptr")));
        var call = new InvocationExpression(new MemberReferenceExpression(asInvocation, "Add"),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("key")));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree);

        var output = Render(tree);
        Assert.Contains("Unsafe.As<NativeMap<int, long>, SharedMap<int, long>>", output);
        Assert.DoesNotContain("SharedMap<int, int>", output);
        Assert.DoesNotContain("(object)key", output);
    }

    [Fact]
    public void RepairErasedArguments_KeepsNonReceiverUnsafeAsAlone()
    {
        AstType Generic(string name, params AstType[] args) => CollectionType(name, args);
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(Generic("NativeMap", new PrimitiveType("int"), new PrimitiveType("long")));
        asTarget.TypeArguments.Add(Generic("SharedMap", new PrimitiveType("int"), new PrimitiveType("int")));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("ptr")));
        var tree = Tree(new VariableDeclarationStatement(new SimpleType("var"), "map", asInvocation));

        CompileFixups.RepairErasedArguments(tree);

        Assert.Contains("Unsafe.As<NativeMap<int, long>, SharedMap<int, int>>", Render(tree));
    }

    [Fact]
    public void RepairErasedArguments_SetsUnsafeAsFromTypeFromRefArgument()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        var arg = new IdentifierExpression("value");
        arg.AddAnnotation(new ResolveResult(intType));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, arg));
        var call = new InvocationExpression(new MemberReferenceExpression(asInvocation, "Add"),
            new IdentifierExpression("key"));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Unsafe.As<int, object>", output);
        Assert.DoesNotContain("Unsafe.As<object, object>", output);
    }

    [Fact]
    public void RepairErasedArguments_SetsUnsafeAsFromTypeFromReinterpretMemberAccess()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var accessorDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name.StartsWith("AccessorFixture"));
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var accessorInt = new ParameterizedType(accessorDef, [intType]);

        // Corpus shape: Unsafe.As<object, object>(ref Reinterpret<AccessorFixture<int>>(Asm(...)).Value)
        // The only witness candidates are the Reinterpret type argument's annotation
        // and (unannotated) member symbol; the member access itself carries nothing.
        var reinterpretTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        var accessorAst = CollectionType("AccessorFixture", new PrimitiveType("int"));
        accessorAst.AddAnnotation(new TypeResolveResult(accessorInt));
        reinterpretTarget.TypeArguments.Add(accessorAst);
        var asmTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm");
        var reinterpretCall = new InvocationExpression(reinterpretTarget,
            new InvocationExpression(asmTarget, new PrimitiveExpression("stack[0x0]")));
        var valueAccess = new MemberReferenceExpression(reinterpretCall, "Value");
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, valueAccess));
        var assignment = new AssignmentExpression(asInvocation, new IdentifierExpression("someValue"));
        var tree = Tree(new ExpressionStatement(assignment));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Unsafe.As<int, object>", output);
        Assert.DoesNotContain("Unsafe.As<object, object>", output);
    }

    [Fact]
    public void RepairErasedArguments_SetsUnsafeAsFromTypeFromPrintedReinterpretTypeArgument()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        // Same corpus shape, but the Reinterpret type argument carries no
        // TypeResolveResult annotation — only the printed type node exists.
        // The printed name is fully qualified, as the lifter emits it.
        var reinterpretTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        var printedAccessor = CollectionType("Il2CppStudio.Tests.AccessorFixture", new PrimitiveType("int"));
        reinterpretTarget.TypeArguments.Add(printedAccessor);
        var asmTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm");
        var reinterpretCall = new InvocationExpression(reinterpretTarget,
            new InvocationExpression(asmTarget, new PrimitiveExpression("stack[0x0]")));
        var valueAccess = new MemberReferenceExpression(reinterpretCall, "Value");
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, valueAccess));
        var assignment = new AssignmentExpression(asInvocation, new IdentifierExpression("someValue"));
        var tree = Tree(new ExpressionStatement(assignment));
        tree.Members.Add(new UsingDeclaration("Il2CppStudio.Tests"));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Unsafe.As<int, object>", output);
        Assert.DoesNotContain("Unsafe.As<object, object>", output);
    }

    [Fact]
    public void RepairErasedArguments_KeepsUnsafeAsFromTypeWhenRefArgumentErased()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var asTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        asTarget.TypeArguments.Add(new PrimitiveType("object"));
        var arg = new IdentifierExpression("value");
        arg.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var asInvocation = new InvocationExpression(asTarget,
            new DirectionExpression(FieldDirection.Ref, arg));
        var call = new InvocationExpression(new MemberReferenceExpression(asInvocation, "Add"),
            new IdentifierExpression("key"));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        Assert.Contains("Unsafe.As<object, object>", Render(tree));
    }

    [Fact]
    public void RepairErasedArguments_ResolvesActualCarrierMemberTypeAndGuardsUnsafeTarget()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var pairDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name.StartsWith("PairFixture"));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var pairInst = new ParameterizedType(pairDef, [stringType, intType]);

        SyntaxTree BuildCall(string targetTypeName, string memberName, bool annotateCarrier, IType? carrierAnnotation = null)
        {
            var reTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
            var carrierAst = CollectionType(
                annotateCarrier ? "PairFixture" : "Il2CppStudio.Tests.PairFixture",
                new PrimitiveType("string"),
                new PrimitiveType("int"));
            if (annotateCarrier)
                carrierAst.AddAnnotation(new TypeResolveResult(carrierAnnotation ?? pairInst));
            reTarget.TypeArguments.Add(carrierAst);
            var reCall = new InvocationExpression(reTarget, new IdentifierExpression("raw"));
            var memberAccess = new MemberReferenceExpression(reCall, memberName);
            var asTarget = new MemberReferenceExpression(new IdentifierExpression(targetTypeName), "As");
            asTarget.TypeArguments.Add(new PrimitiveType("object"));
            asTarget.TypeArguments.Add(new PrimitiveType("object"));
            var asCall = new InvocationExpression(asTarget, new DirectionExpression(FieldDirection.Ref, memberAccess));
            var tree = Tree(new ExpressionStatement(new AssignmentExpression(asCall, new IdentifierExpression("v"))));
            tree.Members.Add(new UsingDeclaration("Il2CppStudio.Tests"));
            return tree;
        }

        // Concrete non-T0 member (Count: int) on PairFixture<string, int> must resolve to int, not string.
        var countTree = BuildCall("Unsafe", "Count", annotateCarrier: true);
        CompileFixups.RepairErasedArguments(countTree, compilation);
        Assert.Contains("Unsafe.As<int, object>", Render(countTree));
        Assert.DoesNotContain("Unsafe.As<string, object>", Render(countTree));

        // Second type parameter member (Second: T2) on PairFixture<string, int> must resolve to int, not string.
        var secondTree = BuildCall("Unsafe", "Second", annotateCarrier: true);
        CompileFixups.RepairErasedArguments(secondTree, compilation);
        Assert.Contains("Unsafe.As<int, object>", Render(secondTree));
        Assert.DoesNotContain("Unsafe.As<string, object>", Render(secondTree));

        // Open-definition annotation with printed <string, int> must still substitute T2 (index 1 -> int).
        var openSecondTree = BuildCall("Unsafe", "Second", annotateCarrier: true, carrierAnnotation: pairDef);
        CompileFixups.RepairErasedArguments(openSecondTree, compilation);
        Assert.Contains("Unsafe.As<int, object>", Render(openSecondTree));
        Assert.DoesNotContain("Unsafe.As<string, object>", Render(openSecondTree));

        // Genuinely object-typed member (Obj: object) must NOT fall back to T0 (string).
        var objTree = BuildCall("Unsafe", "Obj", annotateCarrier: true);
        CompileFixups.RepairErasedArguments(objTree, compilation);
        Assert.Contains("Unsafe.As<object, object>", Render(objTree));
        Assert.DoesNotContain("Unsafe.As<string, object>", Render(objTree));

        // Printed-only (unannotated) List<string>._size must resolve to int, not string.
        var listReTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        var listAst = CollectionType("System.Collections.Generic.List", new PrimitiveType("string"));
        listReTarget.TypeArguments.Add(listAst);
        var listSize = new MemberReferenceExpression(new InvocationExpression(listReTarget, new IdentifierExpression("raw")), "_size");
        var listAsTarget = new MemberReferenceExpression(new IdentifierExpression("Unsafe"), "As");
        listAsTarget.TypeArguments.Add(new PrimitiveType("object"));
        listAsTarget.TypeArguments.Add(new PrimitiveType("object"));
        var listTree = Tree(new ExpressionStatement(new AssignmentExpression(
            new InvocationExpression(listAsTarget, new DirectionExpression(FieldDirection.Ref, listSize)),
            new IdentifierExpression("v"))));
        CompileFixups.RepairErasedArguments(listTree, compilation);
        Assert.Contains("Unsafe.As<int, object>", Render(listTree));
        Assert.DoesNotContain("Unsafe.As<string, object>", Render(listTree));

        // Unrelated Helper.As<object, object>(...) must NOT be rewritten.
        var helperTree = BuildCall("Helper", "Second", annotateCarrier: true);
        CompileFixups.RepairErasedArguments(helperTree, compilation);
        Assert.Contains("Helper.As<object, object>", Render(helperTree));
        Assert.DoesNotContain("Helper.As<int, object>", Render(helperTree));
    }

    [Fact]
    public void RepairErasedArguments_RetargetsObjectOutLocalFromMethodParameter()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var tryGet = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.TryGet)).Single();
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("ErasedArgumentsFixture")), "TryGet");
        target.AddAnnotation(new MemberResolveResult(null, tryGet));
        var call = new InvocationExpression(target,
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("key")),
            new DirectionExpression(FieldDirection.Out, new IdentifierExpression("item")));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "item",
                new CastExpression(new PrimitiveType("object"), new NullReferenceExpression())),
            new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("int item = default(int);", output);
        Assert.Contains("out item", output);
        Assert.DoesNotContain("object item", output);
    }

    [Fact]
    public void RepairErasedArguments_KeepsCompatibleCastArgumentForInferredParameter()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var setup = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Setup)).Single();
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType(nameof(ErasedArgumentsFixture))), "Setup");
        target.AddAnnotation(new MemberResolveResult(null, setup));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var items = new IdentifierExpression("items");
        items.AddAnnotation(new ResolveResult(new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.String)])));
        var stringType = compilation.FindType(KnownTypeCode.String);
        var actionDef = compilation.FindType(new TopLevelTypeName("System", "Action", 1)).GetDefinition()!;
        var callbackId = new IdentifierExpression("callback");
        callbackId.AddAnnotation(new ResolveResult(new ParameterizedType(actionDef, [stringType])));
        var callback = new CastExpression(new SimpleType("Action", new PrimitiveType("object")), callbackId);
        var call = new InvocationExpression(target, items, callback);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("(Action<object>)callback", output);
        Assert.DoesNotContain("(Action<string>)callback", output);
    }

    [Fact]
    public void RepairErasedArguments_RetargetsErasedPoolCastFromCompanionInference()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var recycle = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Recycle)).Single();
        var target = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType(nameof(ErasedArgumentsFixture))), "Recycle");
        target.AddAnnotation(new MemberResolveResult(null, recycle));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var stringList = new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.String)]);
        var poolId = new IdentifierExpression("pool_");
        poolId.AddAnnotation(new ResolveResult(new ParameterizedType(listDef, [stringList])));
        var pool = new CastExpression(new SimpleType("List", new SimpleType("List", new PrimitiveType("object"))), poolId);
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(stringList));
        var call = new InvocationExpression(target, pool, value);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("List<string>>)pool_", output);
    }

    [Fact]
    public void ErasedCollectionRepairs_DoesNotInferElementTypeFromRepeatedDeclarationOrder()
    {
        AstType ListOf(AstType element)
        {
            var list = new SimpleType("List");
            list.TypeArguments.Add(element);
            return list;
        }
        Expression DefaultOf(AstType type) => new DefaultValueExpression(type.Clone());
        var method = new MethodDeclaration
        {
            Name = "Deserialize",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(ListOf(new SimpleType("Alpha")), "list", DefaultOf(ListOf(new SimpleType("Alpha")))),
                new VariableDeclarationStatement(ListOf(new SimpleType("Beta")), "list2", DefaultOf(ListOf(new SimpleType("Beta")))),
                new VariableDeclarationStatement(ListOf(new SimpleType("Alpha")), "branch", DefaultOf(ListOf(new SimpleType("Alpha")))),
                new VariableDeclarationStatement(ListOf(new SimpleType("Beta")), "branch2", DefaultOf(ListOf(new SimpleType("Beta")))),
                new VariableDeclarationStatement(ListOf(new PrimitiveType("object")), "value4", DefaultOf(ListOf(new PrimitiveType("object")))),
                new ExpressionStatement(new InvocationExpression(
                    new MemberReferenceExpression(new IdentifierExpression("ListFormatter"), "DeserializePackable"),
                    new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("reader")),
                    new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("value4")))),
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(type);

        ErasedCollectionRepairs.ApplyEarly(tree);

        var output = Render(tree);
        Assert.Contains("List<object> value4 = default(List<object>);", output);
    }

    [Fact]
    public void RepairErasedArguments_UnwrapsErasedObjectForGenericPointerFieldReceiver()
    {
        using var pe = new PEFile(typeof(ErasedGenericPointerFieldFixture<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderType = CollectionType(nameof(ErasedGenericPointerFieldFixture<>), new PrimitiveType("int"));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var erasedFieldType = new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.Object)]);
        var staleMember = new MemberReferenceExpression(new IdentifierExpression("holder"), "items");
        staleMember.AddAnnotation(new ResolveResult(erasedFieldType));
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(holderType, "holder", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(1)),
            new ExpressionStatement(new InvocationExpression(
                new PointerReferenceExpression
                {
                    Target = staleMember,
                    MemberName = "Add",
                },
                new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")))),
        };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("items->Add((int)value)", output);
        Assert.DoesNotContain("(object)value", output);
    }

    [Fact]
    public void RepairErasedArguments_UnwrapsErasedArgumentsAndNullForStaticGenericMap()
    {
        using var pe = new PEFile(typeof(ErasedGenericStaticMapFixture<,>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var mapType = CollectionType(nameof(ErasedGenericStaticMapFixture<,>), new PrimitiveType("int"), new PrimitiveType("int"));
        var target = new MemberReferenceExpression(new TypeReferenceExpression(mapType), "TryAdd");
        var call = new InvocationExpression(target,
            Named("item", new CastExpression(new PrimitiveType("object"), new NullReferenceExpression())),
            Named("key", new CastExpression(new PrimitiveType("object"), new IdentifierExpression("key"))));
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new PrimitiveType("int"), "key", new PrimitiveExpression(1)),
                new ExpressionStatement(call),
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("TryAdd(item: default(int), key: (int)key)", output);
        Assert.DoesNotContain("(object)key", output);
    }

    [Theory]
    [InlineData("!0")]
    [InlineData("_0")]
    public void RepairErasedArguments_KeepsArrayOfLeakedPlaceholderInsideReinterpret(string placeholder)
    {
        using var pe = new PEFile(typeof(GenericPointerList<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var def = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(GenericPointerList<>));
        var receiverType = new ParameterizedType(def, new[] { compilation.FindType(KnownTypeCode.Int32) });
        var receiver = new IdentifierExpression("helper");
        receiver.AddAnnotation(new ResolveResult(receiverType));

        var arrayType = new ComposedType { BaseType = new SimpleType(placeholder), ArraySpecifiers = { new ArraySpecifier() } };
        var wrapperTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        wrapperTarget.TypeArguments.Add(arrayType);
        var wrapper = new InvocationExpression(wrapperTarget,
            Invoke("Asm", new PrimitiveExpression("*(V_46 + 0x10)")));
        var call = new InvocationExpression(new MemberReferenceExpression(receiver, "Sort"));
        call.Arguments.Add(wrapper);
        call.Arguments.Add(new PrimitiveExpression(0));
        call.Arguments.Add(new PrimitiveExpression(1));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains($"Reinterpret<{placeholder}[]>", output);
        Assert.DoesNotContain("(int)NativeIntrinsics.Asm", output);

        CompileFixups.Apply(tree, AstWalk.ScanFlags(tree), null, compilation);
        var finalOutput = Render(tree);
        Assert.Contains("Reinterpret<object[]>", finalOutput);
        Assert.DoesNotContain("Reinterpret<object>(", finalOutput);
        Assert.DoesNotContain($"({placeholder})NativeIntrinsics.Asm", finalOutput);
    }

    [Fact]
    public void RepairErasedArguments_UnwrapsLeakedPlaceholderReinterpretWrapper()
    {
        using var pe = new PEFile(typeof(ErasedGenericPointerFieldFixture<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderType = CollectionType(nameof(ErasedGenericPointerFieldFixture<>), new PrimitiveType("int"));
        var wrapper = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        wrapper.TypeArguments.Add(new SimpleType("!0"));
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(holderType, "holder", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(1)),
            new ExpressionStatement(new InvocationExpression(
                new PointerReferenceExpression
                {
                    Target = new MemberReferenceExpression(new IdentifierExpression("holder"), "items"),
                    MemberName = "Add",
                },
                new InvocationExpression(wrapper, new IdentifierExpression("value")))),
        };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("items->Add((int)value)", output);
        Assert.DoesNotContain("Reinterpret", output);
    }

    [Fact]
    public void RepairErasedArguments_UnwrapsErasedObjectForGenericInParameterReceiver()
    {
        using var pe = new PEFile(typeof(ErasedGenericInListHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var holderType = CollectionType(nameof(ErasedGenericInListHolder<>), new PrimitiveType("int"));
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(holderType, "holder", new NullReferenceExpression()),
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(1)),
            new ExpressionStatement(new InvocationExpression(
                new PointerReferenceExpression
                {
                    Target = new MemberReferenceExpression(new IdentifierExpression("holder"), "items"),
                    MemberName = "Add",
                },
                new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")))),
        };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("items->Add((int)value)", output);
        Assert.DoesNotContain("(object)value", output);
    }

    [Fact]
    public void RepairErasedArguments_ExtractsSingleFieldStructForErasedGenericArgument()
    {
        using var pe = new PEFile(typeof(ErasedBoxedStructCallFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        AstType Dotted(string value)
        {
            AstType type = new SimpleType("Il2CppStudio");
            foreach (var part in value.Split('.')) type = new MemberType { Target = type, MemberName = part };
            return type;
        }
        var infoType = Dotted("Tests.ErasedBoxedStructCallFixture.IdInfo");
        var target = new MemberReferenceExpression(
            new TypeReferenceExpression(new SimpleType(nameof(ErasedBoxedStructCallFixture))), "Convert");
        target.TypeArguments.Add(new PrimitiveType("int"));
        var call = new InvocationExpression(target, new CastExpression(new PrimitiveType("object"), new IdentifierExpression("info")));
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("long"),
            Body = new BlockStatement { Statements = { new ExpressionStatement(call) } },
        };
        method.Parameters.Add(new ParameterDeclaration { Type = infoType, Name = "info" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Convert<int>(info.Id)", output);
        Assert.DoesNotContain("(object)info", output);
    }

    [Fact]
    public void RepairErasedArguments_ExtractsLeadingFieldForBoxedMultiFieldStruct()
    {
        using var pe = new PEFile(typeof(ErasedBoxedStructCallFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        AstType Dotted(string value)
        {
            AstType type = new SimpleType("Il2CppStudio");
            foreach (var part in value.Split('.')) type = new MemberType { Target = type, MemberName = part };
            return type;
        }
        var infoType = Dotted("Tests.ErasedBoxedStructCallFixture.MultiFieldInfo");
        var target = new MemberReferenceExpression(
            new TypeReferenceExpression(new SimpleType(nameof(ErasedBoxedStructCallFixture))), "Convert");
        target.TypeArguments.Add(new PrimitiveType("int"));
        var call = new InvocationExpression(target, new CastExpression(new PrimitiveType("object"), new IdentifierExpression("info")));
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("long"),
            Body = new BlockStatement { Statements = { new ExpressionStatement(call) } },
        };
        method.Parameters.Add(new ParameterDeclaration { Type = infoType, Name = "info" });
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("Convert<int>(info.Value)", output);
        Assert.DoesNotContain("(object)info", output);
    }

    [Fact]
    public void CompileFixups_MaterializesDefaultRefMemberTargetForRefArgument()
    {
        var defaultRef = new DefaultValueExpression(new ComposedType
        {
            HasRefSpecifier = true,
            BaseType = new SimpleType("RefDefaultState"),
        });
        var member = new MemberReferenceExpression(defaultRef, "Field");
        var call = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("Helper"), "Take"),
            new DirectionExpression(FieldDirection.Ref, member));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairDefaultRefValueTargets(tree);

        var output = Render(tree);
        Assert.Contains("RefDefaultState __defaultRef1 = default(RefDefaultState);", output);
        Assert.Contains("ref __defaultRef1.Field", output);
        Assert.DoesNotContain("default(ref", output);
    }

    [Theory]
    [InlineData(true, false, false)]
    [InlineData(true, true, false)]
    [InlineData(false, true, false)]
    [InlineData(false, false, false)]
    [InlineData(true, false, true)]
    public void ReinterpretFixups_PreservesSpanDataAndRequiresAnExactTypeMatch(bool sameType, bool boxed, bool unrelated)
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var spanType = CollectionType("ReadOnlySpan", new PrimitiveType("byte"));
        spanType.AddAnnotation(new TypeResolveResult(compilation.FindType(typeof(ReadOnlySpan<byte>))));
        var value = new IdentifierExpression("readOnlySpan");
        value.AddAnnotation(new ResolveResult(compilation.FindType(sameType ? typeof(ReadOnlySpan<byte>) : typeof(ReadOnlySpan<char>))));
        Expression argument = boxed ? new CastExpression(new PrimitiveType("object"), value) : value;
        var reinterpret = NativeIntrinsicsAst.Reinterpret(spanType, argument);
        if (unrelated) ((MemberReferenceExpression)reinterpret.Target).Target = new IdentifierExpression("Other");
        var copyTarget = new MemberReferenceExpression(reinterpret, "CopyTo");
        var call = new InvocationExpression(copyTarget, new IdentifierExpression("destination"));
        var tree = Tree(new ExpressionStatement(call));

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("default(ReadOnlySpan<byte>)", output);
        if (sameType && !unrelated) Assert.Same(value, copyTarget.Target);
        else Assert.Same(reinterpret, copyTarget.Target);
    }

    [Fact]
    public void ReinterpretFixups_LeavesUnprovenRefLikeMemberAccessVisible()
    {
        var spanType = CollectionType("ReadOnlySpan", new PrimitiveType("char"));
        var segments = new TypeDeclaration { Name = "SpanSegments", ClassType = ClassType.Struct };
        segments.Members.Add(new PropertyDeclaration
        {
            Name = "First",
            ReturnType = spanType.Clone(),
            Getter = new Accessor { Body = new BlockStatement { new ReturnStatement(new IdentifierExpression("m_First")) } },
        });
        var target = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        target.TypeArguments.Add(new PrimitiveType("IntPtr"));
        var call = new InvocationExpression(target, new MemberReferenceExpression(new IdentifierExpression("spanSegments"), "First"));
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("SpanSegments"), "spanSegments", new DefaultValueExpression(new SimpleType("SpanSegments"))),
                new ExpressionStatement(call),
            },
        };
        var owner = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        owner.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(segments);
        tree.Members.Add(owner);

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.DoesNotContain("default(IntPtr)", output);
        Assert.Contains("Reinterpret<IntPtr>(spanSegments.First)", output);
    }

    [Fact]
    public void ReinterpretFixups_NumericLoadOfSpanStaysVisibleNotDefault()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var spanValue = new IdentifierExpression("span");
        spanValue.AddAnnotation(new ResolveResult(compilation.FindType(typeof(ReadOnlySpan<byte>))));
        var argument = new CastExpression(new PrimitiveType("object"), spanValue);
        var target = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        target.TypeArguments.Add(new PrimitiveType("long"));
        var reinterpret = new InvocationExpression(target, argument);
        var call = new InvocationExpression(new IdentifierExpression("CallNative"), reinterpret);
        var tree = Tree(new ExpressionStatement(call));

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        // A span carries a reference and a length, not a single pointer field: no field read
        // is proven, so the conversion stays visible instead of becoming a fabricated
        // default. The lifter no longer boxes such values for native calls.
        Assert.DoesNotContain("default(long)", output);
        Assert.Contains("Reinterpret<long>((object)span)", output);
    }

    [Fact]
    public void ReinterpretFixups_ByRefRefLikeParameterReadsAsAddress()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var spanAst = new SimpleType("ReadOnlySpan<byte>");
        spanAst.AddAnnotation(new TypeResolveResult(compilation.FindType(typeof(ReadOnlySpan<byte>))));
        var method = new MethodDeclaration
        {
            Name = "Serialize",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement(),
        };
        method.Parameters.Add(new ParameterDeclaration
        {
            Type = spanAst,
            Name = "writer",
            ParameterModifier = ReferenceKind.Ref,
        });
        var writerValue = new IdentifierExpression("writer");
        var target = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        target.TypeArguments.Add(new PrimitiveType("long"));
        var reinterpret = new InvocationExpression(target, writerValue);
        var call = new InvocationExpression(new IdentifierExpression("CallNative"), reinterpret);
        method.Body.Statements.Add(new ExpressionStatement(call));
        var owner = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        owner.Members.Add(method);
        var tree = new SyntaxTree();
        tree.Members.Add(owner);

        ReinterpretFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Asm(\"&writer\")", output);
        Assert.DoesNotContain("Reinterpret<long>(writer)", output);
    }

    [Fact]
    public void RepairErasedArguments_KeepsDelegateInferenceWhenTheTypeArgumentIsOmitted()
    {
        using var pe = new PEFile(typeof(ConstrainedWindowFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ConstrainedWindowFixture));
        var concrete = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ConcreteWindowFixture));
        var method = fixture.GetMethods(candidate => candidate.Name == nameof(ConstrainedWindowFixture.OpenInferred)).Single();
        var target = new MemberReferenceExpression(new IdentifierExpression("windowCore"), method.Name);
        target.AddAnnotation(new MemberResolveResult(null, method.Specialize(new TypeParameterSubstitution(null, [concrete]))));
        var lambda = new LambdaExpression
        {
            Body = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("window"), "Setup")),
        };
        lambda.Parameters.Add(new ParameterDeclaration { Type = new SimpleType(nameof(ConcreteWindowFixture)), Name = "window" });
        lambda.AddAnnotation(new ResolveResult(compilation.FindType(typeof(Action<ConstrainedWindowFixture>))));
        var tree = Tree(new ExpressionStatement(new InvocationExpression(target, lambda)));

        CompileFixups.RepairErasedArguments(tree, compilation);

        Assert.Empty(target.TypeArguments);
        Assert.Contains("(ConcreteWindowFixture window) => window.Setup()", Render(tree));
    }

    [Fact]
    public void RepairErasedArguments_RecoversErasedInstantiationFromLambdaCastWitness()
    {
        using var pe = new PEFile(typeof(ConstrainedWindowFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var windowDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ConstrainedWindowFixture));
        var open = windowDef.GetMethods(m => m.Name == nameof(ConstrainedWindowFixture.Open)).Single();
        var concreteDef = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ConcreteWindowFixture));
        var concreteAst = new SimpleType(nameof(ConcreteWindowFixture));
        concreteAst.AddAnnotation(new TypeResolveResult(concreteDef));

        var nestedCast = new CastExpression(concreteAst, new IdentifierExpression("window"));
        var lambdaBody = new BlockStatement();
        var castInvocation = new InvocationExpression(new MemberReferenceExpression(nestedCast, "Setup"));
        castInvocation.Arguments.Add(new PrimitiveExpression(1));
        lambdaBody.Statements.Add(new ExpressionStatement(castInvocation));
        lambdaBody.Statements.Add(new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Helper"), new PrimitiveExpression(2))));
        var actionAst = new SimpleType("Action<ConstrainedWindowFixture>");
        actionAst.AddAnnotation(new TypeResolveResult(compilation.FindType(typeof(Action<ConstrainedWindowFixture>))));
        var lambdaCast = new CastExpression(actionAst,
            new LambdaExpression { Body = lambdaBody });
        var target = new MemberReferenceExpression(new IdentifierExpression("windowCore"), nameof(ConstrainedWindowFixture.Open));
        target.TypeArguments.Add(new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, open));
        var call = new InvocationExpression(target,
            new PrimitiveExpression("ui/market/market"),
            new PrimitiveExpression("market"),
            new IdentifierExpression("resultCallback"),
            lambdaCast,
            new IdentifierExpression("closeCallback"));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.Apply(tree, AstWalk.ScanFlags(tree), null, compilation);

        var output = Render(tree);
        Assert.Contains("Open<", output);
        Assert.Contains("ConcreteWindowFixture>", output);
        Assert.DoesNotContain("Open<object>", output);
    }

    [Theory]
    [InlineData(0, false, false)]
    [InlineData(1, false, true)]
    [InlineData(2, false, false)]
    [InlineData(1, true, false)]
    public void SharedGenericRecovery_RequiresUniqueLocalWitnessAndUnambiguousOverload(int witnesses, bool overloaded, bool repairs)
    {
        using var pe = new PEFile(typeof(RecoveryComponentApi).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        AstType Dotted(string value)
        {
            AstType type = new SimpleType("Il2CppStudio");
            foreach (var part in value.Split('.')) type = new MemberType { Target = type, MemberName = part };
            return type;
        }
        InvocationExpression Call(string typeArg)
        {
            var target = new MemberReferenceExpression(
                new TypeReferenceExpression(new SimpleType(overloaded ? nameof(RecoveryOverloadedApi) : nameof(RecoveryComponentApi))), "Register");
            target.TypeArguments.Add(typeArg == "object" ? new PrimitiveType("object") : Dotted(typeArg));
            return new InvocationExpression(target);
        }
        var nodeInterface = new SimpleType("IRecoveryNode");
        nodeInterface.TypeArguments.Add(new PrimitiveType("object"));
        var nodeTarget = new MemberReferenceExpression(
            new TypeReferenceExpression(new SimpleType(nameof(RecoveryNodeApi))), "Register");
        nodeTarget.TypeArguments.Add(nodeInterface);
        var body = new BlockStatement
        {
            new ExpressionStatement(Call("Tests.RecoveryComponentBase")),
            new ExpressionStatement(Call("object")),
            new ExpressionStatement(new InvocationExpression(nodeTarget)),
        };
        if (witnesses >= 1)
            body.Statements.Add(new VariableDeclarationStatement(Dotted("Tests.RecoveryComponentImpl"), "one", new NullReferenceExpression()));
        if (witnesses >= 2)
            body.Statements.Add(new VariableDeclarationStatement(Dotted("Tests.RecoveryOtherComponentImpl"), "two", new NullReferenceExpression()));
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        SharedGenericRecovery.Apply(tree, compilation);

        var output = Render(tree);
        Assert.Equal(repairs, output.Contains("Register<global::Il2CppStudio.Tests.RecoveryComponentImpl>()", StringComparison.Ordinal));
        Assert.Equal(!repairs, output.Contains("Register<object>", StringComparison.Ordinal));
        Assert.Contains("IRecoveryNode<object>", output);
    }

    [Fact]
    public void SharedGenericRecovery_ReplacesEachViolatedTypeArgumentIndependently()
    {
        using var pe = new PEFile(typeof(RecoveryDualHolder<,>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        AstType Dotted(string value)
        {
            AstType type = new SimpleType("Il2CppStudio");
            foreach (var part in value.Split('.')) type = new MemberType { Target = type, MemberName = part };
            return type;
        }
        var holderType = new SimpleType("RecoveryDualHolder");
        holderType.TypeArguments.Add(Dotted("Tests.IRecoveryBehaviour"));
        holderType.TypeArguments.Add(Dotted("Tests.IRecoverySecondBehaviour"));
        var body = new BlockStatement
        {
            new VariableDeclarationStatement(Dotted("Tests.RecoveryBehaviourImpl"), "first", new NullReferenceExpression()),
            new VariableDeclarationStatement(Dotted("Tests.RecoverySecondImpl"), "second", new NullReferenceExpression()),
            new VariableDeclarationStatement(holderType, "holder", new NullReferenceExpression()),
        };
        var method = new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        SharedGenericRecovery.Apply(tree, compilation);

        var output = Render(tree);
        Assert.Contains("RecoveryDualHolder<", output);
        Assert.Contains("RecoveryBehaviourImpl", output);
        Assert.Contains("RecoverySecondImpl", output);
        Assert.DoesNotContain("IRecoveryBehaviour", output);
        Assert.DoesNotContain("IRecoverySecondBehaviour", output);
    }

    [Fact]
    public void SharedGenericRecovery_ReplacesInterfaceConstraintArgumentWithConcreteImplementation()
    {
        using var pe = new PEFile(typeof(RecoveryConstrainedHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var constrainedType = CollectionType(nameof(RecoveryConstrainedHolder<>), new SimpleType(nameof(IRecoveryBehaviour)));
        var creation = new ObjectCreateExpression(constrainedType, new PrimitiveExpression(0));
        var cast = new CastExpression(new SimpleType(nameof(RecoveryBehaviourImpl)),
            new CastExpression(new PrimitiveType("object"), new IdentifierExpression("value")));
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(constrainedType.Clone(), "holder", creation),
                new ExpressionStatement(cast),
            },
        };
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { method } };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("Il2CppStudio.Tests") { Members = { type } });

        SharedGenericRecovery.Apply(tree, compilation);

        var output = Render(tree);
        Assert.Contains("RecoveryBehaviourImpl", output);
        Assert.DoesNotContain("RecoveryConstrainedHolder<IRecoveryBehaviour>", output);
        Assert.Contains("RecoveryConstrainedHolder<", output);
    }

    [Fact]
    public void RetargetStructPointerCasts_UnwrapsAddressOfStructCast()
    {
        using var pe = new PEFile(typeof(AddressOfValue).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var structType = compilation.FindType(new FullTypeName("Il2CppStudio.Tests.AddressOfValue"));
        var local = new IdentifierExpression("value");
        local.AddAnnotation(new ResolveResult(structType));
        var castType = new SimpleType(nameof(AddressOfValue));
        castType.AddAnnotation(new TypeResolveResult(structType));
        var cast = new CastExpression(castType,
            new UnaryOperatorExpression(UnaryOperatorType.AddressOf, local));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "x", new PrimitiveExpression(0)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), AssignmentOperatorType.Assign, cast)));

        CastFixups.RetargetStructPointerCasts(tree);

        var output = Render(tree);
        Assert.Contains("x = value;", output);
        Assert.DoesNotContain("&value", output);
    }

    [Fact]
    public void RetargetStructPointerCasts_PreservesCastBetweenDifferentGenericStructInstances()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(compilation.FindType(typeof(KeyValuePair<int, string>))));
        var castType = CollectionType("KeyValuePair", new PrimitiveType("int"), new PrimitiveType("int"));
        castType.AddAnnotation(new TypeResolveResult(compilation.FindType(typeof(KeyValuePair<int, int>))));
        var cast = new CastExpression(castType, new UnaryOperatorExpression(UnaryOperatorType.AddressOf, value));
        var tree = Tree(new ReturnStatement(cast));

        CastFixups.RetargetStructPointerCasts(tree);

        Assert.NotNull(cast.Parent);
        Assert.Contains("&value", Render(tree));
    }

    [Fact]
    public void MaterializeRefArguments_CollapsesNestedDirectionOnAssignableChain()
    {
        // An inlined ref-local initializer nested inside the argument direction is still assignable.
        var call = Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
            new DirectionExpression(FieldDirection.Ref,
                new MemberReferenceExpression(new IdentifierExpression("state"), "Value"))));
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        Assert.Contains("Helper.Mutate(ref state.Value)", output);
        Assert.DoesNotContain("ref ref", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void MaterializeRefArguments_RefusesMemberChainOfReadonlyVariables()
    {
        var tree = Tree();
        var method = tree.Descendants.OfType<MethodDeclaration>().Single();
        method.Parameters.Add(new ParameterDeclaration
        {
            Type = new SimpleType("Shape"),
            Name = "value",
            ParameterModifier = ReferenceKind.In,
        });
        var memberChain = new MemberReferenceExpression(
            new MemberReferenceExpression(new IdentifierExpression("value"), "Inner"), "Field");
        method.Body!.Statements.Add(new ExpressionStatement(
            Invoke("Mutate", new DirectionExpression(FieldDirection.Ref, memberChain))));
        var loopCall = Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
            new MemberReferenceExpression(new IdentifierExpression("item"), "Field")));
        method.Body.Statements.Add(new ForeachStatement
        {
            VariableType = new SimpleType("var"),
            VariableDesignation = new SingleVariableDesignation { Identifier = "item" },
            InExpression = new IdentifierExpression("items"),
            EmbeddedStatement = new BlockStatement { new ExpressionStatement(loopCall) },
        });

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        // Neither chain can take a copy-back assignment (readonly roots), so copying
        // them into temps would lose the callee's writes; both stay visible as written.
        Assert.Contains("Helper.Mutate(ref value.Inner.Field)", output);
        Assert.Contains("Helper.Mutate(ref item.Field)", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void MaterializeRefArguments_LeavesLegalReferenceRootsAndRefusesValueRoots()
    {
        using var pe = new PEFile(typeof(ReadonlyRefBox).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var boxType = compilation.FindType(new FullTypeName("Il2CppStudio.Tests.ReadonlyRefBox"));
        var shapeType = compilation.FindType(new FullTypeName("Il2CppStudio.Tests.ReadonlyRefShape"));
        var arrayType = new ArrayType(compilation, compilation.FindType(KnownTypeCode.Int32));

        var tree = Tree();
        var method = tree.Descendants.OfType<MethodDeclaration>().Single();
        var boxAst = new SimpleType(nameof(ReadonlyRefBox));
        boxAst.AddAnnotation(new TypeResolveResult(boxType));
        var shapeAst = new SimpleType(nameof(ReadonlyRefShape));
        shapeAst.AddAnnotation(new TypeResolveResult(shapeType));
        var arrayAst = new ComposedType { BaseType = new PrimitiveType("int"), ArraySpecifiers = { new ArraySpecifier() } };
        arrayAst.AddAnnotation(new TypeResolveResult(arrayType));
        method.Parameters.Add(new ParameterDeclaration { Type = boxAst, Name = "box", ParameterModifier = ReferenceKind.In });
        method.Parameters.Add(new ParameterDeclaration { Type = shapeAst, Name = "shape", ParameterModifier = ReferenceKind.In });
        method.Parameters.Add(new ParameterDeclaration { Type = arrayAst, Name = "array", ParameterModifier = ReferenceKind.In });
        method.Body!.Statements.Add(new VariableDeclarationStatement(new PrimitiveType("int"), "other", new PrimitiveExpression(0)));
        method.Body!.Statements.Add(new ExpressionStatement(Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
            new MemberReferenceExpression(new IdentifierExpression("box"), "Field")))));
        method.Body.Statements.Add(new ExpressionStatement(Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
            new IndexerExpression(new IdentifierExpression("array"), new PrimitiveExpression(0))))));
        method.Body.Statements.Add(new ExpressionStatement(Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
            new MemberReferenceExpression(new IdentifierExpression("shape"), "Field")))));
        var itemAst = new SimpleType(nameof(ReadonlyRefBox));
        itemAst.AddAnnotation(new TypeResolveResult(boxType));
        method.Body.Statements.Add(new ForeachStatement
        {
            VariableType = itemAst,
            VariableDesignation = new SingleVariableDesignation { Identifier = "item" },
            InExpression = new IdentifierExpression("boxes"),
            EmbeddedStatement = new BlockStatement { new ExpressionStatement(Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
                new MemberReferenceExpression(new IdentifierExpression("item"), "Field")))) },
        });

        CompileFixups.MaterializeRefArguments(tree, compilation: compilation);

        var output = Render(tree);
        Assert.Contains("Helper.Mutate(ref box.Field)", output);
        Assert.Contains("Helper.Mutate(ref array[0])", output);
        Assert.Contains("Helper.Mutate(ref item.Field)", output);
        // The value-type `in` root cannot take a copy-back, so its chain is refused
        // rather than copied into a temp whose writes would be lost.
        Assert.Contains("Helper.Mutate(ref shape.Field)", output);
        Assert.DoesNotContain("__ref", output);
    }

    [Fact]
    public void MaterializeRefArguments_ResolvesNearestReadonlyScope()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new ComposedType
            {
                HasRefSpecifier = true,
                HasReadOnlySpecifier = true,
                BaseType = new SimpleType("Shape"),
            }, "shape", new IdentifierExpression("source")),
            new BlockStatement
            {
                new VariableDeclarationStatement(new SimpleType("Shape"), "shape", new ObjectCreateExpression(new SimpleType("Shape"))),
                new ExpressionStatement(Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
                    new MemberReferenceExpression(new IdentifierExpression("shape"), "Field")))),
            });

        CompileFixups.MaterializeRefArguments(tree);

        var output = Render(tree);
        Assert.Contains("Helper.Mutate(ref shape.Field)", output);
        Assert.DoesNotContain("__ref", output);

        var beforeDeclaration = Tree(
            new ExpressionStatement(Invoke("Mutate", new DirectionExpression(FieldDirection.Ref,
                new MemberReferenceExpression(new IdentifierExpression("shape"), "Field")))),
            new VariableDeclarationStatement(new ComposedType
            {
                HasRefSpecifier = true,
                HasReadOnlySpecifier = true,
                BaseType = new SimpleType("Shape"),
            }, "shape", new IdentifierExpression("source")));

        CompileFixups.MaterializeRefArguments(beforeDeclaration);

        var beforeOutput = Render(beforeDeclaration);
        Assert.Contains("Helper.Mutate(ref shape.Field)", beforeOutput);
        Assert.DoesNotContain("__ref", beforeOutput);
    }

    [Fact]
    public void TypeFromPrinted_ResolvesGlobalPrefixedMemberType()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var system = new MemberType { Target = new SimpleType("global"), MemberName = "System" };
        var collections = new MemberType { Target = system, MemberName = "Collections" };
        var generic = new MemberType { Target = collections, MemberName = "Generic" };
        var list = new MemberType { Target = generic, MemberName = "List" };
        list.TypeArguments.Add(new PrimitiveType("object"));

        var resolved = CompileFixups.TypeFromPrinted(list, compilation, "");

        Assert.NotNull(resolved);
        Assert.Equal("System.Collections.Generic.List", resolved!.GetDefinition()?.FullName);
        Assert.Single(resolved.TypeArguments);
        Assert.True(resolved.TypeArguments[0].IsKnownType(KnownTypeCode.Object));
    }

    [Fact]
    public void SinkRefAssignTargetLocals_GivesRefTypeToSunkDeclaration()
    {
        var decl = new VariableDeclarationStatement(new SimpleType("var"), "x",
            new DefaultValueExpression(new SimpleType("int")));
        var assign = new AssignmentExpression(new IdentifierExpression("x"), AssignmentOperatorType.Assign,
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("target")));
        var tree = Tree(decl, new ExpressionStatement(assign),
            new ExpressionStatement(Invoke("Use", new IdentifierExpression("x"))));

        CompileFixups.SinkRefAssignTargetLocals(tree);

        var output = Render(tree);
        Assert.Contains("\tref var x = ref target;", output);
        Assert.DoesNotContain("\tvar x = ref target;", output);
    }

    [Fact]
    public void FoldReinterpretFloatLocals_FoldsUninitializedAndZero_SkipsNonZeroInitializer()
    {
        static InvocationExpression ReinterpretFloat(string localName) => new(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret", new PrimitiveType("float")),
            new IdentifierExpression(localName));

        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "uninit"),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("uninit"), new PrimitiveExpression(0x3F800000))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), ReinterpretFloat("uninit"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "zero", new PrimitiveExpression(0)),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("zero"), new PrimitiveExpression(0x40000000))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), ReinterpretFloat("zero"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "def", new DefaultValueExpression(new PrimitiveType("int"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("def"), new PrimitiveExpression(0x40400000))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), ReinterpretFloat("def"))),
            new VariableDeclarationStatement(new PrimitiveType("int"), "nonZero", new InvocationExpression(new IdentifierExpression("ReadBits"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("nonZero"), new PrimitiveExpression(0x40800000))),
            new ExpressionStatement(new InvocationExpression(new IdentifierExpression("Use"), ReinterpretFloat("nonZero"))));

        CompileFixups.Apply(tree);

        var output = Render(tree);
        Assert.Contains("float uninit;", output);
        Assert.Contains("uninit = 1f;", output);
        Assert.Contains("Use(uninit);", output);
        Assert.Contains("float zero = 0f;", output);
        Assert.Contains("zero = 2f;", output);
        Assert.Contains("Use(zero);", output);
        Assert.Contains("float def = default(float);", output);
        Assert.Contains("def = 3f;", output);
        Assert.Contains("Use(def);", output);
        Assert.Contains("int nonZero = ReadBits();", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<float>(nonZero)", output);
    }

    [Fact]
    public void RepairErasedArguments_SkipsDummyShapeAndUsesPrintedConcreteArgument()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var recycle = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Recycle)).Single();
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var dummy = new ParameterizedType(listDef, [ICSharpCode.Decompiler.TypeSystem.Implementation.DummyTypeParameter.GetClassTypeParameter(0)]);
        var dummyPool = new ParameterizedType(listDef, [dummy]);

        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(ErasedArgumentsFixture)), "Recycle");
        target.TypeArguments.Add(new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, recycle));

        var printedLeaf = CollectionType("List", new PrimitiveType("object"));
        printedLeaf.AddAnnotation(new TypeResolveResult(dummy));
        var printedPool = CollectionType("List", printedLeaf);
        var poolId = new IdentifierExpression("pool_");
        poolId.AddAnnotation(new ResolveResult(dummyPool));
        var pool = new CastExpression(printedPool, poolId);
        pool.AddAnnotation(new ResolveResult(dummyPool));
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var call = new InvocationExpression(target, pool, value);
        var tree = Tree(new ExpressionStatement(call));
        tree.Members.Add(new UsingDeclaration("System.Collections.Generic"));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.DoesNotContain("<>", output);
        Assert.Contains("Recycle<System.Collections.Generic.List<object>>", output);
        Assert.Contains("(System.Collections.Generic.List<System.Collections.Generic.List<object>>)pool_", output);
        Assert.Contains("(System.Collections.Generic.List<object>)value", output);
    }

    [Fact]
    public void RepairErasedArguments_CastsObjectArgumentForConcretePoolCall()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var recycle = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Recycle)).Single();
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var innerList = new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.Object)]);
        var poolType = new ParameterizedType(listDef, [innerList]);

        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(ErasedArgumentsFixture)), "Recycle");
        target.TypeArguments.Add(new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, recycle));

        var printedPool = CollectionType("List", CollectionType("List", new PrimitiveType("object")));
        var poolId = new IdentifierExpression("pool_");
        poolId.AddAnnotation(new ResolveResult(poolType));
        var pool = new CastExpression(printedPool, poolId);
        pool.AddAnnotation(new ResolveResult(poolType));
        var value = new IdentifierExpression("value");
        value.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var call = new InvocationExpression(target, pool, value);
        var tree = Tree(new ExpressionStatement(call));
        tree.Members.Add(new UsingDeclaration("System.Collections.Generic"));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.DoesNotContain("<>", output);
        Assert.Contains("(System.Collections.Generic.List<System.Collections.Generic.List<object>>)pool_", output);
        Assert.Contains("(System.Collections.Generic.List<object>)value", output);
    }

    [Fact]
    public void RepairErasedArguments_RecoversWitnessFromReinterpretTypeArgument()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions.Single(t => t.Name == nameof(ErasedArgumentsFixture));
        var recycle = fixture.GetMethods(m => m.Name == nameof(ErasedArgumentsFixture.Recycle)).Single();
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var stringType = compilation.FindType(KnownTypeCode.String);
        var target = new MemberReferenceExpression(new IdentifierExpression(nameof(ErasedArgumentsFixture)), "Recycle");
        target.AddAnnotation(new MemberResolveResult(null, recycle));

        var reinterpretTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        reinterpretTarget.TypeArguments.Add(CollectionType("List", new PrimitiveType("string")));
        var num = new IdentifierExpression("num15");
        num.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Int64)));
        var reinterpretCall = new InvocationExpression(reinterpretTarget, num);
        var value = new CastExpression(new PrimitiveType("object"), new IdentifierExpression("raw"));
        value.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Object)));
        var call = new InvocationExpression(target, reinterpretCall, value);
        var tree = Tree(new ExpressionStatement(call));
        tree.Members.Add(new UsingDeclaration("System.Collections.Generic"));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains("(string)", output);
        Assert.DoesNotContain("Recycle<object>", output);
    }

    [Fact]
    public void RepairErasedArguments_UsesConstraintBoundForErasedWrapper()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var fixture = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ErasedArgumentsFixture));
        var method = fixture.GetMethods(candidate => candidate.Name == nameof(ErasedArgumentsFixture.ReturnToPool)).Single();
        var poolDefinition = compilation.MainModule.TypeDefinitions.Single(type => type.Name == "ConstrainedPool");
        var erasedPool = new ParameterizedType(poolDefinition, [compilation.FindType(KnownTypeCode.Object)]);
        var poolType = CollectionType("ConstrainedPool", new PrimitiveType("object"));
        poolType.AddAnnotation(new TypeResolveResult(erasedPool));
        var target = new MemberReferenceExpression(new IdentifierExpression("owner"), "ReturnToPool", new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, method));
        var address = new IdentifierExpression("address");
        address.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Int64)));
        var pool = NativeIntrinsicsAst.Reinterpret(poolType, address);
        var elementBits = new IdentifierExpression("elementBits");
        elementBits.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.Int64)));
        var element = new CastExpression(new PrimitiveType("object"), elementBits);
        var call = new InvocationExpression(target, pool, element);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.EndsWith("IReusable", target.TypeArguments.Single().ToString());
        Assert.Matches(@"ConstrainedPool<[^<>]*\bIReusable>", output);
        Assert.Matches(@"Reinterpret<[^<>]*\bIReusable>\(elementBits\)", output);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void RepairErasedArguments_RetargetsErasedContainerOnlyForNativeBits(bool nativeBits)
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var fixture = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ErasedArgumentsFixture));
        var method = fixture.GetMethods(candidate => candidate.Name == nameof(ErasedArgumentsFixture.TryInsert)).Single();
        var target = new MemberReferenceExpression(new IdentifierExpression("owner"), "TryInsert", new PrimitiveType("object"), new PrimitiveType("int"));
        target.AddAnnotation(new MemberResolveResult(null, method));
        var containerType = CollectionType("Dictionary", new PrimitiveType("object"), new PrimitiveType("int"));
        containerType.AddAnnotation(new TypeResolveResult(compilation.FindType(typeof(Dictionary<object, int>))));
        Expression payload = nativeBits
            ? new InvocationExpression(NativeIntrinsicsAst.Member("Asm"), new PrimitiveExpression("slot"))
            : new IdentifierExpression("source");
        var container = NativeIntrinsicsAst.Reinterpret(containerType, payload);
        var key = new IdentifierExpression("key");
        key.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.String)));
        var tree = Tree(new ExpressionStatement(new InvocationExpression(target, container, key, new PrimitiveExpression(42), new PrimitiveExpression(false))));

        CompileFixups.RepairErasedArguments(tree, compilation);

        var output = Render(tree);
        Assert.Contains(nativeBits ? "Dictionary<string, int>" : "Dictionary<object, int>", output);
        Assert.Same(payload, container.Arguments.Single());
    }

    [Fact]
    public void RepairErasedArguments_UsesConcreteOperandBehindErasedDelegateCast()
    {
        using var pe = new PEFile(typeof(ConstrainedWindowFixture).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var fixture = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ConstrainedWindowFixture));
        var method = fixture.GetMethods(candidate => candidate.Name == nameof(ConstrainedWindowFixture.OpenInferred)).Single();
        var target = new MemberReferenceExpression(new IdentifierExpression("owner"), "OpenInferred", new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, method));
        var callback = new IdentifierExpression("callback");
        callback.AddAnnotation(new ResolveResult(compilation.FindType(typeof(Action<ConcreteWindowFixture>))));
        var erasedCallback = new CastExpression(CollectionType("Action", new PrimitiveType("object")), callback);
        var tree = Tree(new ExpressionStatement(new InvocationExpression(target, erasedCallback)));

        CompileFixups.RepairErasedArguments(tree, compilation);

        Assert.EndsWith("ConcreteWindowFixture", target.TypeArguments.Single().ToString());
    }

    [Fact]
    public void RepairErasedArguments_DoesNotInferFromIncidentalUnconstrainedLambdaCast()
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var fixture = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ErasedArgumentsFixture));
        var method = fixture.GetMethods(candidate => candidate.Name == nameof(ErasedArgumentsFixture.Fetch)).Single();
        var target = new MemberReferenceExpression(new IdentifierExpression("owner"), "Fetch", new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, method));
        var lambda = new LambdaExpression
        {
            Body = new BinaryOperatorExpression(new CastExpression(new PrimitiveType("int"), new IdentifierExpression("value")),
                BinaryOperatorType.Add, new PrimitiveExpression(1)),
        };
        var tree = Tree(new ExpressionStatement(new InvocationExpression(target, lambda)));

        CompileFixups.RepairErasedArguments(tree, compilation);

        Assert.Contains("Fetch<object>", Render(tree));
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void RepairErasedArguments_DoesNotUseNonDenotableGenericArgument(bool managedReference)
    {
        using var pe = new PEFile(typeof(ErasedArgumentsFixture).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var fixture = compilation.MainModule.TypeDefinitions.Single(type => type.Name == nameof(ErasedArgumentsFixture));
        var methodName = managedReference ? nameof(ErasedArgumentsFixture.Lookup) : nameof(ErasedArgumentsFixture.FetchValue);
        var method = fixture.GetMethods(candidate => candidate.Name == methodName).Single();
        var target = new MemberReferenceExpression(new IdentifierExpression("owner"), methodName, new PrimitiveType("object"));
        target.AddAnnotation(new MemberResolveResult(null, method));
        Expression argument = managedReference
            ? new DirectionExpression(FieldDirection.Out, new IdentifierExpression("value"))
            : new NullReferenceExpression();
        if (argument is DirectionExpression reference)
            reference.Expression.AddAnnotation(new ResolveResult(new ByReferenceType(compilation.FindType(KnownTypeCode.Object))));
        else
            argument.AddAnnotation(new ResolveResult(SpecialType.NullType));
        var tree = Tree(new ExpressionStatement(new InvocationExpression(target, argument)));

        CompileFixups.RepairErasedArguments(tree, compilation);

        Assert.Contains(managedReference ? "Lookup<object>(out value)" : "FetchValue<object>(null)", Render(tree));
    }

    private static AstType CollectionType(string name, params AstType[] arguments)
    {
        var type = new SimpleType(name);
        foreach (var argument in arguments) type.TypeArguments.Add(argument);
        return type;
    }

    private static AstType KeyCollectionType()
    {
        var dictionary = new SimpleType("Dictionary");
        dictionary.TypeArguments.Add(new PrimitiveType("string"));
        dictionary.TypeArguments.Add(new PrimitiveType("object"));
        return new MemberType { Target = dictionary, MemberName = "KeyCollection" };
    }

    private sealed class GenericHolder<T>
    {
    }

    private sealed class GenericPointerList<T>
    {
        public void Add(T value) { }
    }

    private static class ErasedArgumentsFixture
    {
        public static void TryInsert<K, V>(Dictionary<K, V> dict, K key, V value, bool behavior) where K : notnull { }
        public static bool TryGet(int key, out int value) { value = 0; return true; }
        public static bool Setup<T>(List<T> items, Action<T> callback) => true;
        public static void Recycle<T>(List<T> pool, T value) { }
        public static void ReturnToPool<T>(ConstrainedPool<T> pool, T value) where T : IReusable { }
        public static T Fetch<T>(Func<T> callback) => callback();
        public static T FetchValue<T>(T value) => value;
        public static void Lookup<T>(out T value) => value = default!;
    }

    private interface IReusable { }

    private sealed class ConstrainedPool<T> where T : IReusable { }

    private class ConstrainedWindowFixture
    {
        public void Open<T>(string path, string name, Action<bool> resultCallback, Action<ConstrainedWindowFixture> loaded, Action<ConstrainedWindowFixture> closeCallback) where T : ConstrainedWindowFixture { }
        public void OpenInferred<T>(Action<T> loaded) where T : ConstrainedWindowFixture { }
        public void Setup() { }
    }

    private sealed class ConcreteWindowFixture : ConstrainedWindowFixture
    {
    }

    private sealed class FactoryHolder
    {
        public PlainResult GetSetting(int id) => new PlainResult();
        public System.Collections.IEnumerator MakeEnumerator(int id) => null!;
    }

    private sealed class PlainResult
    {
        public int id { get; set; }
    }

    private sealed class RoutineHolder
    {
        public System.Collections.IEnumerator MakeRoutine() => null!;
        private sealed class _MakeRoutine_d__0 : System.Collections.IEnumerator
        {
            public RoutineHolder __4__this = null!;
            public string format = null!;
            public object Current => null!;
            public bool MoveNext() => false;
            public void Reset() { }
        }
    }

    private sealed class DelegateCtorHolder
    {
        public DelegateCtorHolder(Action callback) { }
        public DelegateCtorHolder(Action<int> callback) { }
    }

    [Fact]
    public void CastFixups_RetargetInvalidValueCasts_HandlesRoundTripStringIntCastWithoutThrowing()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var textRef = new IdentifierExpression("text");
        textRef.AddAnnotation(new ResolveResult(compilation.FindType(KnownTypeCode.String)));

        var concat = new BinaryOperatorExpression(
            textRef,
            BinaryOperatorType.Add,
            new CastExpression(new PrimitiveType("char"), new IdentifierExpression("ch")));
        var roundTrip = new CastExpression(
            new PrimitiveType("string"),
            new CastExpression(new PrimitiveType("int"), new ParenthesizedExpression(concat)));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("string"), "text", new PrimitiveExpression("")),
            new VariableDeclarationStatement(new PrimitiveType("char"), "ch", new PrimitiveExpression('a')),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("text"), roundTrip)));

        var ex = Record.Exception(() => CastFixups.RetargetInvalidValueCasts(tree, compilation));
        Assert.Null(ex);
        var output = Render(tree);
        Assert.Contains("text = text + (char)ch;", output);
        Assert.DoesNotContain("(string)(int)", output);
    }

    [Fact]
    public void CastFixups_RepairUnboundGenericCasts_DropsSameGenericCastAndMaterializesForeignCast()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var dictDef = compilation.FindType(typeof(Dictionary<,>)).GetDefinition()!;
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var stringType = compilation.FindType(KnownTypeCode.String);
        var dictType = new ParameterizedType(dictDef, [intType, stringType]);

        var dictId = new IdentifierExpression("dict");
        dictId.AddAnnotation(new ResolveResult(dictType));
        var unboundDict = new SimpleType("Dictionary", new SimpleType(""), new SimpleType(""));
        var sameCast = new ParenthesizedExpression(new CastExpression(unboundDict, new CastExpression(new PrimitiveType("object"), dictId)));

        var otherId = new IdentifierExpression("other");
        otherId.AddAnnotation(new ResolveResult(stringType));
        var unboundList = new SimpleType("List", new SimpleType(""));
        var foreignCast = new ParenthesizedExpression(new CastExpression(unboundList, new CastExpression(new PrimitiveType("object"), otherId)));

        var tree = Tree(
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("a"), new MemberReferenceExpression(sameCast, "Count"))),
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("b"), new MemberReferenceExpression(foreignCast, "Count"))));

        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        var output = Render(tree);
        Assert.Contains("a = dict.Count;", output);
        Assert.Contains("b = ((List<object>)(object)other).Count;", output);
        Assert.DoesNotContain("<>", output);
        Assert.DoesNotContain("<, >", output);
    }

    [Fact]
    public void IteratorFixups_DropUnrecoveredArrayInitializers_DropsIlSpy11LdtokenCall()
    {
        var ldtokenCall = new InvocationExpression(
            new IdentifierExpression("__ldtoken"),
            new MemberReferenceExpression(new IdentifierExpression("_PrivateImplementationDetails_"), "_87425"));
        var initCall = new InvocationExpression(
            new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("RuntimeHelpers")), "InitializeArray"),
            new IdentifierExpression("array"),
            ldtokenCall);
        var qualifiedInitCall = new InvocationExpression(
            new MemberReferenceExpression(
                new TypeReferenceExpression(new MemberType(new MemberType(new SimpleType("System"), "Runtime"), "CompilerServices") is var ns
                    ? new MemberType(ns, "RuntimeHelpers")
                    : new SimpleType("RuntimeHelpers")),
                "InitializeArray"),
            new IdentifierExpression("array2"),
            ldtokenCall.Clone());
        var tree = Tree(
            new ExpressionStatement(initCall),
            new ExpressionStatement(qualifiedInitCall),
            new ExpressionStatement(Invoke("KeepMe")));

        IteratorFixups.DropUnrecoveredArrayInitializers(tree);
        var output = Render(tree);
        Assert.DoesNotContain("InitializeArray", output);
        Assert.DoesNotContain("__ldtoken", output);
        Assert.Contains("Helper.KeepMe();", output);
    }

    [Fact]
    public void CastFixups_RepairUnboundGenericCasts_AlignsUnsafeAs_MaterializesOutsideTypeOf_PreservesTypeOf()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);

        var unsafeAs = new InvocationExpression(
            new MemberReferenceExpression(
                new IdentifierExpression("Unsafe"),
                "As",
                new SimpleType("Box", new SimpleType("T")),
                new SimpleType("Box", new SimpleType(""))),
            new DirectionExpression(FieldDirection.Ref, new IdentifierExpression("arg")));
        var reinterpretDict = new InvocationExpression(
            new MemberReferenceExpression(
                new IdentifierExpression("NativeIntrinsics"),
                "Reinterpret",
                new SimpleType("Dictionary", new SimpleType(""), new SimpleType(""))),
            new IdentifierExpression("raw"));
        var dictDecl = new VariableDeclarationStatement(
            new SimpleType("Dictionary", new SimpleType(""), new SimpleType("")),
            "d",
            reinterpretDict);
        var typeofDict = new TypeOfExpression(
            new SimpleType("Dictionary", new SimpleType(""), new SimpleType("")));
        var tree = Tree(
            new ExpressionStatement(unsafeAs),
            dictDecl,
            new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("t"), typeofDict)));

        CastFixups.RepairUnboundGenericCasts(tree, compilation);
        var output = Render(tree);
        Assert.Contains("Unsafe.As<Box<T>, Box<T>>(ref arg);", output);
        Assert.Contains("Dictionary<object, object> d = NativeIntrinsics.Reinterpret<Dictionary<object, object>>(raw);", output);
        Assert.Contains("typeof(Dictionary<, >)", output);
    }

    [Fact]
    public void MaterializeRefArguments_DoesNotEmitUntypedVarDefault()
    {
        var refArg = new DirectionExpression(FieldDirection.Ref, new DefaultValueExpression());
        var call = new InvocationExpression(new IdentifierExpression("Internal_TRS"), refArg);
        var tree = Tree(new ExpressionStatement(call));

        CompileFixups.MaterializeRefArguments(tree);
        var output = Render(tree);
        Assert.DoesNotContain("var __ref1 = default;", output);
        Assert.Contains("object __ref1 = default(object);", output);
    }

    [Fact]
    public void SharedGenericRecovery_RecoversUnqualifiedGenericMethodConstraintToEnclosingTypeParameter()
    {
        using var pe = new PEFile(typeof(SingletonFixture<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var singletonDef = compilation.FindType(typeof(SingletonFixture<>)).GetDefinition()!;
        var baseDef = compilation.FindType(typeof(SingletonFixtureBase)).GetDefinition()!;
        var findMethod = baseDef.Methods.First(m => m.Name == "FindObjectOfType");
        var objectType = compilation.FindType(KnownTypeCode.Object);
        var specialized = new ICSharpCode.Decompiler.TypeSystem.Implementation.SpecializedMethod(
            findMethod,
            new TypeParameterSubstitution(null, [objectType]));

        var id = new IdentifierExpression("FindObjectOfType", new PrimitiveType("object"));
        id.AddAnnotation(new ResolveResult(objectType));
        var call = new InvocationExpression(id);
        call.AddAnnotation(new InvocationResolveResult(new ResolveResult(singletonDef), specialized));
        var method = new MethodDeclaration
        {
            Name = "GetInstance",
            ReturnType = new SimpleType("T"),
            Body = new BlockStatement { Statements = { new ExpressionStatement(call) } },
        };
        var type = new TypeDeclaration
        {
            Name = "SingletonFixture",
            ClassType = ClassType.Class,
            TypeParameters = { new TypeParameterDeclaration("T") },
            Members = { method },
        };
        type.AddAnnotation(new TypeResolveResult(singletonDef));
        var tree = new SyntaxTree { Members = { type } };

        SharedGenericRecovery.Apply(tree, compilation);
        var output = Render(tree);
        Assert.Contains("FindObjectOfType<T>()", output);
        Assert.DoesNotContain("FindObjectOfType<object>()", output);
    }

    [Fact]
    public void DecompilerService_CreateSettings_DisablesAutoPropertiesAndDefaultLiterals()
    {
        var settings = DecompilerService.CreateSettings();
        Assert.False(settings.AutomaticProperties);
        Assert.False(settings.GetterOnlyAutomaticProperties);
        Assert.False(settings.DefaultLiterals);
    }

    [Fact]
    public void SharedGenericRecovery_NestedTypeInheritsOuterGenericScope()
    {
        var pairCtor = new ConstructorDeclaration
        {
            Name = "Pair",
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(
                        new ParenthesizedExpression(new CastExpression(
                            new MemberType(new SimpleType("CommandInvoker", new PrimitiveType("object"), new PrimitiveType("object")), "Pair"),
                            new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression()))),
                        "value"),
                    new PrimitiveExpression(null!))),
            },
        };
        var pairType = new TypeDeclaration { Name = "Pair", ClassType = ClassType.Class, Members = { pairCtor } };
        var outerType = new TypeDeclaration
        {
            Name = "CommandInvoker",
            ClassType = ClassType.Class,
            TypeParameters = { new TypeParameterDeclaration("Client"), new TypeParameterDeclaration("Arg") },
            Members = { pairType },
        };
        var tree = new SyntaxTree { Members = { outerType } };

        SharedGenericRecovery.Apply(tree);
        var output = Render(tree);
        Assert.Contains("CommandInvoker<Client, Arg>.Pair", output);
        Assert.DoesNotContain("CommandInvoker<object, object>.Pair", output);
    }

    [Fact]
    public void CastFixups_RetargetInvalidValueCasts_DropsOutOfScopeTypeParameterCast()
    {
        using var pe = new PEFile(typeof(OutOfScopePair<,>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var pairDef = compilation.FindType(typeof(OutOfScopePair<,>)).GetDefinition()!;
        var uParam = pairDef.TypeParameters[1];

        var castType = new SimpleType("U");
        castType.AddAnnotation(new TypeResolveResult(uParam));
        var cast = new CastExpression(castType, new CastExpression(new PrimitiveType("object"), new PrimitiveExpression(0)));
        var tree = Tree(new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("x"), cast)));

        CastFixups.RetargetInvalidValueCasts(tree, compilation);
        var output = Render(tree);
        Assert.Contains("x = (object)0;", output);
        Assert.DoesNotContain("(U)", output);
    }

    [Fact]
    public void CastFixups_RetargetArrayStoreCasts_RetargetsReinterpretObjectArrayFromLocalDecl()
    {
        var itemsDecl = new VariableDeclarationStatement(
            new SimpleType("List", new SimpleType("PairItem")),
            "list",
            new ObjectCreateExpression(new SimpleType("List", new SimpleType("PairItem"))));
        var store = new ExpressionStatement(new AssignmentExpression(
            new MemberReferenceExpression(new IdentifierExpression("list"), "_items"),
            new InvocationExpression(
                new MemberReferenceExpression(
                    new IdentifierExpression("NativeIntrinsics"),
                    "Reinterpret",
                    new ComposedType { BaseType = new PrimitiveType("object"), ArraySpecifiers = { new ArraySpecifier() } }),
                new IdentifierExpression("items"))));
        var tree = Tree(itemsDecl, store);

        CastFixups.RetargetArrayStoreCasts(tree);
        var output = Render(tree);
        Assert.Contains("NativeIntrinsics.Reinterpret<PairItem[]>(items)", output);
        Assert.DoesNotContain("Reinterpret<object[]>", output);
    }

    [Fact]
    public void CastFixups_RepairUnconstrainedTypeParameterNullComparisons_RewritesOnlyUnconstrained()
    {
        static MethodDeclaration MakeCmp(string name, bool constrained)
        {
            var m = new MethodDeclaration
            {
                Name = name,
                ReturnType = new PrimitiveType("bool"),
                TypeParameters = { new TypeParameterDeclaration("T") },
                Body = new BlockStatement
                {
                    new ReturnStatement(new BinaryOperatorExpression(
                        new IdentifierExpression("field"),
                        BinaryOperatorType.Equality,
                        new CastExpression(
                            new SimpleType("T"),
                            new CastExpression(new PrimitiveType("object"), new NullReferenceExpression())))),
                },
            };
            if (constrained)
                m.Constraints.Add(new Constraint { TypeParameter = new SimpleType("T"), BaseTypes = { new PrimitiveType("class") } });
            return m;
        }

        var type = new TypeDeclaration
        {
            Name = "Holder",
            ClassType = ClassType.Class,
            Members = { MakeCmp("Unconstrained", false), MakeCmp("Constrained", true) },
        };
        var tree = new SyntaxTree { Members = { type } };

        CastFixups.RepairUnconstrainedTypeParameterNullComparisons(tree);
        var output = Render(tree);
        Assert.Contains("return (object)field == null;", output);
        Assert.Contains("return field == (T)(object)null;", output);
    }

    [Fact]
    public void SharedGenericRecovery_RepairsViolatedTypeParameterConstraint()
    {
        using var pe = new PEFile(typeof(SingletonConstraintHolder<>).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var monoDef = compilation.FindType(typeof(SingletonMonoBase)).GetDefinition()!;
        var holderDef = compilation.FindType(typeof(SingletonConstraintHolder<>)).GetDefinition()!;
        var concreteDef = compilation.FindType(typeof(SingletonConcreteManager)).GetDefinition()!;
        var ownerDef = compilation.FindType(typeof(SingletonCaller<>)).GetDefinition()!;
        var tParam = ownerDef.TypeParameters[0];

        var badArg = new SimpleType("T");
        var badRef = new SimpleType("SingletonConstraintHolder", badArg);
        badRef.AddAnnotation(new TypeResolveResult(new ParameterizedType(holderDef, [tParam])));
        var goodArg = new SimpleType("SingletonConcreteManager");
        goodArg.AddAnnotation(new TypeResolveResult(concreteDef));
        var goodRef = new SimpleType("SingletonConstraintHolder", goodArg);
        goodRef.AddAnnotation(new TypeResolveResult(new ParameterizedType(holderDef, [concreteDef])));

        var fieldId = new IdentifierExpression("_mgr");
        fieldId.AddAnnotation(new ResolveResult(concreteDef));
        var method = new MethodDeclaration
        {
            Name = "Call",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new MemberReferenceExpression(
                    new ParenthesizedExpression(new CastExpression(badRef, new CastExpression(new PrimitiveType("object"), fieldId))),
                    "Flag")),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("_mgr"),
                    new MemberReferenceExpression(new TypeReferenceExpression(goodRef), "Instance"))),
            },
        };
        var type = new TypeDeclaration
        {
            Name = "SingletonCaller",
            ClassType = ClassType.Class,
            TypeParameters = { new TypeParameterDeclaration("T") },
            Members = { method },
        };
        type.AddAnnotation(new TypeResolveResult(ownerDef));
        var tree = new SyntaxTree { Members = { type } };

        SharedGenericRecovery.Apply(tree, compilation);
        var output = Render(tree);
        Assert.Contains("SingletonConcreteManager", output);
        Assert.DoesNotContain("SingletonConstraintHolder<T>", output);
    }

    [Fact]
    public void ProjectReferences_BclDuplicateTypeHomesFor_AssignsInternalInteropToMscorlib()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-bcldup-" + Guid.NewGuid().ToString("N")));
        try
        {
            static void EmitInternalInterop(string path, string asmName)
            {
                var mod = new AsmResolver.DotNet.ModuleDefinition(asmName);
                var td = new AsmResolver.DotNet.TypeDefinition("", "Interop", AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.NotPublic | AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes.Class);
                mod.TopLevelTypes.Add(td);
                mod.Write(path);
            }

            EmitInternalInterop(Path.Combine(dir.FullName, "mscorlib.dll"), "mscorlib");
            EmitInternalInterop(Path.Combine(dir.FullName, "System.Core.dll"), "System.Core");

            var homes = Il2CppStudio.Core.Workspace.ProjectReferences.BclDuplicateTypeHomesForDirectory(dir.FullName);
            Assert.True(homes.TryGetValue("Interop", out var home));
            Assert.Equal("mscorlib", home);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    private static InvocationExpression Invoke(string name, params Expression[] arguments)
    {
        var call = new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("Helper"), name));
        foreach (var argument in arguments) call.Arguments.Add(argument);
        return call;
    }

    private static NamedArgumentExpression Named(string name, Expression value) => new(name, value);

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

    [Fact]
    public void DefiniteAssignment_SplitsSelfReferencingInitializer_LeavesPlainAssign()
    {
        var selfInit = new VariableDeclarationStatement(
            new PrimitiveType("int"), "num11",
            new InvocationExpression(new IdentifierExpression("F"), new IdentifierExpression("num11")));
        var selfConcat = new VariableDeclarationStatement(
            new PrimitiveType("string"), "text",
            new BinaryOperatorExpression(new IdentifierExpression("a"), BinaryOperatorType.Add, new IdentifierExpression("text")));
        var plain = new VariableDeclarationStatement(new PrimitiveType("int"), "other", new PrimitiveExpression(5));
        var tree = Tree(selfInit, selfConcat, plain);

        DefiniteAssignment.Apply(tree);
        var output = Render(tree);
        Assert.Contains("int num11 = default(int);", output);
        Assert.Contains("num11 = F(num11);", output);
        Assert.Contains("string text = default(string);", output);
        Assert.Contains("text = a + text;", output);
        Assert.Contains("int other = 5;", output);
    }

    [Fact]
    public void CompileFixups_HandlesFloatPointerZeroIndexerThrowThisAndFloatToInt()
    {
        var fpPtrZero = new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("p"),
            new CastExpression(new ComposedType { BaseType = new SimpleType("Vector3"), PointerRank = 1 }, new PrimitiveExpression(0f))));
        var fpPtrNonZero = new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("p2"),
            new CastExpression(new ComposedType { BaseType = new SimpleType("Vector3"), PointerRank = 1 }, new PrimitiveExpression(1.5f))));
        var zeroIdx = new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("x"),
            new IndexerExpression(new PrimitiveExpression(0), new IdentifierExpression("i"))));
        var throwThis = new ThrowStatement(new ThisReferenceExpression());
        var intDecl = new VariableDeclarationStatement(new PrimitiveType("int"), "n", new PrimitiveExpression(0));
        var intFromFloat = new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("n"), new PrimitiveExpression(0f)));
        var tree = Tree(fpPtrZero, fpPtrNonZero, zeroIdx, throwThis, intDecl, intFromFloat);

        // Annotate `throw this` with a non-Exception type so WrapThrowOperands wraps it.
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var selfType = compilation.FindType(typeof(CompileFixupTests));
        throwThis.Expression!.AddAnnotation(new ResolveResult(selfType));

        var flags = AstWalk.ScanFlags(tree);
        CompileFixups.Apply(tree, in flags, visibleInReference: null, compilation: compilation);
        var output = Render(tree);
        Assert.Contains("(Vector3*)0", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<nint>(1.5f)", output);
        Assert.Contains("Reinterpret<object[]>(0)[i]", output);
        Assert.DoesNotContain("null)[i]", output);
        Assert.Contains("throw Il2CppStudio.Native.NativeIntrinsics.Reinterpret<System.Exception>(this);", output);
        Assert.Contains("n = 0;", output);
        Assert.DoesNotContain("n = 0f;", output);
    }

    [Fact]
    public void CompileFixups_HandlesMixedVectorReinterpret_FloatBitwiseAnd_AndDoubleStructDeref()
    {
        // Mixed Vector2 - NativeIntrinsics.Reinterpret<Vector3>(v2)
        var v1Decl = new VariableDeclarationStatement(new SimpleType("Vector2"), "a", new DefaultValueExpression(new SimpleType("Vector2")));
        var v2Decl = new VariableDeclarationStatement(new SimpleType("Vector2"), "b", new DefaultValueExpression(new SimpleType("Vector2")));
        var reintV3 = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret")
            {
                TypeArguments = { new SimpleType("Vector3") },
            },
            new IdentifierExpression("b"));
        var vecSub = new VariableDeclarationStatement(new SimpleType("Vector3"), "diff",
            new BinaryOperatorExpression(new IdentifierExpression("a"), BinaryOperatorType.Subtract, reintV3));

        // Bitwise & on float literals: (0f & 1f) == 0
        var floatBitAnd = new ExpressionStatement(new AssignmentExpression(
            new IdentifierExpression("flag"),
            new BinaryOperatorExpression(
                new ParenthesizedExpression(new BinaryOperatorExpression(new PrimitiveExpression(0f), BinaryOperatorType.BitwiseAnd, new PrimitiveExpression(1f))),
                BinaryOperatorType.Equality,
                new PrimitiveExpression(0))));

        // Double struct pointer dereference: *(Vector4*)(*(Vector4*)NativeIntrinsics.Reinterpret<nint>(plane))
        var innerCast = new CastExpression(
            new ComposedType { BaseType = new SimpleType("Vector4"), PointerRank = 1 },
            new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret")
                {
                    TypeArguments = { new SimpleType("nint") },
                },
                new IdentifierExpression("plane")));
        var innerDeref = new UnaryOperatorExpression(UnaryOperatorType.Dereference, innerCast);
        var outerDeref = new UnaryOperatorExpression(UnaryOperatorType.Dereference,
            new CastExpression(
                new ComposedType { BaseType = new SimpleType("Vector4"), PointerRank = 1 },
                new ParenthesizedExpression(innerDeref)));
        var derefStmt = new ExpressionStatement(new AssignmentExpression(new IdentifierExpression("w"), outerDeref));

        var tree = Tree(v1Decl, v2Decl, vecSub, floatBitAnd, derefStmt);
        var flags = AstWalk.ScanFlags(tree);
        CompileFixups.Apply(tree, in flags, visibleInReference: null);
        var output = Render(tree);

        Assert.Contains("(global::UnityEngine.Vector3)a -", output);
        Assert.DoesNotContain("0f & 1f", output);
        Assert.Contains("default(int) & Il2CppStudio.Native.NativeIntrinsics.Reinterpret<int>(1f)", output);
        Assert.DoesNotContain("*(Vector4*)(*", output);
        Assert.Contains("*Il2CppStudio.Native.NativeIntrinsics.AsPointer<Vector4>(plane)", output);
    }

    [Fact]
    public void RepairConstrainedGenericObjectArgs_RewritesObjectCastsAndBaseReinterpret()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var baseType = compilation.FindType(typeof(GenericConstraintBase));
        var subType = compilation.FindType(typeof(GenericConstraintSub));
        var helperType = compilation.FindType(typeof(GenericConstraintApi));
        var intType = compilation.FindType(KnownTypeCode.Int32);
        var genericMethod = helperType.GetMethods(m => m.Name == "Clone").Single();

        // Clone<GenericConstraintSub>((object)num)
        var numDecl = new VariableDeclarationStatement(new PrimitiveType("int"), "num", new PrimitiveExpression(0));
        var numExpr = new IdentifierExpression("num");
        numExpr.AddAnnotation(new ResolveResult(intType));
        var objCast = new CastExpression(new PrimitiveType("object"), numExpr);
        var target1 = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("GenericConstraintApi")), "Clone")
        {
            TypeArguments = { new SimpleType("GenericConstraintSub") },
        };
        target1.TypeArguments.First().AddAnnotation(new TypeResolveResult(subType));
        var call1 = new InvocationExpression(target1, objCast);
        call1.AddAnnotation(new InvocationResolveResult(null, genericMethod, []));

        // Clone<GenericConstraintSub>(NativeIntrinsics.Reinterpret<GenericConstraintBase>(x))
        var reintBase = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret")
            {
                TypeArguments = { new SimpleType("GenericConstraintBase") },
            },
            new IdentifierExpression("x"));
        ((MemberReferenceExpression)reintBase.Target).TypeArguments.First().AddAnnotation(new TypeResolveResult(baseType));
        var target2 = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("GenericConstraintApi")), "Clone")
        {
            TypeArguments = { new SimpleType("GenericConstraintSub") },
        };
        target2.TypeArguments.First().AddAnnotation(new TypeResolveResult(subType));
        var call2 = new InvocationExpression(target2, reintBase);
        call2.AddAnnotation(new InvocationResolveResult(null, genericMethod, []));

        // GenericConstraintApi.Clone((object)num2)
        var num2Decl = new VariableDeclarationStatement(new PrimitiveType("int"), "num2", new PrimitiveExpression(0));
        var num2Expr = new IdentifierExpression("num2");
        num2Expr.AddAnnotation(new ResolveResult(intType));
        var target3 = new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("GenericConstraintApi")), "Clone");
        var call3 = new InvocationExpression(target3, new CastExpression(new PrimitiveType("object"), num2Expr));
        call3.AddAnnotation(new InvocationResolveResult(null, genericMethod, []));

        var tree = Tree(numDecl, new ExpressionStatement(call1), new ExpressionStatement(call2), num2Decl, new ExpressionStatement(call3));
        var flags = AstWalk.ScanFlags(tree);
        CompileFixups.Apply(tree, in flags, visibleInReference: null, compilation: compilation);
        var output = Render(tree);

        Assert.Contains("NativeIntrinsics.Reinterpret<GenericConstraintSub>(num)", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<GenericConstraintSub>(x)", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<global::Il2CppStudio.Tests.GenericConstraintBase>(num2)", output);
    }

    [Fact]
    public void RetargetDisjointFieldReceivers_RetargetsInstanceMethodOnWrongReceiver()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var typeType = compilation.FindType(typeof(Type));
        var dictType = compilation.FindType(typeof(Dictionary<object, object>));
        var tryGetValue = dictType.GetMethods(m => m.Name == "TryGetValue").First();

        var recv = new IdentifierExpression("typeHandle");
        recv.AddAnnotation(new ResolveResult(typeType));
        var mr = new MemberReferenceExpression(new ParenthesizedExpression(recv), "TryGetValue");
        var inv = new InvocationExpression(mr, new PrimitiveExpression("k"), new DirectionExpression(FieldDirection.Out, new IdentifierExpression("v")));
        inv.AddAnnotation(new InvocationResolveResult(null, tryGetValue, []));

        var tree = Tree(new ExpressionStatement(inv));
        CompileFixups.RetargetDisjointFieldReceivers(tree);
        var output = Render(tree);

        Assert.Contains("NativeIntrinsics.Reinterpret<System.Collections.Generic.Dictionary<object, object>>(typeHandle).TryGetValue(", output);
    }

    [Fact]
    public void RewriteRuntimeTypeHandleValueField_RewritesForNullOrCoreClr_SkipsForMonoModel()
    {
        static SyntaxTree MakeRthTree()
        {
            var rthDecl = new VariableDeclarationStatement(new SimpleType("RuntimeTypeHandle"), "h", new DefaultValueExpression(new SimpleType("RuntimeTypeHandle")));
            var assignVal = new ExpressionStatement(new AssignmentExpression(
                new MemberReferenceExpression(new IdentifierExpression("h"), "value"),
                new IdentifierExpression("ptr")));
            var readVal = new VariableDeclarationStatement(new SimpleType("nint"), "p",
                new MemberReferenceExpression(new IdentifierExpression("h"), "value"));
            return Tree(rthDecl, assignVal, readVal);
        }

        // Null model (default/CoreCLR behavior): rewrites .value to FromIntPtr/ToIntPtr.
        var coreTree = MakeRthTree();
        var coreFlags = AstWalk.ScanFlags(coreTree);
        CompileFixups.Apply(coreTree, in coreFlags, visibleInReference: null, model: null);
        var coreOut = Render(coreTree);
        Assert.Contains("global::System.RuntimeTypeHandle.FromIntPtr(ptr)", coreOut);
        Assert.Contains("global::System.RuntimeTypeHandle.ToIntPtr(h)", coreOut);

        // CoreCLR MetadataModel: rewrites .value to FromIntPtr/ToIntPtr.
        var emptyStats = new Il2CppStudio.Core.Metadata.MetadataStatistics(
            "39", "6000.3+", 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        var coreModel = new Il2CppStudio.Core.Metadata.MetadataModel(
            [new Il2CppStudio.Core.Metadata.AssemblyModel(0, "System.Private.CoreLib", "8.0.0.0", "", "", "System.Private.CoreLib.dll", [], [], 1)],
            [],
            emptyStats);
        var coreModelTree = MakeRthTree();
        var coreModelFlags = AstWalk.ScanFlags(coreModelTree);
        CompileFixups.Apply(coreModelTree, in coreModelFlags, visibleInReference: null, model: coreModel);
        var coreModelOut = Render(coreModelTree);
        Assert.Contains("global::System.RuntimeTypeHandle.FromIntPtr(ptr)", coreModelOut);
        Assert.Contains("global::System.RuntimeTypeHandle.ToIntPtr(h)", coreModelOut);

        // Mono MetadataModel: keeps RuntimeTypeHandle.value untouched (Mono mscorlib lacks FromIntPtr/ToIntPtr).
        var monoModel = new Il2CppStudio.Core.Metadata.MetadataModel(
            [new Il2CppStudio.Core.Metadata.AssemblyModel(0, "mscorlib", "4.0.0.0", "", "", "mscorlib.dll", [], [], 1)],
            [],
            emptyStats);
        var monoTree = MakeRthTree();
        var monoFlags = AstWalk.ScanFlags(monoTree);
        CompileFixups.Apply(monoTree, in monoFlags, visibleInReference: null, model: monoModel);
        var monoOut = Render(monoTree);
        Assert.Contains("h.value = ptr;", monoOut);
        Assert.Contains("nint p = h.value;", monoOut);
        Assert.DoesNotContain("FromIntPtr", monoOut);
        Assert.DoesNotContain("ToIntPtr", monoOut);
    }

    [Fact]
    public void RepairConstrainedGenericObjectArgs_ObjectLocalDoesNotThrowSelfChild()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var objType = compilation.FindType(KnownTypeCode.Object);
        var helperType = compilation.FindType(typeof(GenericConstraintApi));
        var genericMethod = helperType.GetMethods(m => m.Name == "Clone").Single();

        var arg = new IdentifierExpression("obj");
        arg.AddAnnotation(new ResolveResult(objType));
        var call = new InvocationExpression(
            new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("GenericConstraintApi")), "Clone"),
            arg);
        call.AddAnnotation(new InvocationResolveResult(null, genericMethod, []));

        var arg2 = new IdentifierExpression("obj2");
        arg2.AddAnnotation(new ResolveResult(objType));
        var castObj = new CastExpression(new PrimitiveType("object"), arg2);
        var call2 = new InvocationExpression(
            new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("GenericConstraintApi")), "Clone"),
            castObj);
        call2.AddAnnotation(new InvocationResolveResult(null, genericMethod, []));

        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj", new NullReferenceExpression()),
            new ExpressionStatement(call),
            new VariableDeclarationStatement(new PrimitiveType("object"), "obj2", new NullReferenceExpression()),
            new ExpressionStatement(call2));
        var flags = AstWalk.ScanFlags(tree);
        CompileFixups.Apply(tree, in flags, visibleInReference: null, compilation: compilation);
        var output = Render(tree);

        Assert.Contains("(global::Il2CppStudio.Tests.GenericConstraintBase)obj", output);
        Assert.Contains("(global::Il2CppStudio.Tests.GenericConstraintBase)(object)obj2", output);
    }

    [Fact]
    public void RetargetInvalidValueCasts_StructThisCastToOtherStructOrPrimitive()
    {
        using var pe = new PEFile(typeof(CompileFixupTests).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var selfStructType = compilation.FindType(typeof(StructCastSelf));
        var otherStructType = compilation.FindType(typeof(StructCastOther));
        var explicitStructType = compilation.FindType(typeof(StructCastWithExplicit));

        static SyntaxTree MakeStructTree(IType selfType, IType targetType, string targetName, bool castPrimitive)
        {
            AstType castAst = castPrimitive ? new PrimitiveType("ushort") : new SimpleType(targetName);
            if (!castPrimitive) castAst.AddAnnotation(new TypeResolveResult(targetType));
            var td = new TypeDeclaration
            {
                Name = selfType.Name,
                ClassType = ClassType.Struct,
                Members =
                {
                    new MethodDeclaration
                    {
                        Name = "Get",
                        ReturnType = new PrimitiveType("int"),
                        Body = new BlockStatement
                        {
                            new ReturnStatement(new CastExpression(castAst, new ThisReferenceExpression())),
                        },
                    },
                },
            };
            td.AddAnnotation(new TypeResolveResult(selfType));
            var tree = new SyntaxTree();
            tree.Members.Add(td);
            return tree;
        }

        // Positive: struct -> unrelated struct without op_Explicit -> Reinterpret
        var otherTree = MakeStructTree(selfStructType, otherStructType, nameof(StructCastOther), castPrimitive: false);
        CastFixups.RetargetInvalidValueCasts(otherTree, compilation);
        Assert.Contains("NativeIntrinsics.Reinterpret<StructCastOther>(this)", Render(otherTree));

        // Positive: struct -> ushort without op_Explicit -> Reinterpret
        var primTree = MakeStructTree(selfStructType, otherStructType, nameof(StructCastOther), castPrimitive: true);
        CastFixups.RetargetInvalidValueCasts(primTree, compilation);
        Assert.Contains("NativeIntrinsics.Reinterpret<ushort>(this)", Render(primTree));

        // Negative: struct with op_Explicit ushort -> preserved
        var explicitTree = MakeStructTree(explicitStructType, otherStructType, nameof(StructCastOther), castPrimitive: true);
        CastFixups.RetargetInvalidValueCasts(explicitTree, compilation);
        var explicitOut = Render(explicitTree);
        Assert.Contains("(ushort)this", explicitOut);
        Assert.DoesNotContain("Reinterpret", explicitOut);

        // Negative: struct -> same struct -> preserved
        var sameTree = MakeStructTree(selfStructType, selfStructType, nameof(StructCastSelf), castPrimitive: false);
        CastFixups.RetargetInvalidValueCasts(sameTree, compilation);
        var sameOut = Render(sameTree);
        Assert.Contains("(StructCastSelf)this", sameOut);
        Assert.DoesNotContain("Reinterpret", sameOut);
    }

    [Fact]
    public void RewriteUnresolvedDelegateCreations_HandlesReinterpretIntPtrAfterCastFixups()
    {
        // new Action((object)(int)NativeIntrinsics.Asm("a"), (IntPtr)(int)NativeIntrinsics.Asm("b"))
        var arg0 = new CastExpression(new PrimitiveType("object"),
            new CastExpression(new PrimitiveType("int"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm"),
                    new PrimitiveExpression("*(LocalExpr+0x0)"))));
        var arg1 = new CastExpression(new SimpleType("IntPtr"),
            new CastExpression(new PrimitiveType("int"),
                new InvocationExpression(new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm"),
                    new PrimitiveExpression("*(method.rgctx_data+0x10)"))));
        var oce = new ObjectCreateExpression(new SimpleType("Action"), arg0, arg1);
        var tree = Tree(new VariableDeclarationStatement(new SimpleType("Action"), "action", oce));
        var flags = AstWalk.ScanFlags(tree);
        CompileFixups.Apply(tree, in flags, visibleInReference: null);
        var output = Render(tree);
        Assert.DoesNotContain("new Action(", output);
        Assert.Contains("NativeIntrinsics.Reinterpret<Action>(", output);
    }

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }
}

internal sealed class ErasedPointerFieldFixture
{
    public List<int> items = null!;
}

internal sealed class ErasedGenericPointerFieldFixture<T>
{
    public List<T> items = null!;
}

internal static class ErasedGenericStaticMapFixture<TKey, TValue>
{
    public static bool TryAdd(TKey key, in TValue item) => true;
}

internal struct ErasedGenericInListFixture<T>
{
    public void Add(in T value) { }
}

internal sealed class ErasedGenericInListHolder<T>
{
    public ErasedGenericInListFixture<T> items = default;
}

internal sealed class ErasedBoxedStructCallFixture
{
    public struct IdInfo
    {
        public int Id;
        public IdInfo() => Id = 0;
    }

    public struct MultiFieldInfo
    {
        public int Value;
        public float Duration;
        public MultiFieldInfo() => (Value, Duration) = (0, 0f);
    }

    public static long Convert<T>(T value) where T : struct => 0;
}

internal interface IRecoveryBehaviour
{
}

internal abstract class RecoveryBehaviourBase : IRecoveryBehaviour
{
}

internal sealed class RecoveryBehaviourImpl : RecoveryBehaviourBase
{
    public RecoveryBehaviourImpl() { }
}

internal sealed class RecoveryConstrainedHolder<T> where T : class, IRecoveryBehaviour, new()
{
    public RecoveryConstrainedHolder(int handle) { }
}

internal interface IRecoverySecondBehaviour
{
}

internal sealed class RecoverySecondImpl : IRecoverySecondBehaviour
{
    public RecoverySecondImpl() { }
}

internal sealed class RecoveryDualHolder<TFirst, TSecond>
    where TFirst : class, IRecoveryBehaviour, new()
    where TSecond : class, IRecoverySecondBehaviour, new()
{
    public RecoveryDualHolder(int handle) { }
}

internal abstract class RecoveryComponentBase
{
}

internal sealed class RecoveryComponentImpl : RecoveryComponentBase
{
    public RecoveryComponentImpl() { }
}

internal sealed class RecoveryOtherComponentImpl : RecoveryComponentBase
{
    public RecoveryOtherComponentImpl() { }
}

internal static class RecoveryOverloadedApi
{
    public static void Register<T>(int mode = 0) where T : RecoveryComponentBase, new() { }
    public static void Register<T>(string? mode = null) where T : RecoveryComponentBase, new() { }
}

internal static class RecoveryComponentApi
{
    public static void Register<T>() where T : RecoveryComponentBase, new() { }
}

internal interface IRecoveryNode<T>
{
}

internal sealed class RecoveryNodeImpl : IRecoveryNode<RecoveryNodeImpl>
{
    public RecoveryNodeImpl() { }
}

internal static class RecoveryNodeApi
{
    public static void Register<T>() where T : IRecoveryNode<T>, new() { }
}

internal struct AddressOfValue
{
    public int Value;
    public AddressOfValue() => Value = 0;
}

internal struct RefDefaultState
{
    public int Field;
    public RefDefaultState() => Field = 0;
}

internal sealed class ReadonlyRefBox
{
    public int Field = 0;
}

internal struct ReadonlyRefShape
{
    public int Field;
    public ReadonlyRefShape() => Field = 0;
}

internal class SingletonFixtureComponent { }

internal class SingletonFixtureBase
{
    public static T? FindObjectOfType<T>() where T : SingletonFixtureComponent => default;
}

internal class SingletonFixture<T> : SingletonFixtureBase where T : SingletonFixtureComponent { }

internal class OutOfScopePair<T, U> { }

internal class SingletonMonoBase { }

internal class SingletonConcreteManager : SingletonMonoBase { }

internal abstract class SingletonConstraintHolder<T> : SingletonMonoBase where T : SingletonMonoBase { }

internal class SingletonCaller<T> where T : struct { }

internal interface AccessorFixture<T> where T : struct
{
    ref T Value { get; }
}

internal sealed class PairFixture<T1, T2>
{
    public T1 First = default!;
    public T2 Second = default!;
    public int Count = 0;
    public object Obj = null!;
}

internal class GenericConstraintBase { }

internal class GenericConstraintSub : GenericConstraintBase { }

internal static class GenericConstraintApi
{
    public static T Clone<T>(T original) where T : GenericConstraintBase => original;
}

internal struct StructCastSelf { public uint Value; public StructCastSelf() { Value = 0; } }

internal struct StructCastOther { public uint Value; public StructCastOther() { Value = 0; } }

internal struct StructCastWithExplicit
{
    public ushort Value;
    public StructCastWithExplicit() { Value = 0; }
    public static explicit operator ushort(StructCastWithExplicit s) => s.Value;
}
