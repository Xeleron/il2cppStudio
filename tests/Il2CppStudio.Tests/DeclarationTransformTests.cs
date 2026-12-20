using System.Linq;
using System.Text;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Decompilation.Transforms.ExplicitInterfaces;
using Il2CppStudio.Core.Decompilation.Transforms.Hygiene;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

/// <summary>
/// The declaration-side passes. Each needs two facts to agree before it rewrites a declaration, so the tests pin both
/// the shape that fires (checked against the Mono oracle while it was written) and the near miss that must stay put —
/// a pass that widens or qualifies on one signal alone is worse than the error it removes.
/// </summary>
public sealed class DeclarationTransformTests
{
    [Fact]
    public void NarrowsLocalWithCastStoreAndNarrowerSlot()
    {
        // `Widget widget = getWidget(uid) as Widget;` — the slot `Widget widget2 = widget;` is the second, independent signal.
        var tree = Tree(
            Declare("BaseWidget", "widget", Call("Spawn")),
            Assign("widget", new CastExpression(new SimpleType("Widget"), new IdentifierExpression("baseWidget"))),
            Declare("Widget", "widget2", new IdentifierExpression("widget")));

        LocalTypeNarrowing.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Widget widget = ", output);
        Assert.Contains("Widget widget2 = widget;", output);
    }

    [Fact]
    public void KeepsWideLocalWithoutNarrowerSlot()
    {
        // A single cast store is not enough: it may be a genuine conversion at one site.
        var tree = Tree(
            Declare("BaseWidget", "widget", Call("Spawn")),
            Assign("widget", new CastExpression(new SimpleType("Widget"), new IdentifierExpression("baseWidget"))));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("BaseWidget widget = ", Render(tree));
    }

    [Fact]
    public void WidensStateMachineLocalToEnumerator()
    {
        // `IEnumerator routine = OpenSomeMenu(…);` — the slot holds the interface, not the machine.
        var tree = Tree(
            Declare("_OpenUI_d__12", "routine", null),
            Assign("routine", Call("OpenUI")));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("IEnumerator routine", Render(tree));
    }

    [Fact]
    public void KeepsStateMachineLocalUsedAsReceiver()
    {
        // `routine.MoveNext()` needs the machine type itself; widening would be CS1061 at the call.
        var tree = Tree(
            Declare("_OpenUI_d__12", "routine", null),
            Assign("routine", Call("OpenUI")),
            new ExpressionStatement(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("routine"), "MoveNext"))));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("_OpenUI_d__12 routine", Render(tree));
    }

    [Fact]
    public void KeepsStateMachineLocalUsedAsParenthesizedReceiver()
    {
        // `(routine).__8__1` still needs the machine type: parentheses do not change the receiver.
        var tree = Tree(
            Declare("_OpenUI_d__12", "routine", null),
            Assign("routine", Call("OpenUI")),
            new ExpressionStatement(new MemberReferenceExpression(
                new ParenthesizedExpression(new IdentifierExpression("routine")), "__8__1")));

        LocalTypeNarrowing.Apply(tree);

        Assert.Contains("_OpenUI_d__12 routine", Render(tree));
    }

    [Fact]
    public void QualifiesNestedTypeThroughItsDeclaringType()
    {
        // Mono names `Event2D_Controller/CgEffectParam/Type`; `Type.SX` alone binds to System.Type (CS0117).
        var outer = new TypeDeclaration { Name = "Event2D_Controller", ClassType = ClassType.Class };
        var holder = new TypeDeclaration { Name = "CgEffectParam", ClassType = ClassType.Class };
        var nested = new TypeDeclaration { Name = "Type", ClassType = ClassType.Enum };
        nested.Members.Add(new EnumMemberDeclaration { Name = "SX" });
        holder.Members.Add(nested);
        outer.Members.Add(holder);
        outer.Members.Add(Method("Use", Statement(EnumMember("Type", "SX"))));

        var tree = new SyntaxTree();
        tree.Members.Add(outer);

        NestedTypeQualification.Apply(tree);

        Assert.Contains("CgEffectParam.Type.SX", Render(tree));
    }

    [Fact]
    public void KeepsNestedNameThatIsAlreadyInScope()
    {
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        var nested = new TypeDeclaration { Name = "Type", ClassType = ClassType.Enum };
        nested.Members.Add(new EnumMemberDeclaration { Name = "SX" });
        subject.Members.Add(nested);
        subject.Members.Add(Method("Use", Statement(EnumMember("Type", "SX"))));

        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        NestedTypeQualification.Apply(tree);

        var output = Render(tree);
        Assert.Contains("Type.SX;", output);
        Assert.DoesNotContain("Subject.Type", output);
    }

    [Fact]
    public void ReceiverBoundToInstanceMemberIsAValueName()
    {
        // `Value.Recycle()` where `Value` is an instance property: the receiver binds
        // to the property, so qualifying the same-named type would spell a CS0120. A local
        // of the same name binds the same way.
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        subject.Members.Add(new PropertyDeclaration { Name = "Value", ReturnType = new SimpleType("Value") });
        var access = new MemberReferenceExpression(new IdentifierExpression("Value"), "Recycle");
        subject.Members.Add(Method("Use", Statement(access)));
        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        Assert.True(AmbiguousTypeQualification.IsValueBoundName(access, "Value"));
        Assert.False(AmbiguousTypeQualification.IsValueBoundName(access, "Other"));

        // A field binds the same way (its name lives on the variable, not the declaration).
        var fieldAccess = new MemberReferenceExpression(new IdentifierExpression("Value"), "Recycle");
        var fieldSubject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        fieldSubject.Members.Add(new FieldDeclaration
        {
            ReturnType = new SimpleType("Value"),
            Variables = { new VariableInitializer("Value") },
        });
        fieldSubject.Members.Add(Method("Use", Statement(fieldAccess)));
        var fieldTree = new SyntaxTree();
        fieldTree.Members.Add(fieldSubject);

        Assert.True(AmbiguousTypeQualification.IsValueBoundName(fieldAccess, "Value"));

        var localAccess = new MemberReferenceExpression(new IdentifierExpression("Value"), "Recycle");
        var localSubject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        localSubject.Members.Add(Method("Use",
            new VariableDeclarationStatement(new SimpleType("Value"), "Value", new NullReferenceExpression()),
            Statement(localAccess)));
        var localTree = new SyntaxTree();
        localTree.Members.Add(localSubject);

        Assert.True(AmbiguousTypeQualification.IsValueBoundName(localAccess, "Value"));
    }

    [Fact]
    public void QualifiesKeywordAliasedNestedTypeInTypePosition()
    {
        // ILSpy prints a nested type of a keyword-aliased type through the alias (`decimal.DecCalc`),
        // which does not parse in a type position; the qualified System name does.
        var decCalc = new MemberType(new PrimitiveType("decimal"), "DecCalc");
        var tree = Tree(
            new VariableDeclarationStatement
            {
                Type = decCalc,
                Variables = { new VariableInitializer("result", new DefaultValueExpression(decCalc.Clone())) },
            },
            Statement(new InvocationExpression(
                new MemberReferenceExpression(new TypeReferenceExpression(new PrimitiveType("string")), "Concat"),
                new IdentifierExpression("a"), new IdentifierExpression("b"))));

        KeywordNestedTypeQualification.Apply(tree);

        var output = Render(tree);
        Assert.Contains("System.Decimal.DecCalc result", output);
        Assert.Contains("default(System.Decimal.DecCalc)", output);
        // Expression positions keep the alias: `string.Concat` is a member access, not a MemberType.
        Assert.Contains("string.Concat(a, b)", output);
        Assert.DoesNotContain("System.String.Concat", output);
    }

    [Fact]
    public void QualifiesKeywordAliasedNestedTypeInTypeArgument()
    {
        // `Reinterpret<string.TrimType>(…)` — the MemberType is a generic type argument (CS0119 as printed).
        var call = new InvocationExpression(
            new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret"))
        {
            Arguments = { new PrimitiveExpression(2) },
        };
        call.Target.AddChild(new MemberType(new PrimitiveType("string"), "TrimType"), Slots.TypeArgument);
        var tree = Tree(Statement(call));

        KeywordNestedTypeQualification.Apply(tree);

        Assert.Contains("Reinterpret<System.String.TrimType>(2)", Render(tree));
    }

    [Fact]
    public void AmbiguousQualificationSegmentsRelativeAndFull()
    {
        // Ambiguous across usings: qualify relative to the enclosing namespace when nested inside it.
        Assert.Equal(["Report", "Event"],
            AmbiguousTypeQualification.QualificationSegments(
                "Acme.Plugins.Report.Event", "Event",
                ["Acme.Plugins.Report.Event", "UnityEngine.Event"], "Acme.Plugins")!);
        // Not nested inside the enclosing namespace: qualify in full.
        Assert.Equal(["UnityEngine", "Vector3"],
            AmbiguousTypeQualification.QualificationSegments(
                "UnityEngine.Vector3", "Vector3",
                ["UnityEngine.Vector3", "System.Numerics.Vector3"], "Game.Test")!);
        // Unambiguous, unresolved-candidate, and global-namespace cases stay bare.
        Assert.Null(AmbiguousTypeQualification.QualificationSegments(
            "UnityEngine.Vector3", "Vector3", ["UnityEngine.Vector3"], "Game.Test"));
        Assert.Null(AmbiguousTypeQualification.QualificationSegments(
            "Other.Vector3", "Vector3", ["UnityEngine.Vector3", "System.Numerics.Vector3"], "Game.Test"));
        Assert.Null(AmbiguousTypeQualification.QualificationSegments(
            "Vector3", "Vector3", ["Vector3", "UnityEngine.Vector3"], "Game.Test"));
    }

    [Fact]
    public void NestedNamespacePreferenceOnlyForSingleNestedModelCandidate()
    {
        // Model candidate nested under the enclosing namespace; the reference-only competitor is outside it.
        Assert.Equal("Acme.Http.Widget",
            AmbiguousTypeQualification.NestedNamespacePreference(
                ["Acme.Http.Widget"], ["System.Net.Widget"], "Acme"));
        // No competitor, competitor also nested, candidate not nested, multiple model candidates: no preference.
        Assert.Null(AmbiguousTypeQualification.NestedNamespacePreference(
            ["Acme.Http.Widget"], [], "Acme"));
        Assert.Null(AmbiguousTypeQualification.NestedNamespacePreference(
            ["Acme.Http.Widget"], ["Acme.Other.Widget"], "Acme"));
        Assert.Null(AmbiguousTypeQualification.NestedNamespacePreference(
            ["Other.Widget"], ["System.Net.Widget"], "Acme"));
        Assert.Null(AmbiguousTypeQualification.NestedNamespacePreference(
            ["Acme.Http.Widget", "Acme.Widget"], ["System.Net.Widget"], "Acme"));
        Assert.Null(AmbiguousTypeQualification.NestedNamespacePreference(
            ["Acme.Http.Widget"], ["System.Net.Widget"], ""));
    }

    [Fact]
    public void NestedTypeMemberPreferenceRequiresUniqueNestedTypeOnModelCandidate()
    {
        var simple = new SimpleType("Host");
        _ = new MemberType(simple, "Mode");

        // Model candidate declares nested type Mode; reference competitor resolves and lacks it.
        Assert.Equal("App.Util.Host",
            AmbiguousTypeQualification.NestedTypeMemberPreference(
                simple, ["App.Util.Host"], ["System.Interop.Host"],
                (t, n) => t == "App.Util.Host" && n == "Mode",
                (t, n) => false));

        // Reference competitor also declares Mode -> ambiguous, no preference.
        Assert.Null(AmbiguousTypeQualification.NestedTypeMemberPreference(
            simple, ["App.Util.Host"], ["System.Interop.Host"],
            (t, n) => true,
            (t, n) => true));

        // Reference competitor unresolved (null) -> conservative, no preference.
        Assert.Null(AmbiguousTypeQualification.NestedTypeMemberPreference(
            simple, ["App.Util.Host"], ["System.Interop.Host"],
            (t, n) => true,
            (t, n) => null));

        // Model candidate lacks nested type -> no preference.
        Assert.Null(AmbiguousTypeQualification.NestedTypeMemberPreference(
            simple, ["App.Util.Host"], ["System.Interop.Host"],
            (t, n) => false,
            (t, n) => false));

        // Bare SimpleType (not a nested-type MemberType target) -> no preference.
        var bare = new SimpleType("Host");
        Assert.Null(AmbiguousTypeQualification.NestedTypeMemberPreference(
            bare, ["App.Util.Host"], ["System.Interop.Host"],
            (t, n) => true,
            (t, n) => false));
    }

    [Fact]
    public void KeepsRefAndByValueOverloadPair()
    {
        // Overloads differing only by a parameter's ref modifier are distinct legal C# members;
        // dropping one as a duplicate leaves call sites passed by ref with no matching overload (CS1615).
        var tree = new SyntaxTree();
        var type = new TypeDeclaration { Name = "T", ClassType = ClassType.Class };
        type.Members.Add(ParamMethod("M", ReferenceKind.None, withBody: true));
        type.Members.Add(ParamMethod("M", ReferenceKind.Ref, withBody: true));
        tree.Members.Add(type);

        DuplicateSignatureRemoval.Apply(tree);

        Assert.Equal(2, type.Members.Count);
        var output = Render(tree);
        Assert.Contains("void M(int x)", output);
        Assert.Contains("void M(ref int x)", output);
    }

    [Fact]
    public void DropsTrueDuplicateKeepingBody()
    {
        var tree = new SyntaxTree();
        var type = new TypeDeclaration { Name = "T", ClassType = ClassType.Class };
        var declarationOnly = ParamMethod("M", ReferenceKind.None, withBody: false);
        var withBody = ParamMethod("M", ReferenceKind.None, withBody: true);
        type.Members.Add(declarationOnly);
        type.Members.Add(withBody);
        tree.Members.Add(type);

        DuplicateSignatureRemoval.Apply(tree);

        Assert.Single(type.Members);
        Assert.Same(withBody, type.Members.First());
    }

    [Fact]
    public void KeepsExplicitImplementationsOfSameSignatureThroughDifferentInterfaces()
    {
        // IDictionary.GetEnumerator and IOrderedDictionary.GetEnumerator share one C# signature; the
        // declaring interface is part of the member identity, so only the true repeat is dropped.
        var type = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        var first = Method("GetEnumerator");
        first.ReturnType = new SimpleType("IDictionaryEnumerator");
        first.PrivateImplementationType = ExplicitMemberNames.QualifiedType("System.Collections.IDictionary");
        var second = Method("GetEnumerator");
        second.ReturnType = new SimpleType("IDictionaryEnumerator");
        second.PrivateImplementationType = ExplicitMemberNames.QualifiedType("System.Collections.Specialized.IOrderedDictionary");
        var duplicate = Method("GetEnumerator");
        duplicate.ReturnType = new SimpleType("IDictionaryEnumerator");
        duplicate.PrivateImplementationType = ExplicitMemberNames.QualifiedType("System.Collections.IDictionary");
        type.Members.Add(first);
        type.Members.Add(second);
        type.Members.Add(duplicate);

        var tree = new SyntaxTree();
        tree.Members.Add(type);

        DuplicateSignatureRemoval.Apply(tree);

        Assert.Equal(2, type.Members.Count);
        var output = Render(tree);
        Assert.Contains("global::System.Collections.IDictionary.GetEnumerator", output);
        Assert.Contains("global::System.Collections.Specialized.IOrderedDictionary.GetEnumerator", output);
    }

    private static MethodDeclaration ParamMethod(string name, ReferenceKind modifier, bool withBody) => new()
    {
        Name = name,
        ReturnType = new PrimitiveType("void"),
        Parameters = { new ParameterDeclaration { Type = new PrimitiveType("int"), Name = "x", ParameterModifier = modifier } },
        Body = withBody ? new BlockStatement() : null,
    };

    [Fact]
    public void MakesNestedTypeOfExposedSignaturePublic()
    {
        // A `public` member naming a `private` nested type is CS0050/CS0052.
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        subject.Members.Add(new TypeDeclaration
        {
            Name = "Helper",
            ClassType = ClassType.Class,
            Modifiers = Modifiers.Private,
        });
        var getter = Method("Get", new ReturnStatement(new NullReferenceExpression()));
        getter.ReturnType = new SimpleType("Helper");
        getter.Modifiers = Modifiers.Public;
        subject.Members.Add(getter);

        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        SignatureAccessibility.Apply(tree);

        Assert.Contains("public class Helper", Render(tree));
    }

    [Fact]
    public void KeepsNestedTypePrivateForPrivateMember()
    {
        var subject = new TypeDeclaration { Name = "Subject", ClassType = ClassType.Class };
        subject.Members.Add(new TypeDeclaration
        {
            Name = "Helper",
            ClassType = ClassType.Class,
            Modifiers = Modifiers.Private,
        });
        var getter = Method("Get", new ReturnStatement(new NullReferenceExpression()));
        getter.ReturnType = new SimpleType("Helper");
        subject.Members.Add(getter);

        var tree = new SyntaxTree();
        tree.Members.Add(subject);

        SignatureAccessibility.Apply(tree);

        Assert.Contains("private class Helper", Render(tree));
    }

    [Fact]
    public void RetargetStateMachineInterfaceLocals_DowncastsInterfaceElementInitializerToClass()
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var streamType = compilation.FindType(new FullTypeName("System.IO.Stream"));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;
        var listType = new ParameterizedType(listDef, [streamType]);
        var listId = new IdentifierExpression("items");
        listId.AddAnnotation(new ResolveResult(listType));
        var init = new IndexerExpression(listId, new PrimitiveExpression(0));
        var target = new TypeDeclaration
        {
            Name = "Target",
            ClassType = ClassType.Class,
            Members =
            {
                new MethodDeclaration
                {
                    Name = "Run",
                    ReturnType = new PrimitiveType("void"),
                    Body = new BlockStatement
                    {
                        new VariableDeclarationStatement(new SimpleType("MemoryStream"), "stream", init),
                    },
                },
            },
        };
        var tree = new SyntaxTree();
        tree.Members.Add(new NamespaceDeclaration("System.IO") { Members = { target } });

        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, compilation);

        Assert.Contains("MemoryStream stream = (MemoryStream)items[0];", Render(tree));
    }

    [Fact]
    public void RetargetStateMachineInterfaceLocals_RetargetsDelegateLocalToNestedFieldType()
    {
        SimpleType Delegate(params AstType[] args)
        {
            var type = new SimpleType("Func");
            foreach (var arg in args) type.TypeArguments.Add(arg);
            return type;
        }
        var display = new TypeDeclaration
        {
            Name = "DisplayClass",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = Delegate(new PrimitiveType("int"), new PrimitiveType("int")),
                    Variables = { new VariableInitializer("callback") },
                },
            },
        };
        var fieldAccess = new MemberReferenceExpression(new IdentifierExpression("DisplayClass"), "callback");
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(
                    Delegate(new PrimitiveType("int"), new PrimitiveType("bool")), "callback", fieldAccess),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("callback"),
                    AssignmentOperatorType.Assign,
                    new AssignmentExpression(
                        new MemberReferenceExpression(new IdentifierExpression("DisplayClass"), "callback"),
                        AssignmentOperatorType.Assign,
                        new NullReferenceExpression()))),
            },
        };
        var target = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { display, method } };
        var tree = new SyntaxTree();
        tree.Members.Add(target);

        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, null);

        Assert.Contains("Func<int, int> callback", Render(tree));
    }

    [Fact]
    public void RetargetStateMachineInterfaceLocals_KeepsDelegateLocalWhenWriteUsesDifferentMember()
    {
        SimpleType Delegate(params AstType[] args)
        {
            var type = new SimpleType("Func");
            foreach (var arg in args) type.TypeArguments.Add(arg);
            return type;
        }
        var display = new TypeDeclaration
        {
            Name = "DisplayClass",
            ClassType = ClassType.Class,
            Members =
            {
                new FieldDeclaration
                {
                    ReturnType = Delegate(new PrimitiveType("int"), new PrimitiveType("int")),
                    Variables = { new VariableInitializer("callback") },
                },
            },
        };
        var method = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(
                    Delegate(new PrimitiveType("int"), new PrimitiveType("bool")), "callback",
                    new MemberReferenceExpression(new IdentifierExpression("DisplayClass"), "callback")),
                new ExpressionStatement(new AssignmentExpression(
                    new IdentifierExpression("callback"),
                    AssignmentOperatorType.Assign,
                    new AssignmentExpression(
                        new MemberReferenceExpression(new IdentifierExpression("Other"), "callback"),
                        AssignmentOperatorType.Assign,
                        new NullReferenceExpression()))),
            },
        };
        var target = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class, Members = { display, method } };
        var tree = new SyntaxTree();
        tree.Members.Add(target);

        LocalTypeNarrowing.RetargetStateMachineInterfaceLocals(tree, null);

        Assert.Contains("Func<int, bool> callback", Render(tree));
    }

    [Fact]
    public void AmbiguousTypeQualification_QualifiesGenericSimpleTypeWithoutThrowing()
    {
        using var pe = new PEFile(typeof(object).Assembly.Location);
        var compilation = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var listDef = compilation.FindType(new TopLevelTypeName("System.Collections.Generic", "List", 1)).GetDefinition()!;

        var stats = new MetadataStatistics("39", "6000.0", 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        var sysList = new TypeModel
        {
            Index = 0, Name = "List", Namespace = "System.Collections.Generic", Token = 0, Flags = 0, Raw = default,
            GenericParameters = [], ImageName = "mscorlib.dll",
        };
        var otherList = new TypeModel
        {
            Index = 1, Name = "List", Namespace = "Other", Token = 0, Flags = 0, Raw = default,
            GenericParameters = [], ImageName = "Other.dll",
        };
        var model = new MetadataModel(
            [
                new AssemblyModel(0, "mscorlib", "4.0.0.0", "", "", "mscorlib.dll", [],
                    [
                        new NamespaceModel("System.Collections.Generic", [sysList]),
                        new NamespaceModel("Other", [otherList]),
                    ], 2),
            ], [sysList, otherList], stats);

        var genericRef = new SimpleType("List", new PrimitiveType("int"));
        genericRef.AddAnnotation(new TypeResolveResult(new ParameterizedType(listDef, [compilation.FindType(KnownTypeCode.Int32)])));
        var tree = new SyntaxTree();
        tree.Members.Add(new UsingDeclaration("System.Collections.Generic"));
        tree.Members.Add(new UsingDeclaration("Other"));
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(Method("Run", new VariableDeclarationStatement(genericRef, "items", new DefaultValueExpression(new PrimitiveType("object")))));
        tree.Members.Add(type);

        AmbiguousTypeQualification.Apply(tree, compilation, model);

        var output = Render(tree);
        Assert.Contains("System.Collections.Generic.List<int> items", output);
    }

    [Fact]
    public void AmbiguousTypeQualification_QualifiesShadowedEnumMember()
    {
        var stats = new MetadataStatistics("39", "6000.0", 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        var achEnum = new TypeModel
        {
            Index = 0, Name = "AchievementID", Namespace = "Achievement", Token = 0, Flags = 0,
            Raw = new Il2CppTypeDefinition { Bitfield = 0x2 },
            GenericParameters = [], ImageName = "Assembly-CSharp.dll",
        };
        achEnum.Fields.Add(new FieldModel(0, "None", 0, 0));
        var p1Enum = new TypeModel
        {
            Index = 1, Name = "AchievementID", Namespace = "P1", Token = 0, Flags = 0,
            Raw = new Il2CppTypeDefinition { Bitfield = 0x2 },
            GenericParameters = [], ImageName = "Assembly-CSharp.dll",
        };
        p1Enum.Fields.Add(new FieldModel(0, "None", 0, 0));
        p1Enum.Fields.Add(new FieldModel(1, "FirstMissionClear", 0, 0));
        var model = new MetadataModel(
            [
                new AssemblyModel(0, "Assembly-CSharp", "0.0.0.0", "", "", "Assembly-CSharp.dll", [],
                    [
                        new NamespaceModel("Achievement", [achEnum]),
                        new NamespaceModel("P1", [p1Enum]),
                    ], 2),
            ], [achEnum, p1Enum], stats);

        var tree = new SyntaxTree();
        var ns = new NamespaceDeclaration("Achievement");
        var type = new TypeDeclaration { Name = "AchievementSteam", ClassType = ClassType.Class };
        type.Members.Add(Method("Run", new ExpressionStatement(new InvocationExpression(
            new IdentifierExpression("Check"),
            new MemberReferenceExpression(new TypeReferenceExpression(new SimpleType("AchievementID")), "FirstMissionClear")))));
        ns.Members.Add(type);
        tree.Members.Add(ns);

        AmbiguousTypeQualification.Apply(tree, compilation: null, model);

        var output = Render(tree);
        Assert.Contains("P1.AchievementID.FirstMissionClear", output);

        // Also cover IdentifierExpression target when Achievement, P1, and P2 are all in scope.
        var p2Enum = new TypeModel
        {
            Index = 2, Name = "AchievementID", Namespace = "P2", Token = 0, Flags = 0,
            Raw = new Il2CppTypeDefinition { Bitfield = 0x2 },
            GenericParameters = [], ImageName = "Assembly-CSharp.dll",
        };
        p2Enum.Fields.Add(new FieldModel(0, "None", 0, 0));
        var multiModel = new MetadataModel(
            [
                new AssemblyModel(0, "Assembly-CSharp", "0.0.0.0", "", "", "Assembly-CSharp.dll", [],
                    [
                        new NamespaceModel("Achievement", [achEnum]),
                        new NamespaceModel("P1", [p1Enum]),
                        new NamespaceModel("P2", [p2Enum]),
                    ], 3),
            ], [achEnum, p1Enum, p2Enum], stats);
        var idTree = new SyntaxTree();
        idTree.Members.Add(new UsingDeclaration("P1"));
        idTree.Members.Add(new UsingDeclaration("P2"));
        var idNs = new NamespaceDeclaration("Achievement");
        var idType = new TypeDeclaration { Name = "AchievementSteam", ClassType = ClassType.Class };
        idType.Members.Add(Method("Run", new ExpressionStatement(new InvocationExpression(
            new IdentifierExpression("Check"),
            new MemberReferenceExpression(new IdentifierExpression("AchievementID"), "FirstMissionClear")))));
        idNs.Members.Add(idType);
        idTree.Members.Add(idNs);

        AmbiguousTypeQualification.Apply(idTree, compilation: null, multiModel);

        Assert.Contains("P1.AchievementID.FirstMissionClear", Render(idTree));
    }

    [Fact]
    public void InlinedCallReconstructor_HandlesUninitializedLocalAndTargetTypedDefault()
    {
        var tree = new SyntaxTree();
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        var callee = new MethodDeclaration
        {
            Name = "Reset",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new ThisReferenceExpression(), "value"),
                    new DefaultValueExpression(null))),
            },
        };
        var caller = new MethodDeclaration
        {
            Name = "Run",
            ReturnType = new PrimitiveType("void"),
            Body = new BlockStatement
            {
                new VariableDeclarationStatement(new PrimitiveType("int"), "uninit"),
                new ExpressionStatement(new AssignmentExpression(
                    new MemberReferenceExpression(new ThisReferenceExpression(), "value"),
                    new DefaultValueExpression(null))),
            },
        };
        type.Members.Add(callee);
        type.Members.Add(caller);
        tree.Members.Add(type);

        // Must not throw NullReferenceException on null VariableInitializer.Initializer or null DefaultValueExpression.Type.
        var ex = Record.Exception(() => InlinedCallReconstructor.Apply(tree, provider: null, declaringTypeFullName: "Target"));
        Assert.Null(ex);
    }

    private static VariableDeclarationStatement Declare(string type, string name, Expression? initializer) => new()
    {
        Type = new SimpleType(type),
        Variables = { new VariableInitializer(name, initializer) },
    };

    private static ExpressionStatement Assign(string name, Expression value) =>
        new(new AssignmentExpression(new IdentifierExpression(name), value));

    private static InvocationExpression Call(string name) => new(new IdentifierExpression(name));

    private static ExpressionStatement Statement(Expression expression) => new(expression);

    /// <summary>`Type.SX` — the bare nested-name reference the lift emits.</summary>
    private static Expression EnumMember(string type, string member) =>
        new MemberReferenceExpression(new IdentifierExpression(type), member);

    private static MethodDeclaration Method(string name, params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var statement in statements) body.Statements.Add(statement);
        return new MethodDeclaration
        {
            Name = name,
            ReturnType = new PrimitiveType("void"),
            Body = body,
        };
    }

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var tree = new SyntaxTree();
        var type = new TypeDeclaration { Name = "Target", ClassType = ClassType.Class };
        type.Members.Add(Method("Run", statements));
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
