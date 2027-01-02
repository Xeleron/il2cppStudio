using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.Semantics;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Provenance;
using Attribute = ICSharpCode.Decompiler.CSharp.Syntax.Attribute;

namespace Il2CppStudio.Tests;

public sealed class DeclarationIdentityTests
{
    [Theory]
    [InlineData("field", "CS0052")]
    [InlineData("property", "CS0053")]
    [InlineData("conversion-parameter", "CS0057")]
    [InlineData("conversion-result", "CS0056")]
    public void QualifiedExposureFollowsTheExactOwnerAndCompiles(string kind, string diagnostic)
    {
        var owner = new TypeDeclaration { Name = "Owner", Modifiers = Modifiers.Public };
        var group = new TypeDeclaration { Name = "Group", Modifiers = Modifiers.Internal };
        var item = new TypeDeclaration { Name = "Item", Modifiers = Modifiers.Public };
        var unrelated = new TypeDeclaration { Name = "Item", Modifiers = Modifiers.Private };
        group.Members.Add(item);
        owner.Members.Add(group);
        owner.Members.Add(unrelated);
        var type = new MemberType(new SimpleType("Group"), "Item");
        if (kind == "field")
            owner.Members.Add(new FieldDeclaration
            {
                Modifiers = Modifiers.Public, ReturnType = type.MakeArrayType(),
                Variables = { new VariableInitializer("Data") },
            });
        else if (kind == "property")
            owner.Members.Add(new PropertyDeclaration
            {
                Name = "Data", Modifiers = Modifiers.Public, ReturnType = type, Getter = new Accessor(),
            });
        else
            owner.Members.Add(new OperatorDeclaration
            {
                OperatorType = OperatorType.Implicit, Modifiers = Modifiers.Public | Modifiers.Static,
                ReturnType = kind == "conversion-result" ? type : new SimpleType("Owner"),
                Parameters = { new ParameterDeclaration { Name = "x", Type = kind == "conversion-result" ? new SimpleType("Owner") : type } },
                Body = new BlockStatement { new ReturnStatement(new NullReferenceExpression()) },
            });
        var tree = new SyntaxTree { Members = { owner } };
        var files = new Dictionary<string, string> { ["Owner.cs"] = tree.ToString() };
        Assert.Contains(diagnostic, string.Join("\n", CompileGate.Check(files, langVersion: "9.0").Diagnostics));
        SignatureAccessibility.Apply(tree);
        Assert.Equal(Modifiers.Public, group.Modifiers);
        Assert.Equal(Modifiers.Private, unrelated.Modifiers);
        files["Owner.cs"] = tree.ToString();
        var after = CompileGate.Check(files, langVersion: "9.0");
        Assert.True(after.Passed, string.Join("\n", after.Diagnostics.Append(files["Owner.cs"])));
    }

    [Theory]
    [InlineData(FieldAttributes.Public, TypeAttributes.NestedPublic)]
    [InlineData(FieldAttributes.FamilyAndAssembly, TypeAttributes.NestedAssembly)]
    [InlineData(FieldAttributes.Private, TypeAttributes.NestedPrivate)]
    public void ModifiedFieldExposesOnlyTheUnderlyingType(FieldAttributes access, TypeAttributes expected)
    {
        var module = new ModuleDefinition("Synthetic");
        var owner = new TypeDefinition("Synthetic", "Owner", TypeAttributes.Public);
        module.TopLevelTypes.Add(owner);
        var modifier = new TypeDefinition(null, "Modifier", TypeAttributes.NestedPrivate);
        var storage = new TypeDefinition(null, "Storage", TypeAttributes.NestedPrivate);
        owner.NestedTypes.Add(modifier);
        owner.NestedTypes.Add(storage);
        owner.Fields.Add(new FieldDefinition("Value", access,
            new CustomModifierTypeSignature(modifier, true, storage.ToTypeSignature(false))));
        StubAssemblyBuilder.WidenExposedSignatureTypes(module);
        Assert.Equal(expected, storage.Attributes & TypeAttributes.VisibilityMask);
        Assert.True(modifier.IsNestedPrivate);
    }

    [Theory]
    [InlineData(Modifiers.Private)]
    [InlineData(Modifiers.Internal)]
    public void NestedHelperDoesNotExposeItselfThroughItsOwnPublicFields(Modifiers access)
    {
        var owner = new TypeDeclaration { Name = "Owner", Modifiers = Modifiers.Public };
        var helper = new TypeDeclaration { Name = "Helper", Modifiers = access };
        helper.Members.Add(new FieldDeclaration
        {
            Modifiers = Modifiers.Public | Modifiers.Static, ReturnType = new SimpleType("Helper"),
            Variables = { new VariableInitializer("Instance") },
        });
        helper.Members.Add(new FieldDeclaration
        {
            Modifiers = Modifiers.Public,
            ReturnType = new SimpleType("Storage") { TypeArguments = { new PrimitiveType("int") } },
            Variables = { new VariableInitializer("Data") },
        });
        owner.Members.Add(helper);
        var tree = new SyntaxTree { Members = { owner } };
        SignatureAccessibility.Apply(tree);
        Assert.Equal(access, helper.Modifiers);
        var result = CompileGate.Check(new Dictionary<string, string>
        {
            ["Owner.cs"] = "internal class Storage<T> {}\n" + tree,
        }, langVersion: "9.0");
        Assert.True(result.Passed, string.Join("\n", result.Diagnostics.Append(tree.ToString())));
    }

    [Fact]
    public void ExposingHelperAlsoExposesItsPublicFieldType()
    {
        var owner = new TypeDeclaration { Name = "Owner", Modifiers = Modifiers.Public };
        var helper = new TypeDeclaration { Name = "Helper", Modifiers = Modifiers.Internal };
        var data = new TypeDeclaration { Name = "Data", Modifiers = Modifiers.Private };
        owner.Members.Add(helper);
        owner.Members.Add(data);
        owner.Members.Add(new FieldDeclaration
        {
            Modifiers = Modifiers.Public, ReturnType = new SimpleType("Helper"),
            Variables = { new VariableInitializer("Current") },
        });
        helper.Members.Add(new FieldDeclaration
        {
            Modifiers = Modifiers.Public, ReturnType = new SimpleType("Data"),
            Variables = { new VariableInitializer("Value") },
        });
        SignatureAccessibility.Apply(new SyntaxTree { Members = { owner } });
        Assert.Equal(Modifiers.Public, helper.Modifiers);
        Assert.Equal(Modifiers.Public, data.Modifiers);
    }

    [Theory]
    [InlineData(TypeAttributes.NotPublic, FieldAttributes.Public, TypeAttributes.NestedAssembly)]
    [InlineData(TypeAttributes.Public, FieldAttributes.Assembly, TypeAttributes.NestedAssembly)]
    [InlineData(TypeAttributes.Public, FieldAttributes.Private, TypeAttributes.NestedPrivate)]
    [InlineData(TypeAttributes.Public, FieldAttributes.Public, TypeAttributes.NestedPublic)]
    public void FieldVisibilityFollowsTheExactGenericArgument(TypeAttributes ownerAccess, FieldAttributes fieldAccess,
        TypeAttributes expected)
    {
        var module = new ModuleDefinition("Declarations", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var owner = new TypeDefinition("Synthetic", "Owner", ownerAccess);
        var container = new TypeDefinition("Synthetic", "Container", TypeAttributes.NotPublic);
        module.TopLevelTypes.Add(owner);
        module.TopLevelTypes.Add(container);
        var nested = new TypeDefinition(null, "_Item", TypeAttributes.NestedPrivate);
        var other = new TypeDefinition(null, "_Item", TypeAttributes.NestedPrivate);
        container.NestedTypes.Add(nested);
        owner.NestedTypes.Add(other);
        var outer = new TypeReference(module, module.CorLibTypeFactory.CorLibScope, "System", "Tuple`1");
        var sig = new GenericInstanceTypeSignature(outer, false, [nested.ToTypeSignature(false).MakeSzArrayType()]);
        owner.Fields.Add(new FieldDefinition("Value", fieldAccess, new FieldSignature(sig)));
        StubAssemblyBuilder.WidenExposedSignatureTypes(module);
        Assert.Equal(expected, nested.Attributes & TypeAttributes.VisibilityMask);
        Assert.Equal(TypeAttributes.NestedPrivate, other.Attributes & TypeAttributes.VisibilityMask);
        Assert.Equal(expected == TypeAttributes.NestedPublic, container.IsPublic);
    }

    [Theory]
    [InlineData("System.IO.Stream", "Stream", "global::System.IO.Stream")]
    [InlineData("System.Environment+SpecialFolder", "SpecialFolder", "global::System.Environment.SpecialFolder")]
    [InlineData("System.IO.Stream", "Unknown", "Unknown")]
    public void QualifiesOnlyIdentifiedDeclarationTypes(string fullName, string spelling, string expected)
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var type = ts.FindType(new FullTypeName(fullName));
        Assert.NotEqual(TypeKind.Unknown, type.Kind);
        var node = new SimpleType(spelling);
        node.AddAnnotation(new TypeResolveResult(type));
        var field = new FieldDeclaration { ReturnType = node };
        var tree = new SyntaxTree { Members = { new TypeDeclaration { Name = "Owner", Members = { field } } } };
        CompileFixups.QualifyDeclarationTypes(tree);
        Assert.Equal(expected, field.ReturnType!.ToString());
    }

    [Fact]
    public void PreservesImportedNamesAndUnresolvedAttributeNames()
    {
        using var pe = new PEFile(typeof(string).Assembly.Location);
        var ts = new DecompilerTypeSystem(pe, new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0"));
        var node = new SimpleType("Stream");
        node.AddAnnotation(new TypeResolveResult(ts.FindType(new FullTypeName("System.IO.Stream"))));
        var bound = new SimpleType("Obsolete");
        bound.AddAnnotation(new TypeResolveResult(ts.FindType(new FullTypeName("System.ObsoleteAttribute"))));
        var owner = new TypeDeclaration { Name = "Owner" };
        owner.Attributes.Add(new AttributeSection(new Attribute { Type = bound }));
        owner.Attributes.Add(new AttributeSection(new Attribute { Type = new SimpleType("SpecialName") }));
        owner.Attributes.Add(new AttributeSection(new Attribute { Type = new MemberType(new SimpleType("Other"), "IndexerName") }));
        owner.Members.Add(new FieldDeclaration { ReturnType = node });
        var tree = new SyntaxTree { Members = { new UsingDeclaration("System.IO"), owner } };
        CompileFixups.StripSpecialNameAttributes(tree);
        CompileFixups.QualifyDeclarationTypes(tree);
        Assert.NotNull(node.Parent);
        Assert.Equal(["global::System.ObsoleteAttribute", "SpecialName", "Other.IndexerName"],
            owner.Attributes.SelectMany(a => a.Attributes).Select(a => a.Type!.ToString()));
    }
}
