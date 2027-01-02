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

    [Theory]
    [InlineData("type")]
    [InlineData("method")]
    [InlineData("private")]
    public void OnlyExposedConstraintsPromoteTheirExactNestedTypes(string mode)
    {
        var owner = new TypeDeclaration { Name = "Owner", Modifiers = Modifiers.Public };
        var bound = new TypeDeclaration { Name = "IBound", ClassType = ClassType.Interface, Modifiers = Modifiers.Private };
        owner.Members.Add(bound);
        var constraint = new Constraint { TypeParameter = new SimpleType("T"), BaseTypes = { new SimpleType("IBound") } };
        var parameter = new TypeParameterDeclaration { Name = "T" };
        if (mode == "type")
            owner.Members.Add(new TypeDeclaration
            {
                Name = "Box", Modifiers = Modifiers.Public, TypeParameters = { parameter }, Constraints = { constraint },
            });
        else
            owner.Members.Add(new MethodDeclaration
            {
                Name = "Run", ReturnType = new PrimitiveType("void"), Body = new BlockStatement(),
                Modifiers = mode == "private" ? Modifiers.Private : Modifiers.Public,
                TypeParameters = { parameter }, Constraints = { constraint },
            });
        var tree = new SyntaxTree { Members = { owner } };
        var files = new Dictionary<string, string> { ["Owner.cs"] = tree.ToString() };
        if (mode != "private") Assert.Contains("CS0703", string.Join("\n", CompileGate.Check(files, langVersion: "9.0").Diagnostics));
        SignatureAccessibility.Apply(tree);
        Assert.Equal(mode == "private" ? Modifiers.Private : Modifiers.Public, bound.Modifiers);
        files["Owner.cs"] = tree.ToString();
        var after = CompileGate.Check(files, langVersion: "9.0");
        Assert.True(after.Passed, string.Join("\n", after.Diagnostics.Append(tree.ToString())));
    }

    [Theory]
    [InlineData("method")]
    [InlineData("type")]
    [InlineData("conflict")]
    [InlineData("concrete")]
    public void OnlyDirectOpenArgumentsPropagateRequiredBoundsAcrossSignatures(string mode)
    {
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var owner = new TypeDefinition("Synthetic", "Owner`1", TypeAttributes.Public);
        var forward = new TypeDefinition("Synthetic", "Forward`1", TypeAttributes.Public);
        var required = new TypeDefinition("Synthetic", "Required`1", TypeAttributes.Public);
        var bound = new TypeDefinition("Synthetic", "Bound", TypeAttributes.NotPublic);
        var other = new TypeDefinition("Synthetic", "Other", TypeAttributes.Public);
        foreach (var type in new[] { owner, forward, required, bound, other })
        {
            module.TopLevelTypes.Add(type);
            type.BaseType = module.CorLibTypeFactory.Object.Type;
            if (type != bound && type != other) type.GenericParameters.Add(new GenericParameter("T"));
        }
        required.GenericParameters[0].Constraints.Add(new GenericParameterConstraint(bound));
        var open = new GenericParameterSignature(GenericParameterType.Type, 0);
        forward.BaseType = new GenericInstanceTypeSignature(required, false, [open]).ToTypeDefOrRef();
        var arg = mode == "method" ? new GenericParameterSignature(GenericParameterType.Method, 0) : open;
        var signature = new GenericInstanceTypeSignature(forward, false, [mode == "concrete" ? bound.ToTypeSignature(false) : arg]);
        var target = owner.GenericParameters[0];
        if (mode == "method")
        {
            var method = new MethodDefinition("Run", MethodAttributes.Public | MethodAttributes.Abstract | MethodAttributes.Virtual
                | MethodAttributes.NewSlot, MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, 1, [signature]));
            owner.Attributes |= TypeAttributes.Abstract;
            method.Attributes &= ~(MethodAttributes.Virtual | MethodAttributes.Abstract);
            method.GenericParameters.Add(new GenericParameter("U"));
            owner.Methods.Add(method);
            target = method.GenericParameters[0];
        }
        else owner.Fields.Add(new FieldDefinition("Data", FieldAttributes.Public, signature));
        if (mode == "conflict") target.Constraints.Add(new GenericParameterConstraint(other));
        StubAssemblyBuilder.PropagateSignatureConstraints(module);
        StubAssemblyBuilder.PropagateSignatureConstraints(module);
        StubAssemblyBuilder.WidenExposedSignatureTypes(module);
        Assert.Same(bound, Assert.Single(forward.GenericParameters[0].Constraints).Constraint);
        Assert.True(bound.IsPublic);
        if (mode == "method") Assert.Empty(owner.GenericParameters[0].Constraints);
        if (mode == "concrete") Assert.Empty(target.Constraints);
        else Assert.Same(mode == "conflict" ? other : bound, Assert.Single(target.Constraints).Constraint);
    }

    [Theory]
    [InlineData(MethodAttributes.Public)]
    [InlineData(MethodAttributes.Private)]
    [InlineData(MethodAttributes.Assembly)]
    public void InterfaceMethodConstraintTypeIsExposedWithTheInterface(MethodAttributes access)
    {
        // An interface member prints without an access modifier, so it is
        // public in the reconstruction whatever access metadata recorded;
        // its constraint type must be at least as accessible (CS0703).
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        var contract = new TypeDefinition("Synthetic", "IChannel",
            TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var bound = new TypeDefinition("Synthetic", "Bound", TypeAttributes.NotPublic);
        module.TopLevelTypes.Add(contract);
        module.TopLevelTypes.Add(bound);
        var method = new MethodDefinition("Run",
            access | MethodAttributes.Abstract | MethodAttributes.Virtual | MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(new GenericParameterSignature(GenericParameterType.Method, 0), 1, []));
        method.GenericParameters.Add(new GenericParameter("T"));
        method.GenericParameters[0].Constraints.Add(new GenericParameterConstraint(bound));
        contract.Methods.Add(method);
        StubAssemblyBuilder.WidenExposedSignatureTypes(module);
        Assert.True(bound.IsPublic);
    }

    [Theory]
    [InlineData(true)]
    [InlineData(false)]
    public void IndexerValueNameReservesTheImplicitSetterInputOnly(bool hasSetter)
    {
        var module = new ModuleDefinition("Synthetic");
        var type = new TypeDefinition("Synthetic", "Indexed", TypeAttributes.Public);
        module.TopLevelTypes.Add(type);
        var integer = module.CorLibTypeFactory.Int32;
        var getter = new MethodDefinition("get_Item", MethodAttributes.Public, MethodSignature.CreateInstance(integer, [integer, integer]));
        var setter = new MethodDefinition("set_Item", MethodAttributes.Public, MethodSignature.CreateInstance(module.CorLibTypeFactory.Void, [integer, integer, integer]));
        foreach (var accessor in new[] { getter, setter })
        {
            type.Methods.Add(accessor);
            accessor.ParameterDefinitions.Add(new ParameterDefinition(1, "value", 0));
            accessor.ParameterDefinitions.Add(new ParameterDefinition(2, "index", 0));
        }
        setter.ParameterDefinitions.Add(new ParameterDefinition(3, "value", 0));
        var property = new PropertyDefinition("Item", 0, PropertySignature.CreateInstance(integer, [integer, integer]));
        type.Properties.Add(property);
        property.Semantics.Add(new MethodSemantics(getter, MethodSemanticsAttributes.Getter));
        if (hasSetter) property.Semantics.Add(new MethodSemantics(setter, MethodSemanticsAttributes.Setter));
        StubAssemblyBuilder.RepairIndexerParameterNames(type);
        Assert.Equal(hasSetter ? "index2" : "value", getter.ParameterDefinitions[0].Name!.Value);
        Assert.Equal(getter.ParameterDefinitions[0].Name, setter.ParameterDefinitions[0].Name);
        Assert.Equal("value", setter.ParameterDefinitions[2].Name!.Value);
    }
}
