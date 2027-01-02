using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Reference-copy publicizing rules: duplicated type full names stay public only in their home
/// assembly's copy (non-home copies are demoted, not merely skipped), and Unsafe.As carries the
/// allows-ref-struct anti-constraint the original BCL compilation predates.
/// </summary>
public sealed class ReferencePublicizerTests
{
    private static byte[] BuildModule(string assemblyName, Action<ModuleDefinition> populate)
    {
        var module = new ModuleDefinition(assemblyName + ".dll");
        var assembly = new AssemblyDefinition(assemblyName, new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        populate(module);
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }

    private static TypeDefinition AddType(ModuleDefinition module, string ns, string name,
        TypeAttributes attrs, TypeSignature? baseType = null)
    {
        var td = new TypeDefinition(ns, name, attrs) { BaseType = (baseType ?? module.CorLibTypeFactory.Object).ToTypeDefOrRef() };
        module.TopLevelTypes.Add(td);
        return td;
    }

    [Fact]
    public void DemotesDuplicatedTypeInNonHomeCopyOnly()
    {
        var bytes = BuildModule("ZString", module =>
        {
            // Already public in the source stub (like Mono.Security's RSAManaged): demotion, not just
            // skipping the publicize step, is what removes the ambiguity.
            AddType(module, "System", "Number", TypeAttributes.Public | TypeAttributes.Sealed);
            AddType(module, "System", "OtherInternal", TypeAttributes.NotPublic | TypeAttributes.Sealed);
        });

        var published = ModuleDefinition.FromBytes(ReferencePublicizer.Publicize(bytes, new HashSet<string> { "System.Number" }));

        var number = published.TopLevelTypes.Single(t => t.Name?.Value == "Number");
        Assert.NotEqual(TypeAttributes.Public, number.Attributes & TypeAttributes.VisibilityMask);
        var other = published.TopLevelTypes.Single(t => t.Name?.Value == "OtherInternal");
        Assert.Equal(TypeAttributes.Public, other.Attributes & TypeAttributes.VisibilityMask);
    }

    [Fact]
    public void TopLevelCompilerGeneratedTypeNameIsEscapedInStubReference()
    {
        // Generated C# calls _PrivateImplementationDetails_.ComputeStringHash;
        // the reference copy must carry that spelling, not the metadata name.
        var bytes = BuildModule("Game", module =>
        {
            var type = AddType(module, "", "<PrivateImplementationDetails>",
                TypeAttributes.NotPublic | TypeAttributes.Sealed | TypeAttributes.Abstract);
            var f = module.CorLibTypeFactory;
            type.Methods.Add(new MethodDefinition("ComputeStringHash",
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
                MethodSignature.CreateStatic(f.UInt32, [f.String])));
        });

        var published = ModuleDefinition.FromBytes(
            ReferencePublicizer.Publicize(bytes, null, null, isIl2CppStub: true));

        var type = published.TopLevelTypes.Single(t => t.Name?.Value == "_PrivateImplementationDetails_");
        Assert.Equal(TypeAttributes.Public, type.Attributes & TypeAttributes.VisibilityMask);
        Assert.Contains(type.Methods, m => m.Name?.Value == "ComputeStringHash");
    }

    [Fact]
    public void UnsafeAsGetsAllowByRefLikeAntiConstraint()
    {
        var bytes = BuildModule("mscorlib", module =>
        {
            var f = module.CorLibTypeFactory;
            var unsafeType = AddType(module, "System.Runtime.CompilerServices", "Unsafe",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);
            var tFrom = new GenericParameter("TFrom");
            var tTo = new GenericParameter("TTo");
            var sig = MethodSignature.CreateStatic(f.Void, 2,
                new[] { new ByReferenceTypeSignature(new GenericParameterSignature(GenericParameterType.Method, 0)) });
            var asMethod = new MethodDefinition("As", MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, sig);
            asMethod.GenericParameters.Add(tFrom);
            asMethod.GenericParameters.Add(tTo);
            unsafeType.Methods.Add(asMethod);
        });

        var published = ModuleDefinition.FromBytes(ReferencePublicizer.Publicize(bytes));

        var unsafeType = published.GetAllTypes().Single(t => t.Name?.Value == "Unsafe");
        var asMethod = unsafeType.Methods.Single(m => m.Name?.Value == "As");
        Assert.All(asMethod.GenericParameters, gp => Assert.True(gp.HasAllowByRefLike));
    }

    [Fact]
    public void ReadOnlyVirtualParameterGetsRequiredModifierOnlyInCompilerReference()
    {
        var bytes = BuildModule("Contracts", module =>
        {
            var f = module.CorLibTypeFactory;
            var type = AddType(module, "", "IReader",
                TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
            var byRef = new ByReferenceTypeSignature(f.Int32);
            var method = new MethodDefinition("Read", MethodAttributes.Public | MethodAttributes.Virtual | MethodAttributes.Abstract,
                MethodSignature.CreateInstance(f.Void, [byRef, byRef]));
            type.Methods.Add(method);
            var readonlyType = new TypeReference(module, f.CorLibScope, "System.Runtime.CompilerServices", "IsReadOnlyAttribute");
            var ctor = new MemberReference(readonlyType, ".ctor", MethodSignature.CreateInstance(f.Void));
            var readOnly = new ParameterDefinition(1, "readOnly", ParameterAttributes.In);
            readOnly.CustomAttributes.Add(new CustomAttribute(ctor, new CustomAttributeSignature()));
            method.ParameterDefinitions.Add(readOnly);
            method.ParameterDefinitions.Add(new ParameterDefinition(2, "input", ParameterAttributes.In));
        });

        static MethodSignature GetSignature(byte[] image) => ModuleDefinition.FromBytes(image)
            .TopLevelTypes.Single(t => t.Name?.Value == "IReader").Methods.Single().Signature!;

        Assert.All(GetSignature(ReferencePublicizer.Publicize(bytes)).ParameterTypes,
            p => Assert.IsType<ByReferenceTypeSignature>(p));
        var signature = GetSignature(ReferencePublicizer.Publicize(bytes, null, null, isIl2CppStub: true));
        var modifier = Assert.IsType<CustomModifierTypeSignature>(signature.ParameterTypes[0]);
        Assert.True(modifier.IsRequired);
        Assert.Equal("System.Runtime.InteropServices.InAttribute", modifier.ModifierType.FullName);
        Assert.IsType<ByReferenceTypeSignature>(modifier.BaseType);
        Assert.IsType<ByReferenceTypeSignature>(signature.ParameterTypes[1]);
    }

    [Fact]
    public void RestoresOriginalFieldNamesRenamedByFallbackBclOnlyUnderProof()
    {
        // A fallback BCL from another editor version renames private fields
        // (list -> _list, Item -> _item) keeping type/order. The reference copy
        // restores original metadata names only at the same position with a
        // normalized-equal name; a genuinely different name stays unbound.
        var bytes = BuildModule("mscorlib", module =>
        {
            var f = module.CorLibTypeFactory;
            var outer = AddType(module, "System.Collections.Generic", "Bag`1",
                TypeAttributes.Public | TypeAttributes.Sealed);
            var enumerator = new TypeDefinition("", "Enumerator",
                TypeAttributes.NestedPrivate | TypeAttributes.Sealed)
            { BaseType = f.Object.ToTypeDefOrRef() };
            outer.NestedTypes.Add(enumerator);
            foreach (var name in new[] { "_list", "_index", "_version", "_current", "_other" })
                enumerator.Fields.Add(new FieldDefinition(name,
                    FieldAttributes.Private, new FieldSignature(f.Int32)));
        });
        var original = new Dictionary<string, IReadOnlyList<string>>
        {
            ["System.Collections.Generic.Bag`1/Enumerator"] = ["list", "index", "version", "Current", "renamed"],
        };

        var published = ModuleDefinition.FromBytes(
            ReferencePublicizer.Publicize(bytes, null, null, isIl2CppStub: false, original));

        var enumerator = published.GetAllTypes().Single(t => t.Name?.Value == "Enumerator");
        Assert.Equal(["list", "index", "version", "Current", "_other"],
            enumerator.Fields.Select(f => f.Name?.Value));
        Assert.All(enumerator.Fields,
            f => Assert.Equal(FieldAttributes.Public, f.Attributes & FieldAttributes.FieldAccessMask));
    }

    [Fact]
    public void FieldRenameDeclinesOnCountMismatchOrCollision()
    {
        var bytes = BuildModule("mscorlib", module =>
        {
            var f = module.CorLibTypeFactory;
            var type = AddType(module, "System", "Pair", TypeAttributes.Public | TypeAttributes.Sealed);
            foreach (var name in new[] { "_item", "item" })
                type.Fields.Add(new FieldDefinition(name,
                    FieldAttributes.Private, new FieldSignature(f.Int32)));
        });

        // Collision: restoring "_item" -> "item" would duplicate the sibling.
        var collision = new Dictionary<string, IReadOnlyList<string>>
        {
            ["System.Pair"] = ["item", "item2"],
        };
        var published = ModuleDefinition.FromBytes(
            ReferencePublicizer.Publicize(bytes, null, null, isIl2CppStub: false, collision));
        Assert.Equal(["_item", "item"],
            published.TopLevelTypes.Single(t => t.Name?.Value == "Pair").Fields.Select(f => f.Name?.Value));

        // Count mismatch: position identity is unproven, nothing renames.
        var mismatch = new Dictionary<string, IReadOnlyList<string>>
        {
            ["System.Pair"] = ["item"],
        };
        published = ModuleDefinition.FromBytes(
            ReferencePublicizer.Publicize(bytes, null, null, isIl2CppStub: false, mismatch));
        Assert.Equal(["_item", "item"],
            published.TopLevelTypes.Single(t => t.Name?.Value == "Pair").Fields.Select(f => f.Name?.Value));
    }

    [Fact]
    public void DropsCustomAttributesWithUnresolvableArgumentTypes()
    {
        // Pristine class libraries can carry attributes whose argument enum lives in an
        // assembly the reference copy cannot resolve; writing must not fail wholesale.
        var bytes = BuildModule("mscorlib", module =>
        {
            var f = module.CorLibTypeFactory;
            var type = AddType(module, "System", "Widget", TypeAttributes.Public | TypeAttributes.Sealed);
            var attrType = AddType(module, "System", "WidgetAttribute",
                TypeAttributes.Public | TypeAttributes.Sealed);
            var missingScope = new AsmResolver.DotNet.AssemblyReference("Missing.Facade", new Version(1, 0, 0, 0));
            var missingEnum = new TypeReference(module, missingScope, "System.Security.Permissions", "PermissionFlag");
            var ctor = new MethodDefinition(".ctor",
                MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName,
                MethodSignature.CreateInstance(f.Void, [missingEnum.ToTypeSignature(true)]));
            attrType.Methods.Add(ctor);
            type.CustomAttributes.Add(new CustomAttribute(ctor,
                new CustomAttributeSignature(new CustomAttributeArgument(missingEnum.ToTypeSignature(true), 1))));
            // Compiler-significant attributes in an external corlib scope must survive:
            // stripping DefaultMember breaks every indexer use against the reference.
            var defaultMember = new TypeReference(module, f.CorLibScope,
                "System.Reflection", "DefaultMemberAttribute");
            var defaultMemberCtor = new MemberReference(defaultMember, ".ctor",
                MethodSignature.CreateInstance(f.Void, [f.String]));
            type.CustomAttributes.Add(new CustomAttribute(defaultMemberCtor,
                new CustomAttributeSignature(new CustomAttributeArgument(f.String, "Item"))));
            type.Fields.Add(new FieldDefinition("_value", FieldAttributes.Private, new FieldSignature(f.Int32)));
        });

        var published = ModuleDefinition.FromBytes(ReferencePublicizer.Publicize(bytes));

        var widget = published.TopLevelTypes.Single(t => t.Name?.Value == "Widget");
        Assert.Single(widget.CustomAttributes);
        Assert.Equal("DefaultMemberAttribute",
            widget.CustomAttributes[0].Constructor?.DeclaringType?.Name?.Value);
        Assert.Equal(FieldAttributes.Public,
            widget.Fields.Single().Attributes & FieldAttributes.FieldAccessMask);
    }

    [Fact]
    public void ComputedVisibilityMatchesPublicizerRulesWithoutReferenceDirectory()
    {
        // Interactive renders have no _references directory; visibility computed
        // from the publicizer's rules must match what Publicize would produce,
        // or inspect collapses cross-assembly private/internal calls that an
        // export binds (the inaccessible: native-call residue).
        using var pe = new PEFile(typeof(PublicizeVisibilityFixture).Assembly.Location);
        var resolver = new UniversalAssemblyResolver(pe.FileName, false, ".NETCoreApp,Version=v11.0");
        var compilation = new DecompilerTypeSystem(pe, resolver);
        var fixture = compilation.MainModule.TypeDefinitions
            .Single(t => t.Name == nameof(PublicizeVisibilityFixture));

        var hidden = fixture.Methods.Single(m => m.Name == "Hidden");
        var internalMethod = fixture.Methods.Single(m => m.Name == "Internal");
        var protectedVirtual = fixture.Methods.Single(m => m.Name == "ProtectedVirtual");
        var field = fixture.Fields.Single(f => f.Name == "_hidden");
        var property = fixture.Properties.Single(p => p.Name == "Value");

        Assert.True(ReferencePublicizer.IsVisibleAfterPublicizing(hidden, null));
        Assert.True(ReferencePublicizer.IsVisibleAfterPublicizing(internalMethod, null));
        Assert.True(ReferencePublicizer.IsVisibleAfterPublicizing(field, null));
        Assert.True(ReferencePublicizer.IsVisibleAfterPublicizing(property, null));
        // Protected virtuals stay protected so overrides keep matching.
        Assert.False(ReferencePublicizer.IsVisibleAfterPublicizing(protectedVirtual, null));
        // A duplicated type demoted in this copy publicizes nothing.
        var skip = new HashSet<string> { fixture.ReflectionName.Replace('+', '/') };
        Assert.False(ReferencePublicizer.IsVisibleAfterPublicizing(hidden, skip));
        Assert.False(ReferencePublicizer.IsVisibleAfterPublicizing(field, skip));
    }
}

internal class PublicizeVisibilityFixture
{
    private int _hidden = 1;

    private int Hidden() => _hidden;

    internal int Internal() => Hidden();

    protected virtual int ProtectedVirtual() => _hidden;

    private int Value { get; set; }
}
