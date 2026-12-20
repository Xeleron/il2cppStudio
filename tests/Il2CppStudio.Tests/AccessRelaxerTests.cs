using System.Reflection.Metadata.Ecma335;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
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

/// <summary>
/// C# adds a qualifier rule on top of metadata's protected access: inside a derived class a protected
/// member may only be accessed through a receiver of the derived class (or a subclass of it). Native IL
/// has no such restriction, so a base-typed receiver that the lifter preserves prints CS1540. The pass
/// widens exactly that shape to internal, leaves derived-typed receivers alone, and handles nested
/// types in one tree as well as declarations in another tree through the collected token.
/// </summary>
public sealed class AccessRelaxerTests
{
    [Fact]
    public void CollectsProtectedAccessThroughRejectedQualifierAndWidensDeclaringTree()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-accessrelaxer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var badTree = decompiler.DecompileType(new FullTypeName("Proto.Derived"));
            var collected = AccessRelaxer.ScanCrossTypeAccesses(badTree);
            Assert.Equal(3, collected.Count);
            Assert.Contains(collected, entry => entry.DeclaringTypeFullName == "Proto.Base");

            // A derived-typed receiver is legal and must not request any widening.
            var goodTree = decompiler.DecompileType(new FullTypeName("Proto.QuietDerived"));
            Assert.Empty(AccessRelaxer.ScanCrossTypeAccesses(goodTree));

            var tokens = collected.Select(entry => entry.Token).ToHashSet();
            var baseTree = decompiler.DecompileType(new FullTypeName("Proto.Base"));
            AccessRelaxer.Apply(baseTree, tokens);
            var output = Render(baseTree);
            Assert.Contains("internal void Hidden()", output);
            Assert.Contains("internal int hidden;", output);
            Assert.True(output.Contains("protected internal virtual int pushed"), output);

            // An override in another tree widens with its base, or the pair is CS0507.
            var overrideTree = decompiler.DecompileType(new FullTypeName("Proto.OverrideDerived"));
            Assert.NotEmpty(AccessRelaxer.UnmetOverrideBaseTokens(overrideTree, new HashSet<uint>()));
            Assert.Empty(AccessRelaxer.UnmetOverrideBaseTokens(overrideTree, tokens));
            AccessRelaxer.Apply(overrideTree, tokens);
            Assert.Contains("protected internal override int pushed", Render(overrideTree));
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void WidensIndirectSameNameOverloadTokenForDerivedOverride()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-accessrelaxer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var callerTree = decompiler.DecompileType(new FullTypeName("Proto.OverloadCaller"));
            var collected = AccessRelaxer.ScanCrossTypeAccesses(callerTree);
            Assert.Single(collected);
            var tokens = collected.Select(entry => entry.Token).ToHashSet();

            var baseTree = decompiler.DecompileType(new FullTypeName("Proto.Base"));
            var baseFlags = AstWalk.ScanFlags(baseTree);
            var propagated = AccessRelaxer.Apply(baseTree, tokens, in baseFlags);
            var baseOutput = Render(baseTree);
            Assert.Contains("protected internal virtual void Ping(int", baseOutput);
            Assert.Contains("protected internal virtual void Ping(string", baseOutput);

            var baseDef = typeSystem.MainModule.TypeDefinitions.First(t => t.Name == "Base");
            var pingString = baseDef.Methods.First(m => m.Name == "Ping" && m.Parameters.Count == 1
                && m.Parameters[0].Type.FullName == "System.String");
            var stringToken = (uint)MetadataTokens.GetToken(pingString.MetadataToken);
            Assert.DoesNotContain(stringToken, tokens);
            Assert.Contains(propagated, entry => entry.Token == stringToken && entry.DeclaringTypeFullName == "Proto.Base");

            var union = new HashSet<uint>(tokens);
            foreach (var entry in propagated) union.Add(entry.Token);
            var derivedTree = decompiler.DecompileType(new FullTypeName("Proto.OverloadDerived"));
            Assert.NotEmpty(AccessRelaxer.UnmetOverrideBaseTokens(derivedTree, tokens));
            Assert.Empty(AccessRelaxer.UnmetOverrideBaseTokens(derivedTree, union));
            AccessRelaxer.Apply(derivedTree, union);
            Assert.Contains("protected internal override void Ping(string", Render(derivedTree));
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void WidensProtectedAccessThroughSiblingQualifierInsideOneTree()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-accessrelaxer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var outerTree = decompiler.DecompileType(new FullTypeName("Proto.Outer"));
            // No tokens are handed in: the in-tree scan has to find the violation itself.
            AccessRelaxer.Apply(outerTree, new HashSet<uint>());
            var output = Render(outerTree);
            Assert.Contains("internal void Hidden()", output);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void WidensWhenReceiverAnnotationWasDropped()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-accessrelaxer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var tree = decompiler.DecompileType(new FullTypeName("Proto.Derived"));
            var baseDef = typeSystem.MainModule.TypeDefinitions.First(t => t.Name == "Base");
            var hidden = baseDef.Methods.First(m => m.Name == "Hidden");
            // A later pass rebuilt the receiver node without its resolution annotation. Only the
            // printed local declaration (`Base P_0`) names the qualifier type.
            var bad = tree.Descendants.OfType<MethodDeclaration>().First(m => m.Name == "Bad");
            var call = bad.Descendants.OfType<InvocationExpression>()
                .First(i => i.Target is MemberReferenceExpression { MemberName: "Hidden" });
            var rebuilt = new MemberReferenceExpression(new IdentifierExpression("P_0"), "Hidden");
            rebuilt.AddAnnotation(new MemberResolveResult(null, hidden));
            call.Target.ReplaceWith(rebuilt);

            var collected = AccessRelaxer.ScanCrossTypeAccesses(tree);
            Assert.Contains(collected, entry => entry.DeclaringTypeFullName == "Proto.Base"
                && entry.Token == (uint)MetadataTokens.GetToken(hidden.MetadataToken));
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void WidensSynthesizedMemberAccessWithoutMemberOrReceiverAnnotations()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-accessrelaxer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var tree = decompiler.DecompileType(new FullTypeName("Proto.Derived"));
            var baseDef = typeSystem.MainModule.TypeDefinitions.First(t => t.Name == "Base");
            var hidden = baseDef.Methods.First(m => m.Name == "Hidden");
            var pushed = baseDef.Properties.First(p => p.Name == "pushed");
            var bad = tree.Descendants.OfType<MethodDeclaration>().First(m => m.Name == "Bad");
            // Synthesized nodes from inlined-call/getter restoration carry no member annotation and
            // a rebuilt receiver without a type annotation; only the printed receiver declaration names Base.
            var call = bad.Descendants.OfType<InvocationExpression>()
                .First(i => i.Target is MemberReferenceExpression { MemberName: "Hidden" });
            call.ReplaceWith(new InvocationExpression(
                new MemberReferenceExpression(new IdentifierExpression("P_0"), "Hidden")));
            var badProp = tree.Descendants.OfType<MethodDeclaration>().First(m => m.Name == "BadProp");
            var propAccess = badProp.Descendants.OfType<MemberReferenceExpression>()
                .First(m => m.MemberName == "pushed");
            propAccess.ReplaceWith(new MemberReferenceExpression(new IdentifierExpression("P_0"), "pushed"));

            var collected = AccessRelaxer.ScanCrossTypeAccesses(tree);
            Assert.Contains(collected, entry => entry.Token == (uint)MetadataTokens.GetToken(hidden.MetadataToken));
            Assert.Contains(collected, entry => entry.Token == (uint)MetadataTokens.GetToken(pushed.MetadataToken));
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void RetargetedConcreteCastReceiverIsLegalEvenWithStaleBaseAnnotation()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-accessrelaxer-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);

            var tree = decompiler.DecompileType(new FullTypeName("Proto.Derived"));
            var baseDef = typeSystem.MainModule.TypeDefinitions.First(t => t.Name == "Base");
            // The shared-generic cast recovery rewrites the base-typed cast to the concrete
            // derived type; the cast node still carries the base receiver's annotation.
            foreach (var access in tree.Descendants.OfType<MemberReferenceExpression>()
                .Where(m => m.MemberName is "Hidden" or "hidden" or "pushed").ToList())
            {
                var staleCastType = new SimpleType("Derived");
                staleCastType.AddAnnotation(new TypeResolveResult(baseDef));
                access.Target = new ParenthesizedExpression(new CastExpression(
                    staleCastType,
                    new ParenthesizedExpression(new CastExpression(new PrimitiveType("object"), new ThisReferenceExpression()))));
            }

            Assert.Empty(AccessRelaxer.ScanCrossTypeAccesses(tree));
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }

    internal static void BuildModule(string path)
    {
        var module = new ModuleDefinition("Scratch.dll");
        var assembly = new AssemblyDefinition("Scratch", new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        var f = module.CorLibTypeFactory;

        TypeDefinition BaseType(TypeDefinition? owner, string name, TypeAttributes attrs)
        {
            var td = new TypeDefinition("Proto", name, attrs) { BaseType = f.Object.ToTypeDefOrRef() };
            if (owner is null) module.TopLevelTypes.Add(td);
            else owner.NestedTypes.Add(td);
            return td;
        }

        (FieldDefinition Field, MethodDefinition Method) AddProtectedMembers(TypeDefinition owner)
        {
            var field = new FieldDefinition("hidden", FieldAttributes.Family, f.Int32);
            owner.Fields.Add(field);
            var method = new MethodDefinition("Hidden",
                MethodAttributes.Family | MethodAttributes.HideBySig,
                MethodSignature.CreateInstance(f.Void));
            var body = new CilMethodBody();
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
            method.CilMethodBody = body;
            owner.Methods.Add(method);
            return (field, method);
        }

        void AddAccessMethod(TypeDefinition owner, TypeSignature receiverType, TypeDefinition declaring,
            FieldDefinition field, MethodDefinition method, string name)
        {
            var accessor = new MethodDefinition(name,
                MethodAttributes.Public | MethodAttributes.HideBySig,
                MethodSignature.CreateInstance(f.Void, new[] { receiverType }));
            var body = new CilMethodBody();
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldarg_1));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_I4_1));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Stfld, field));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldarg_1));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Callvirt,
                new MemberReference(declaring, method.Name, method.Signature)));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
            accessor.CilMethodBody = body;
            owner.Methods.Add(accessor);
        }

        var baseType = BaseType(null, "Base", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var (baseField, baseMethod) = AddProtectedMembers(baseType);
        var baseProp = new PropertyDefinition("pushed", PropertyAttributes.None, new PropertySignature(CallingConventionAttributes.HasThis, f.Int32, Array.Empty<TypeSignature>()));
        baseType.Properties.Add(baseProp);
        var baseGetter = new MethodDefinition("get_pushed",
            MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(f.Int32));
        var getterBody = new CilMethodBody();
        getterBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_I4_1));
        getterBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        baseGetter.CilMethodBody = getterBody;
        baseType.Methods.Add(baseGetter);
        baseProp.Semantics.Add(new MethodSemantics(baseGetter, MethodSemanticsAttributes.Getter));

        var pingInt = new MethodDefinition("Ping",
            MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(f.Void, new[] { f.Int32 }));
        var pingIntBody = new CilMethodBody();
        pingIntBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        pingInt.CilMethodBody = pingIntBody;
        baseType.Methods.Add(pingInt);
        var pingString = new MethodDefinition("Ping",
            MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.NewSlot,
            MethodSignature.CreateInstance(f.Void, new[] { f.String }));
        var pingStringBody = new CilMethodBody();
        pingStringBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        pingString.CilMethodBody = pingStringBody;
        baseType.Methods.Add(pingString);

        void AddPropertyAccess(TypeDefinition owner, TypeSignature receiverType, string name)
        {
            var accessor = new MethodDefinition(name,
                MethodAttributes.Public | MethodAttributes.HideBySig,
                MethodSignature.CreateInstance(f.Int32, new[] { receiverType }));
            var body = new CilMethodBody();
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ldarg_1));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Callvirt,
                new MemberReference(baseType, baseGetter.Name, baseGetter.Signature)));
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
            accessor.CilMethodBody = body;
            owner.Methods.Add(accessor);
        }

        var overridden = BaseType(null, "OverrideDerived", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        overridden.BaseType = baseType;
        var overrideGetter = new MethodDefinition("get_pushed",
            MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.HideBySig | MethodAttributes.SpecialName,
            MethodSignature.CreateInstance(f.Int32));
        var overrideBody = new CilMethodBody();
        overrideBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_I4_2));
        overrideBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        overrideGetter.CilMethodBody = overrideBody;
        overridden.Methods.Add(overrideGetter);
        var overrideProp = new PropertyDefinition("pushed", PropertyAttributes.None, new PropertySignature(CallingConventionAttributes.HasThis, f.Int32, Array.Empty<TypeSignature>()));
        overridden.Properties.Add(overrideProp);
        overrideProp.Semantics.Add(new MethodSemantics(overrideGetter, MethodSemanticsAttributes.Getter));

        var overloadCaller = BaseType(null, "OverloadCaller", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        overloadCaller.BaseType = baseType;
        var callPing = new MethodDefinition("CallPing",
            MethodAttributes.Public | MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(f.Void, new[] { baseType.ToTypeSignature(false) }));
        var callPingBody = new CilMethodBody();
        callPingBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldarg_1));
        callPingBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_I4_1));
        callPingBody.Instructions.Add(new CilInstruction(CilOpCodes.Callvirt,
            new MemberReference(baseType, pingInt.Name, pingInt.Signature)));
        callPingBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        callPing.CilMethodBody = callPingBody;
        overloadCaller.Methods.Add(callPing);

        var overloadDerived = BaseType(null, "OverloadDerived", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        overloadDerived.BaseType = baseType;
        var overridePing = new MethodDefinition("Ping",
            MethodAttributes.Family | MethodAttributes.Virtual | MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(f.Void, new[] { f.String }));
        var overridePingBody = new CilMethodBody();
        overridePingBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        overridePing.CilMethodBody = overridePingBody;
        overloadDerived.Methods.Add(overridePing);

        var derived = BaseType(null, "Derived", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        derived.BaseType = baseType;
        AddAccessMethod(derived, baseType.ToTypeSignature(false), baseType, baseField, baseMethod, "Bad");
        AddPropertyAccess(derived, baseType.ToTypeSignature(false), "BadProp");

        var quiet = BaseType(null, "QuietDerived", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        quiet.BaseType = baseType;
        AddAccessMethod(quiet, quiet.ToTypeSignature(false), baseType, baseField, baseMethod, "Good");

        var outer = BaseType(null, "Outer", TypeAttributes.Public | TypeAttributes.BeforeFieldInit);
        var nestedBase = BaseType(outer, "NestedBase", TypeAttributes.NestedPublic | TypeAttributes.BeforeFieldInit);
        var (nestedField, nestedMethod) = AddProtectedMembers(nestedBase);
        var nestedDerived = BaseType(outer, "NestedDerived", TypeAttributes.NestedPublic | TypeAttributes.BeforeFieldInit);
        nestedDerived.BaseType = nestedBase;
        AddAccessMethod(nestedDerived, nestedBase.ToTypeSignature(false), nestedBase, nestedField, nestedMethod, "Bad");

        using var ms = new MemoryStream();
        module.Write(ms);
        File.WriteAllBytes(path, ms.ToArray());
    }

    internal sealed class TestResolver(string dir) : ICSharpCode.Decompiler.Metadata.IAssemblyResolver, IDisposable
    {
        private readonly List<PEFile> _opened = [];

        public MetadataFile? Resolve(ICSharpCode.Decompiler.Metadata.IAssemblyReference reference)
        {
            foreach (var d in new[] { dir, System.Runtime.InteropServices.RuntimeEnvironment.GetRuntimeDirectory() })
            {
                var candidate = Path.Combine(d, reference.Name + ".dll");
                if (File.Exists(candidate))
                {
                    var pf = new PEFile(candidate);
                    _opened.Add(pf);
                    return pf;
                }
            }
            return null;
        }

        public void Dispose()
        {
            foreach (var pf in _opened)
                pf.Dispose();
            _opened.Clear();
        }

        public MetadataFile? ResolveModule(MetadataFile mainModule, string moduleName) => null;

        public Task<MetadataFile?> ResolveAsync(ICSharpCode.Decompiler.Metadata.IAssemblyReference reference) => Task.FromResult(Resolve(reference));

        public Task<MetadataFile?> ResolveModuleAsync(MetadataFile mainModule, string moduleName) =>
            Task.FromResult<MetadataFile?>(null);

        public IDisposable BeginSnapshot() => new NullSnapshot();

        private sealed class NullSnapshot : IDisposable { public void Dispose() { } }
    }
}
