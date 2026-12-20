using System.Runtime.InteropServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Builder;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Decompilation.Transforms;

namespace Il2CppStudio.Tests;

/// <summary>
/// A call written with `ref` to a by-ref instantiation variant whose generic constraints the actual
/// type arguments violate (Value: struct instantiated with a class) binds the by-value overload at
/// source level, so the printed `ref` is CS1615. The unwrap pass drops the direction wrapper in
/// exactly that shape (and leaves constraint-satisfying by-ref calls alone).
/// </summary>
public sealed class RefUnwrapTests
{
    [Fact]
    public void UnwrapsRefWhenByRefVariantConstraintsViolated()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-refunwrap-" + Guid.NewGuid().ToString("N")));
        try
        {
            var path = Path.Combine(dir.FullName, "Scratch.dll");
            BuildModule(path);

            using var pe = new PEFile(path);
            using var resolver = new TestResolver(dir.FullName);
            var settings = DecompilerService.CreateSettings();
            var typeSystem = new DecompilerTypeSystem(pe, resolver, settings);
            var decompiler = new CSharpDecompiler(typeSystem, settings);
            var tree = decompiler.DecompileType(new FullTypeName("Proto.Caller"));

            // Sanity: the unmodified decompile carries the ref that the by-value overload cannot accept.
            Assert.Contains("ref container", Render(tree));

            CompileFixups.UnwrapRefArgumentsToValueParameters(tree, typeSystem);

            var output = Render(tree);
            Assert.DoesNotContain("ref container", output);
            Assert.Contains("InitMap", output);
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

    private static void BuildModule(string path)
    {
        var module = new ModuleDefinition("Scratch.dll");
        var assembly = new AssemblyDefinition("Scratch", new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        var f = module.CorLibTypeFactory;

        TypeDefinition Type(string ns, string name, TypeAttributes attrs, TypeSignature? baseType = null)
        {
            var td = new TypeDefinition(ns, name, attrs) { BaseType = (baseType ?? f.Object).ToTypeDefOrRef() };
            module.TopLevelTypes.Add(td);
            return td;
        }

        var iBufferMessage = Type("Proto", "IBufferMessage",
            TypeAttributes.Public | TypeAttributes.Interface | TypeAttributes.Abstract);
        var node = Type("Proto", "Node", TypeAttributes.Public | TypeAttributes.Sealed);
        var cmd = Type("Proto", "Cmd", TypeAttributes.Public | TypeAttributes.Sealed);
        var cookBook = Type("Proto", "CookBook", TypeAttributes.Public | TypeAttributes.Sealed);
        cookBook.Interfaces.Add(new InterfaceImplementation(iBufferMessage));

        var containerDef = Type("Proto", "ZContainer`1", TypeAttributes.Public | TypeAttributes.Sealed);
        var containerValue = new GenericParameter("Value");
        containerDef.GenericParameters.Add(containerValue);

        var reader = Type("Proto", "ZContainerReader",
            TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed);

        var idictionaryRef = new TypeReference(module, f.CorLibScope, "System.Collections.Generic", "IDictionary`2");
        TypeSignature DictSig(GenericParameterSignature key, GenericParameterSignature value) =>
            new GenericInstanceTypeSignature(idictionaryRef, false, new TypeSignature[] { key, value });
        TypeSignature ContainerSig(GenericParameterSignature value) =>
            new GenericInstanceTypeSignature(containerDef, false, new[] { value });

        MethodDefinition MakeInitMap(bool byRef, bool valueStructConstraint)
        {
            var key = new GenericParameterSignature(GenericParameterType.Method, 0);
            var value = new GenericParameterSignature(GenericParameterType.Method, 1);
            TypeSignature containerParam = ContainerSig(value);
            if (byRef) containerParam = new ByReferenceTypeSignature(containerParam);
            var sig = MethodSignature.CreateStatic(f.Void, 2, new[]
            {
                node.ToTypeSignature(false), cmd.ToTypeSignature(false), f.String,
                DictSig(key, value), containerParam,
            });
            var method = new MethodDefinition("InitMap",
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig, sig);
            var gpKey = new GenericParameter("Key") { Attributes = GenericParameterAttributes.NotNullableValueTypeConstraint };
            var gpValue = new GenericParameter("Value");
            if (valueStructConstraint)
                gpValue.Attributes = GenericParameterAttributes.NotNullableValueTypeConstraint;
            else
                gpValue.Constraints.Add(new GenericParameterConstraint(iBufferMessage));
            method.GenericParameters.Add(gpKey);
            method.GenericParameters.Add(gpValue);
            var names = new[] { "node", "commands", "info", "value", "container" };
            for (var i = 0; i < names.Length; i++)
                method.ParameterDefinitions.Add(new ParameterDefinition((ushort)(i + 1), names[i],
                    byRef && i == names.Length - 1 ? ParameterAttributes.In : (ParameterAttributes)0));
            var body = new CilMethodBody();
            body.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
            method.CilMethodBody = body;
            reader.Methods.Add(method);
            return method;
        }

        _ = MakeInitMap(byRef: false, valueStructConstraint: false);
        var byRefInitMap = MakeInitMap(byRef: true, valueStructConstraint: true);

        var caller = Type("Proto", "Caller", TypeAttributes.Public | TypeAttributes.Sealed);
        var infoLocal = new CilLocalVariable(f.String);
        var containerLocal = new CilLocalVariable(new GenericInstanceTypeSignature(containerDef, false, new[] { cookBook.ToTypeSignature(false) }));
        var dictLocal = new CilLocalVariable(new GenericInstanceTypeSignature(
            idictionaryRef, false, new TypeSignature[] { f.Int32, cookBook.ToTypeSignature(false) }));
        var init = new MethodDefinition("Init",
            MethodAttributes.Public | MethodAttributes.HideBySig,
            MethodSignature.CreateInstance(f.Void, new[] { node.ToTypeSignature(false), cmd.ToTypeSignature(false) }));
        var initBody = new CilMethodBody();
        initBody.LocalVariables.Add(infoLocal);
        initBody.LocalVariables.Add(containerLocal);
        initBody.LocalVariables.Add(dictLocal);
        var callTarget = new MemberReference(reader, "InitMap", byRefInitMap.Signature);
        var spec = new MethodSpecification(callTarget,
            new GenericInstanceMethodSignature(new[] { f.Int32, cookBook.ToTypeSignature(false) }));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldstr, "info"));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Stloc, infoLocal));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldnull));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Stloc, dictLocal));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldarg_1));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldarg_2));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldloc, infoLocal));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldloc, dictLocal));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldloca, containerLocal));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Call, spec));
        initBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        init.CilMethodBody = initBody;
        caller.Methods.Add(init);

        using var ms = new MemoryStream();
        module.Write(ms);
        File.WriteAllBytes(path, ms.ToArray());
    }

    private sealed class TestResolver(string dir) : ICSharpCode.Decompiler.Metadata.IAssemblyResolver, IDisposable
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
