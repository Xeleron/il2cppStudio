using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: duplicate-corlib binding dedupe in validate /
/// generated projects. Generic shapes only; no sample-derived data. The corlib
/// fixture is a copy of the test runtime's own core library under synthetic
/// names, so the identity under test is real metadata, not a mock.
/// </summary>
public sealed class BindingAndSignatureTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), $"il2cppstudio-iter8-{Guid.NewGuid():N}");
        Directory.CreateDirectory(dir);
        return dir;
    }

    private static string CopyRuntimeCorlib(string dir, string name)
    {
        var source = typeof(object).Assembly.Location;
        var target = Path.Combine(dir, name);
        File.Copy(source, target);
        return target;
    }

    [Fact]
    public void ResolveCompilerReferences_SuppliedCorlibOmitsSdkPackAndDropsSecondCorlib()
    {
        var dir = TempDir();
        try
        {
            var mscorlib = CopyRuntimeCorlib(dir, "mscorlib.dll");
            var secondCorlib = CopyRuntimeCorlib(dir, "System.Private.CoreLib.dll");
            var duplicateName = CopyRuntimeCorlib(
                Directory.CreateDirectory(Path.Combine(dir, "sub")).FullName, "mscorlib.dll");
            string[] sdk = ["/sdk/System.Runtime.dll", "/sdk/netstandard.dll"];

            var (references, dropped) = CompileGate.ResolveCompilerReferences(
                sdk, [mscorlib, secondCorlib, duplicateName]);

            Assert.Equal([mscorlib], references);
            Assert.Equal(["System.Private.CoreLib.dll", "mscorlib.dll"], dropped);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void ResolveCompilerReferences_WithoutSuppliedCorlibKeepsSdkPack()
    {
        var dir = TempDir();
        try
        {
            // A non-corlib reference (the test assembly itself defines no System.Object).
            var plain = Path.Combine(dir, "Widget.dll");
            File.Copy(typeof(BindingAndSignatureTests).Assembly.Location, plain);
            var sdkWidget = Path.Combine(dir, "System.Runtime.dll");
            File.Copy(typeof(BindingAndSignatureTests).Assembly.Location, sdkWidget);

            var (references, dropped) = CompileGate.ResolveCompilerReferences(
                [sdkWidget], [plain]);

            Assert.Equal([plain, sdkWidget], references);
            Assert.Empty(dropped);
            Assert.False(CompileGate.DefinesSystemObject(plain));
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void Check_WithDuplicateCorlibReferences_BindsClean()
    {
        var dir = TempDir();
        try
        {
            var mscorlib = CopyRuntimeCorlib(dir, "mscorlib.dll");
            var secondCorlib = CopyRuntimeCorlib(dir, "System.Private.CoreLib.dll");
            var result = CompileGate.Check(
                new Dictionary<string, string>
                {
                    ["Widget.cs"] =
                        "namespace Ns { public class Widget { public string Name = \"w\"; " +
                        "public object Self() => this; public int Count => 3; } }\n",
                },
                [mscorlib, secondCorlib]);
            if (!result.CompilerAvailable)
                Assert.Skip($"SDK compiler unavailable: {result.Note}");
            Assert.Equal(0, result.SyntaxErrors);
            Assert.Equal(0, result.BindingErrors);
            Assert.Equal(1, result.ReferencesUsed);
            Assert.Equal(["System.Private.CoreLib.dll"], result.DroppedDuplicateReferences);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void PublicizedStubCorlib_IsSelfScopedWithoutSelfReference()
    {
        // A stub corlib built the naive way scopes its predefined types' bases
        // to a self assembly reference; csc then rejects it as a corlib.
        var module = new ModuleDefinition("mscorlib.dll");
        var assembly = new AssemblyDefinition("mscorlib", new Version(4, 0, 0, 0));
        assembly.Modules.Add(module);
        var f = module.CorLibTypeFactory;
        module.TopLevelTypes.Add(new TypeDefinition("System", "Object",
            TypeAttributes.Public | TypeAttributes.BeforeFieldInit));
        module.TopLevelTypes.Add(new TypeDefinition("System", "String",
            TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit)
        {
            BaseType = f.Object.ToTypeDefOrRef(),
        });
        foreach (var predefined in new[] { "Void", "Boolean", "Char", "SByte", "Byte",
                     "Int16", "UInt16", "Int32", "UInt32", "Int64", "UInt64",
                     "Single", "Double", "IntPtr", "UIntPtr", "TypedReference" })
            module.TopLevelTypes.Add(new TypeDefinition("System", predefined,
                TypeAttributes.Public | TypeAttributes.Sealed | TypeAttributes.BeforeFieldInit)
            {
                BaseType = f.Object.ToTypeDefOrRef(),
            });
        using var ms = new MemoryStream();
        module.Write(ms);

        var dir = TempDir();
        try
        {
            var publishedPath = Path.Combine(dir, "mscorlib.dll");
            File.WriteAllBytes(publishedPath, ReferencePublicizer.Publicize(ms.ToArray()));
            var published = ModuleDefinition.FromFile(publishedPath);
            Assert.DoesNotContain(published.AssemblyReferences,
                a => a.Name?.Value == "mscorlib");
            var str = published.TopLevelTypes.Single(t => t.Name?.Value == "String");
            var baseRef = Assert.IsAssignableFrom<TypeReference>(str.BaseType);
            Assert.IsAssignableFrom<ModuleDefinition>(baseRef.Scope);
            Assert.False(CompileGate.IsSelfReferencing(publishedPath));
            Assert.True(CompileGate.DefinesSystemObject(publishedPath));
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void ProjectFileWriter_KeepsOneCorlibIdentity()
    {
        var dir = TempDir();
        try
        {
            ProjectFileWriter.Write(dir, "Widget",
            [
                "../_references/mscorlib.dll",
                "../_references/System.Private.CoreLib.dll",
                "../_references/System.dll",
                "../_references/System.dll",
            ]);
            var project = File.ReadAllText(Path.Combine(dir, "Widget.csproj"));
            Assert.Contains("mscorlib", project);
            Assert.DoesNotContain("System.Private.CoreLib", project);
            Assert.Equal(1, project.Split("System.dll").Length - 1);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void ProjectFileWriter_ShimDefinesMethodImplOnlyWhenReferenceLacksIt()
    {
        var dir = TempDir();
        try
        {
            ProjectFileWriter.Write(dir, "Widget", []);
            var shim = File.ReadAllText(Path.Combine(dir, "Il2CppStudio.Native.cs"));
            Assert.Contains("class MethodImplAttribute", shim);

            var corlib = CopyRuntimeCorlib(dir, "mscorlib.dll");
            ProjectFileWriter.Write(dir, "Widget", [corlib]);
            shim = File.ReadAllText(Path.Combine(dir, "Il2CppStudio.Native.cs"));
            Assert.DoesNotContain("class MethodImplAttribute", shim);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    // ------------------------------------------------------------------ signatures

    private static Instruction[] Decode(string hex, ulong ip)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), ip);
        var list = new List<Instruction>();
        while (decoder.IP < ip + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return [.. list];
    }

    [Fact]
    public void Signature_CalleeFingerprintDiscriminatesIdenticalBodies()
    {
        // mov rax,rcx; jmp +0x100 -- identical bytes, different callee bodies.
        var body = Decode("4889C8E9FB000000", 0x1000);
        var patternA = HelperSignatureLibrary.NormalizePattern(body, null, _ => "aaaa1111bbbb2222");
        var patternB = HelperSignatureLibrary.NormalizePattern(body, null, _ => "cccc3333dddd4444");
        Assert.NotEqual(patternA, patternB);
        Assert.Contains("Faaaa1111bbbb2222", patternA);

        var library = new HelperSignatureLibrary(
            [new HelperSignatureEntry(RuntimeHelperKind.WriteBarrier, "1.0", "x64", patternA,
                HelperSignatureLibrary.ProvenSource)]);
        Assert.Equal(HelperSignatureMatchStatus.Matched,
            library.Match(body, "1.0", "x64", null, _ => "aaaa1111bbbb2222").Status);
        // The wrong-role class: same body, different callee => no match, never
        // the other role.
        Assert.Equal(HelperSignatureMatchStatus.NoMatch,
            library.Match(body, "1.0", "x64", null, _ => "cccc3333dddd4444").Status);

        // The confusable pair declines even with fingerprint evidence: both
        // roles can tail into the same callee, so the fingerprint cannot
        // prove which role this body is (held-out wrong-role evidence).
        var confusable = new HelperSignatureLibrary(
            [new HelperSignatureEntry(RuntimeHelperKind.ThrowHelper, "1.0", "x64", patternA,
                HelperSignatureLibrary.ProvenSource)]);
        Assert.Equal(HelperSignatureMatchStatus.Ambiguous,
            confusable.Match(body, "1.0", "x64", null, _ => "aaaa1111bbbb2222").Status);
    }

    [Fact]
    public void Signature_RelaxedTierMatchesRegisterReallocationUniqueRoleOnly()
    {
        // Eight+ instructions using rax/rcx; the same shape using rdx/r8 must
        // match relaxed, and decline when two roles share the relaxed shape.
        var bodyA = Decode("4889C84801C84829C84831C84839C84885C075F8C3", 0x1000);
        var bodyB = Decode("4C89C24C01D24C29D24C31D24C39D24C85D275F8C3", 0x2000);
        var entry = HelperSignatureLibrary.Generate(
            RuntimeHelperKind.WriteBarrier, bodyA, "1.0", "x64", "synthetic");
        var library = new HelperSignatureLibrary([entry]);
        var match = library.Match(bodyB, "1.0", "x64", null, null);
        Assert.Equal(HelperSignatureMatchStatus.Matched, match.Status);
        Assert.Equal(RuntimeHelperKind.WriteBarrier, match.Role);

        var ambiguous = new HelperSignatureLibrary(
            [entry, entry with { Role = RuntimeHelperKind.NullCheck }]);
        Assert.Equal(HelperSignatureMatchStatus.Ambiguous,
            ambiguous.Match(bodyB, "1.0", "x64", null, null).Status);
    }

    [Fact]
    public void Signature_GenericStubBelowSpecificityFloorDeclines()
    {
        var body = Decode("C3", 0x1000);   // bare ret
        var entry = HelperSignatureLibrary.Generate(
            RuntimeHelperKind.WriteBarrier, body, "1.0", "x64", "synthetic");
        var library = new HelperSignatureLibrary([entry]);
        Assert.Equal(HelperSignatureMatchStatus.NoMatch,
            library.Match(body, "1.0", "x64", null, null).Status);
    }

    [Fact]
    public void Signature_RoundTripPreservesRelaxedPatternAndParsesV1()
    {
        var body = Decode("4889C84801C84829C84831C84839C84885C075F8C3", 0x1000);
        var library = new HelperSignatureLibrary(
            [HelperSignatureLibrary.Generate(RuntimeHelperKind.WriteBarrier, body, "1.0", "x64", "synthetic")]);
        var parsed = HelperSignatureLibrary.Parse(library.Serialize());
        Assert.NotNull(parsed);
        Assert.Equal(library.Entries[0].RelaxedPattern, parsed!.Entries[0].RelaxedPattern);

        var v1 = """{"format":"il2cppstudio-helper-signatures","version":1,"entries":[{"role":"WriteBarrier","unityVersion":"1.0","architecture":"x64","pattern":"1:;","source":"synthetic"}]}""";
        var parsedV1 = HelperSignatureLibrary.Parse(v1);
        Assert.NotNull(parsedV1);
        Assert.Null(parsedV1!.Entries[0].RelaxedPattern);
    }

    // ------------------------------------------------------------------ census chunks

    [Fact]
    public void CensusCheckpoint_ChunksAreBoundedAndDeterministic()
    {
        static AssemblyModel Asm(string name, int methods)
        {
            var type = new TypeModel
            {
                Index = 0,
                Name = "Widget",
                Namespace = "",
                Token = 0,
                Flags = 0,
                Raw = default,
                GenericParameters = [],
                ImageName = name + ".dll",
            };
            for (var i = 0; i < methods; i++)
                type.Methods.Add(new MethodModel
                {
                    Index = i,
                    Name = "M" + i,
                    Token = 0,
                    Flags = 0,
                    ImplFlags = 0,
                    Slot = 0,
                    ParameterNames = [],
                    GenericParameters = [],
                    ReturnTypeIndex = 0,
                    ParameterTypeIndices = [],
                });
            return new AssemblyModel(0, name, "1.0", "", "", name + ".dll", [],
                [new NamespaceModel("", [type])], 1);
        }
        var assemblies = new[] { Asm("A", 10), Asm("B", 10), Asm("C", 50), Asm("D", 5) };
        var chunks = CensusCheckpoint.ChunkAssemblies(assemblies, methodBudget: 25);
        Assert.Equal(3, chunks.Count);
        Assert.Equal(["A", "B"], chunks[0].Select(a => a.Name));
        Assert.Equal(["C"], chunks[1].Select(a => a.Name));   // oversize assembly is its own chunk
        Assert.Equal(["D"], chunks[2].Select(a => a.Name));

        // Slice chunking bounds every chunk by the budget, splitting the
        // oversize assembly instead of letting it blow the memory bound.
        var slices = CensusCheckpoint.ChunkSlices(assemblies, methodBudget: 25);
        Assert.All(slices, slice => Assert.True(slice.MethodIndices.Count <= 25));
        Assert.Equal(75, slices.Sum(slice => slice.MethodIndices.Count));
    }

    // ------------------------------------------------------------------ bit reinterpret

    [Fact]
    public void BitReinterpret_EmitsBitConverterCallNotIntrinsic()
    {
        var module = new ModuleDefinition("Widget.dll");
        var assembly = new AssemblyDefinition("Widget", new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        var intrinsics = new NativeIntrinsics
        {
            Type = new TypeDefinition("Ns", "NativeIntrinsics", TypeAttributes.Public),
            Asm = new MethodDefinition("Asm", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)),
            Stmt = new MethodDefinition("Stmt", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)),
            CallNative = new MethodDefinition("CallNative", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)),
            Reinterpret = new MethodDefinition("Reinterpret", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)),
            AsRef = new MethodDefinition("AsRef", MethodAttributes.Public | MethodAttributes.Static, MethodSignature.CreateStatic(module.CorLibTypeFactory.Void)),
        };
        var body = new CilMethodBody();
        var ctx = new EmitContext(body.Instructions, module, intrinsics);
        Expr.EmitBitReinterpret(ctx, ValueKind.I4, ValueKind.R4);
        Expr.EmitBitReinterpret(ctx, ValueKind.R8, ValueKind.I4);
        var calls = body.Instructions
            .Where(i => i.OpCode.Code == CilCode.Call)
            .Select(i => ((IMethodDescriptor)i.Operand!).Name?.Value)
            .ToList();
        Assert.Equal(["Int32BitsToSingle", "DoubleToInt64Bits"], calls);
        Assert.Contains(body.Instructions, i => i.OpCode.Code == CilCode.Conv_I4);
    }
}
