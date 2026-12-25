using System.Runtime.Loader;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using MethodAttributes = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using TypeAttributes = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// IL/DLL dual view: the rebuilt-assembly census separates real lifted bodies
/// from empty, gap, throw-only placeholder and trivial bodies, and counts remaining
/// native-intrinsic calls. Synthetic generic fixture only.
/// </summary>
public sealed class RebuiltAssemblyCensusTests
{
    private static ModuleDefinition BuildSyntheticModule()
    {
        var module = new ModuleDefinition("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        new AssemblyDefinition("Synthetic", new Version(1, 0, 0, 0)).Modules.Add(module);
        var corlib = module.CorLibTypeFactory;
        var type = new TypeDefinition("Synthetic", "Widget",
            TypeAttributes.Public | TypeAttributes.Class, corlib.Object.Type);
        module.TopLevelTypes.Add(type);

        MethodDefinition Add(string name, TypeSignature returnType, params CilInstruction[] instructions)
        {
            var method = new MethodDefinition(name,
                MethodAttributes.Public | MethodAttributes.Static,
                MethodSignature.CreateStatic(returnType));
            if (instructions.Length > 0)
            {
                method.CilMethodBody = new CilMethodBody();
                foreach (var ins in instructions) method.CilMethodBody.Instructions.Add(ins);
            }
            type.Methods.Add(method);
            return method;
        }

        Add("Empty", corlib.Void, new CilInstruction(CilOpCodes.Ret));
        Add("Placeholder", corlib.Void,
            new CilInstruction(CilOpCodes.Ldnull), new CilInstruction(CilOpCodes.Throw));
        Add("Trivial", corlib.Int32,
            new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ret));
        Add("Real", corlib.Int32,
            new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ldc_I4_2),
            new CilInstruction(CilOpCodes.Add), new CilInstruction(CilOpCodes.Ret));
        Add("DeclarationOnly", corlib.Void);

        var intrinsics = StubAssemblyBuilder.CreateIntrinsics(module);
        var residue = new MethodDefinition("Residue",
            MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(corlib.Void));
        residue.CilMethodBody = new CilMethodBody();
        residue.CilMethodBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldstr, "native"));
        residue.CilMethodBody.Instructions.Add(new CilInstruction(CilOpCodes.Call, intrinsics.Stmt));
        residue.CilMethodBody.Instructions.Add(new CilInstruction(CilOpCodes.Ldc_I4_0));
        residue.CilMethodBody.Instructions.Add(new CilInstruction(CilOpCodes.Pop));
        residue.CilMethodBody.Instructions.Add(new CilInstruction(CilOpCodes.Ret));
        type.Methods.Add(residue);
        return module;
    }

    [Fact]
    public void Census_SeparatesRealEmptyThrowOnlyTrivialAndIntrinsics()
    {
        var census = RebuiltAssemblyCensus.FromModule(BuildSyntheticModule());
        Assert.Equal(1, census.ParseOk);
        Assert.Equal(0, census.ParseFailed);
        Assert.Equal(11, census.Methods); // 6 fixture + 5 intrinsic helpers
        Assert.Equal(10, census.WithBody);
        Assert.Equal(1, census.NoBody);
        Assert.Equal(2, census.Empty); // fixture Empty + Stmt marker bare default (ret)
        Assert.Equal(0, census.GapBodies);
        Assert.Equal(1, census.ThrowOnly); // legacy placeholder only; markers no longer throw
        Assert.Equal(0, census.MarkerDefinitions);
        Assert.Equal(1, census.ThrowOnlyExcludingMarkers);
        Assert.Equal(4, census.Trivial); // fixture Trivial + Asm/CallNative/AsRef marker bare typed defaults
        Assert.Equal(3, census.Real); // fixture Real + Residue + Reinterpret initobj-temp default (4 IL)
        Assert.Equal(1, census.IntrinsicCalls);
        Assert.Equal(1, census.MethodsWithIntrinsics);
        Assert.True(census.IlInstructions > 0);
        Assert.True(census.IlBytes > 0);
    }

    [Fact]
    public void Census_RoundTripsThroughWrittenDll_AndSyntheticAssemblyLoads()
    {
        var module = BuildSyntheticModule();
        using var stream = new MemoryStream();
        module.Write(stream);
        var bytes = stream.ToArray();

        var dir = Directory.CreateDirectory(
            Path.Combine(Path.GetTempPath(), $"dll-census-{Guid.NewGuid():N}"));
        try
        {
            File.WriteAllBytes(Path.Combine(dir.FullName, "Synthetic.dll"), bytes);
            File.WriteAllBytes(Path.Combine(dir.FullName, "Broken.dll"), [1, 2, 3]);
            var census = RebuiltAssemblyCensus.Build(dir.FullName);
            Assert.Equal(2, census.Files);
            Assert.Equal(1, census.ParseOk);
            Assert.Equal(1, census.ParseFailed);
            Assert.Equal(11, census.Methods);
        }
        finally
        {
            dir.Delete(recursive: true);
        }

        // The synthetic rebuilt assembly is runtime-loadable in isolation.
        var context = new AssemblyLoadContext("synthetic-dll-census", isCollectible: true);
        try
        {
            var assembly = context.LoadFromStream(new MemoryStream(bytes));
            var widget = assembly.GetType("Synthetic.Widget");
            Assert.NotNull(widget);
            Assert.Equal(6, widget!.GetMethods(System.Reflection.BindingFlags.Public | System.Reflection.BindingFlags.Static).Length);
        }
        finally
        {
            context.Unload();
        }
    }
}
