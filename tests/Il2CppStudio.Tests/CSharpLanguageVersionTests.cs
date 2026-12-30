using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.Metadata;
using ICSharpCode.Decompiler.TypeSystem;
using Il2CppStudio.Cli.Daemon;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.ViewModels;

namespace Il2CppStudio.Tests;

public sealed class CSharpLanguageVersionTests
{
    [Fact]
    public void Catalog_HasAll18ConcreteVersionsInAscendingOrderWithIlSpyLabels()
    {
        var all = CSharpLanguageVersions.All;
        Assert.Equal(18, all.Count);
        Assert.Equal(LanguageVersion.CSharp1, all[0].Version);
        Assert.Equal(LanguageVersion.CSharp15_0, all[^1].Version);
        Assert.Equal("C# 1.0 / VS .NET", all[0].DisplayName);
        Assert.Equal("C# 7.2 / VS 2017.4", all[8].DisplayName);
        Assert.Equal("C# 7.3 / VS 2017.7", all[9].DisplayName);
        Assert.Equal("C# 9.0 / VS 2019.8", all[11].DisplayName);
        Assert.Equal("C# 14.0 / VS 2026", all[16].DisplayName);
        Assert.Equal("C# 15.0 / VS 202x.yy", all[17].DisplayName);
        Assert.DoesNotContain(all, o => o.Version == LanguageVersion.Latest);
        // Default stays at the newest Unity-recompilable version.
        Assert.Equal(LanguageVersion.CSharp9_0, CSharpLanguageVersions.Default);
        // Derived from the game's Unity version; unknown falls back to 9.0.
        Assert.Equal(LanguageVersion.CSharp8_0, CSharpLanguageVersions.ForUnityVersion("2020.3.49f1"));
        Assert.Equal(LanguageVersion.CSharp9_0, CSharpLanguageVersions.ForUnityVersion("2022.3.62f2"));
        Assert.Equal(LanguageVersion.CSharp9_0, CSharpLanguageVersions.ForUnityVersion("6000.0.58f2"));
        Assert.Equal(LanguageVersion.CSharp7_3, CSharpLanguageVersions.ForUnityVersion("2019.4.40f1"));
        Assert.Equal(LanguageVersion.CSharp9_0, CSharpLanguageVersions.ForUnityVersion(null));
        Assert.Equal(LanguageVersion.CSharp9_0, CSharpLanguageVersions.ForUnityVersion("unknown"));

        for (var i = 1; i < all.Count; i++)
            Assert.True((int)all[i].Version > (int)all[i - 1].Version, $"Order broken at index {i}");
    }

    [Theory]
    [InlineData("1", LanguageVersion.CSharp1)]
    [InlineData("1.0", LanguageVersion.CSharp1)]
    [InlineData("2", LanguageVersion.CSharp2)]
    [InlineData("3.0", LanguageVersion.CSharp3)]
    [InlineData("4", LanguageVersion.CSharp4)]
    [InlineData("5.0", LanguageVersion.CSharp5)]
    [InlineData("6", LanguageVersion.CSharp6)]
    [InlineData("7", LanguageVersion.CSharp7)]
    [InlineData("7.1", LanguageVersion.CSharp7_1)]
    [InlineData("7.2", LanguageVersion.CSharp7_2)]
    [InlineData("7.3", LanguageVersion.CSharp7_3)]
    [InlineData("8", LanguageVersion.CSharp8_0)]
    [InlineData("8.0", LanguageVersion.CSharp8_0)]
    [InlineData("9", LanguageVersion.CSharp9_0)]
    [InlineData("9.0", LanguageVersion.CSharp9_0)]
    [InlineData("unity", LanguageVersion.CSharp9_0)]
    [InlineData("C# 9.0", LanguageVersion.CSharp9_0)]
    [InlineData("10.0", LanguageVersion.CSharp10_0)]
    [InlineData("11", LanguageVersion.CSharp11_0)]
    [InlineData("12.0", LanguageVersion.CSharp12_0)]
    [InlineData("13", LanguageVersion.CSharp13_0)]
    [InlineData("14.0", LanguageVersion.CSharp14_0)]
    [InlineData("15", LanguageVersion.CSharp15_0)]
    [InlineData("15.0", LanguageVersion.CSharp15_0)]
    [InlineData("latest", LanguageVersion.Latest)]
    public void TryParse_AcceptsAllSupportedVersionsAndAliases(string input, LanguageVersion expected)
    {
        Assert.True(CSharpLanguageVersions.TryParse(input, out var actual));
        Assert.Equal(expected, actual);
    }

    [Theory]
    [InlineData("")]
    [InlineData("   ")]
    [InlineData("0")]
    [InlineData("7.4")]
    [InlineData("16.0")]
    [InlineData("bogus")]
    public void TryParse_RejectsInvalidValues(string input)
    {
        Assert.False(CSharpLanguageVersions.TryParse(input, out _));
    }

    [Theory]
    [InlineData("9", "9.0")]
    [InlineData("unity", "9.0")]
    [InlineData("7.3", "7.3")]
    [InlineData("1", "1")]
    [InlineData("14.0", "14.0")]
    [InlineData("15.0", "latest")]
    [InlineData("latest", "latest")]
    public void TryResolveRoslynLangVersion_MapsTokensCorrectly(string input, string expected)
    {
        Assert.True(CSharpLanguageVersions.TryResolveRoslynLangVersion(input, out var actual));
        Assert.Equal(expected, actual);
    }

    [Fact]
    public void CSharp9Export_OmitsCSharp10SyntaxAndAllowsRefStruct_AndCompilesUnderLangVersion9()
    {
        var dir = Directory.CreateDirectory(Path.Combine(Path.GetTempPath(), "il2cppstudio-langver-" + Guid.NewGuid().ToString("N")));
        try
        {
            var dllPath = Path.Combine(dir.FullName, "Sample.dll");
            BuildSimpleModule(dllPath);

            using var pe = new PEFile(dllPath);
            var resolver = new UniversalAssemblyResolver(dllPath, false, "netstandard2.1");
            var settings = DecompilerService.CreateSettings(LanguageVersion.CSharp9_0);
            var ts = new DecompilerTypeSystem(pe, resolver, settings);
            var dc = new CSharpDecompiler(ts, settings);
            var csharp = dc.DecompileTypeAsString(new FullTypeName("SampleNs.SampleType"));

            Assert.DoesNotContain("namespace SampleNs;", csharp);
            Assert.Contains("namespace SampleNs", csharp);

            var projPath = ProjectFileWriter.Write(
                dir.FullName,
                "Sample",
                [typeof(object).Assembly.Location],
                defineUnscopedRef: false,
                languageVersion: LanguageVersion.CSharp9_0);
            var csproj = File.ReadAllText(projPath);
            var shim = File.ReadAllText(Path.Combine(dir.FullName, "Il2CppStudio.Native.cs"));

            Assert.Contains("<LangVersion>9.0</LangVersion>", csproj);
            Assert.DoesNotContain("allows ref struct", shim);

            var gate = CompileGate.Check(
                new Dictionary<string, string>
                {
                    ["SampleType.cs"] = csharp,
                    ["Il2CppStudio.Native.cs"] = shim,
                },
                langVersion: "9.0");
            Assert.True(gate.CompilerAvailable);
            Assert.Equal(0, gate.SyntaxErrors);
            Assert.Equal(0, gate.BindingErrors);
        }
        finally
        {
            dir.Delete(recursive: true);
        }
    }

    [Fact]
    public void CacheAndDaemonKeys_VaryWithLanguageVersion()
    {
        var cache9 = DecompileCache.ComputeKey("fp", "Assembly-CSharp.dll", false, true, true, "", false, LanguageVersion.CSharp9_0);
        var cache15 = DecompileCache.ComputeKey("fp", "Assembly-CSharp.dll", false, true, true, "", false, LanguageVersion.CSharp15_0);
        var cacheSan = DecompileCache.ComputeKey("fp", "Assembly-CSharp.dll", false, true, true, "", false, LanguageVersion.CSharp15_0, sanitizeNames: true);
        Assert.NotEqual(cache9, cache15);
        Assert.NotEqual(cache15, cacheSan);

        var opt9 = new WorkspaceOptions { CSharpLanguageVersion = LanguageVersion.CSharp9_0 };
        var opt15 = new WorkspaceOptions { CSharpLanguageVersion = LanguageVersion.CSharp15_0 };
        var daemon9 = DaemonServer.ComputeOptionsIdentity(opt9, "sw");
        var daemon15 = DaemonServer.ComputeOptionsIdentity(opt15, "sw");
        Assert.NotEqual(daemon9, daemon15);
    }

    [Fact]
    public void MainViewModel_DefaultsToUnityVersionAndTracksCSharpTabAndSwitch()
    {
        using var vm = new MainViewModel { PersistUserSettings = false };
        Assert.Equal(18, vm.CSharpLanguageVersions.Count);
        Assert.Equal(LanguageVersion.CSharp1, vm.CSharpLanguageVersions[0].Version);
        Assert.Equal(LanguageVersion.CSharp15_0, vm.CSharpLanguageVersions[^1].Version);
        Assert.False(vm.IsCSharpTabSelected);

        vm.SelectedCodeTabIndex = 2;
        Assert.True(vm.IsCSharpTabSelected);

        Assert.Equal(LanguageVersion.CSharp9_0, vm.SelectedCSharpLanguageVersion.Version);
        var cs8 = vm.CSharpLanguageVersions.Single(o => o.Version == LanguageVersion.CSharp8_0);
        vm.SelectedCSharpLanguageVersion = cs8;
        var cs9 = vm.CSharpLanguageVersions.Single(o => o.Version == LanguageVersion.CSharp9_0);
        vm.SelectedCSharpLanguageVersion = cs9;
        Assert.Equal(LanguageVersion.CSharp9_0, vm.SelectedCSharpLanguageVersion.Version);
        Assert.Contains("C# 9.0 / VS 2019.8", vm.Status);
    }

    private static void BuildSimpleModule(string outputPath)
    {
        var asm = new AssemblyDefinition("Sample", new Version(1, 0, 0, 0));
        var mod = new ModuleDefinition("Sample.dll");
        asm.Modules.Add(mod);
        var importer = mod.DefaultImporter;
        var corlib = mod.CorLibTypeFactory;

        var type = new TypeDefinition("SampleNs", "SampleType", TypeAttributes.Public | TypeAttributes.Class,
            importer.ImportType(typeof(object)));
        mod.TopLevelTypes.Add(type);

        var ctor = new MethodDefinition(".ctor",
            MethodAttributes.Public | MethodAttributes.HideBySig | MethodAttributes.SpecialName | MethodAttributes.RuntimeSpecialName,
            MethodSignature.CreateInstance(corlib.Void));
        ctor.CilMethodBody = new CilMethodBody();
        var baseCtor = importer.ImportMethod(typeof(object).GetConstructor(Type.EmptyTypes)!);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Call, baseCtor);
        ctor.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        type.Methods.Add(ctor);

        var method = new MethodDefinition("Add",
            MethodAttributes.Public | MethodAttributes.Static,
            MethodSignature.CreateStatic(corlib.Int32, [corlib.Int32, corlib.Int32]));
        method.CilMethodBody = new CilMethodBody();
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_0);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ldarg_1);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Add);
        method.CilMethodBody.Instructions.Add(CilOpCodes.Ret);
        type.Methods.Add(method);

        mod.Write(outputPath);
    }
}
