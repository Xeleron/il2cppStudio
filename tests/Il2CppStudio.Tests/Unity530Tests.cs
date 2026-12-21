using System.IO.Compression;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Fingerprinting;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// End-to-end verification for Unity 5.3.0f1 (metadata v16) across Android APK (ARMv7 + x86 ELF)
/// and WebGL (asm.js), verified against ground-truth C# constructs in ExtraCoverageTests and GenericBox&lt;T&gt;.
/// </summary>
public sealed class Unity530Tests
{
    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    private static string TargetFile(params string[] relativeParts)
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine([root, "testdata", .. relativeParts]);
        if (path is null || !File.Exists(path))
            Assert.Skip($"Test fixture '{Path.Combine(relativeParts)}' not found.");
        return path!;
    }

    private static string TargetDir(params string[] relativeParts)
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine([root, "testdata", .. relativeParts]);
        if (path is null || !Directory.Exists(path))
            Assert.Skip($"Test fixture '{Path.Combine(relativeParts)}' not found.");
        return path!;
    }

    [Fact]
    public void StuffApk_ArmV7_LoadsV16SynthesizesTokensAndDecompilesGroundTruth()
    {
        var apkPath = TargetFile("template", "530f1", "android", "stuff.apk");
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(apkPath, sink, new WorkspaceOptions { SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.Equal(16, ws.Metadata.Version.Major);
        Assert.NotNull(ws.Binary);
        Assert.Equal(CpuArchitecture.Arm, ws.Binary!.Architecture);
        Assert.StartsWith("5.3.0f1", ws.Environment.UnityVersion, StringComparison.Ordinal);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.NotEmpty(ws.Metadata.RgctxEntries);
        Assert.Empty(sink.Query(DiagnosticSeverity.Warning));
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));

        // v16 omits ECMA-335 tokens on disk; synthesized per-image tokens must be non-zero.
        Assert.All(ws.Model.Types, t => Assert.NotEqual(0u, t.Token));
        var extraType = Assert.Single(ws.FindTypes("ExtraCoverageTests"));
        var boxType = Assert.Single(ws.FindTypes("GenericBox`1"));
        Assert.All(extraType.Methods, m => Assert.NotEqual(0u, m.Token));
        Assert.All(extraType.Fields, f => Assert.NotEqual(0u, f.Token));
        Assert.All(boxType.Methods, m => Assert.NotEqual(0u, m.Token));
        Assert.All(boxType.Fields, f => Assert.NotEqual(0u, f.Token));

        var tmpDir = Path.Combine(Path.GetTempPath(), $"il2cpp-530-arm32-{Guid.NewGuid():N}");
        try
        {
            var summary = ExportService.ExportAll(
                ws, tmpDir, includeIl: false,
                filter: a => a.Name is "Assembly-CSharp" or "Assembly-CSharp-firstpass");
            Assert.Equal(0, summary.Warnings);
            Assert.Equal(0, summary.Errors);
            Assert.False(File.Exists(Path.Combine(tmpDir, "Assembly-CSharp_Error_Logs.txt")));
            Assert.True(Directory.Exists(Path.Combine(tmpDir, "Assembly-CSharp-firstpass", "csharp")));

            var extraPath = Path.Combine(tmpDir, "Assembly-CSharp", "csharp", "-", "ExtraCoverageTests.cs");
            var boxPath = Path.Combine(tmpDir, "Assembly-CSharp", "csharp", "-", "GenericBox_1.cs");
            var extraCs = File.ReadAllText(extraPath);
            var boxCs = File.ReadAllText(boxPath);

            Assert.DoesNotContain("Token: 0x00000000", extraCs, StringComparison.Ordinal);
            Assert.DoesNotContain("CallNative", extraCs, StringComparison.Ordinal);
            Assert.Contains("try", extraCs, StringComparison.Ordinal);
            Assert.Contains("catch (InvalidOperationException", extraCs, StringComparison.Ordinal);
            Assert.Contains("finally", extraCs, StringComparison.Ordinal);
            Assert.Contains("GenericSwap<T>", extraCs, StringComparison.Ordinal);
            Assert.Contains("TestGenerics", extraCs, StringComparison.Ordinal);
            Assert.Contains("TestClosures", extraCs, StringComparison.Ordinal);
            Assert.Contains("TestCustomIterator", extraCs, StringComparison.Ordinal);
            Assert.Contains("Fibonacci", extraCs, StringComparison.Ordinal);
            Assert.Contains("TestArrays", extraCs, StringComparison.Ordinal);
            Assert.Contains("Test64BitMath", extraCs, StringComparison.Ordinal);

            Assert.DoesNotContain("Token: 0x00000000", boxCs, StringComparison.Ordinal);
            Assert.DoesNotContain("CallNative", boxCs, StringComparison.Ordinal);
            Assert.Contains("class GenericBox<T>", boxCs, StringComparison.Ordinal);
            Assert.Contains("Add(", boxCs, StringComparison.Ordinal);
            Assert.Contains("TryGet(", boxCs, StringComparison.Ordinal);
            Assert.Contains("Swap(", boxCs, StringComparison.Ordinal);
        }
        finally
        {
            if (Directory.Exists(tmpDir)) Directory.Delete(tmpDir, true);
        }
    }

    [Fact]
    public void StuffApk_X86Elf_LoadsV16AndExportsAssemblyCSharpWithoutErrors()
    {
        var apkPath = TargetFile("template", "530f1", "android", "stuff.apk");
        var extractDir = Path.Combine(Path.GetTempPath(), $"il2cpp-530-x86-in-{Guid.NewGuid():N}");
        var outDir = Path.Combine(Path.GetTempPath(), $"il2cpp-530-x86-out-{Guid.NewGuid():N}");
        try
        {
            Directory.CreateDirectory(Path.Combine(extractDir, "Data", "Managed", "Metadata"));
            using (var zip = ZipFile.OpenRead(apkPath))
            {
                var x86Entry = zip.GetEntry("lib/x86/libil2cpp.so");
                var mdEntry = zip.GetEntry("assets/bin/Data/Managed/Metadata/global-metadata.dat");
                var ggmEntry = zip.GetEntry("assets/bin/Data/globalgamemanagers");
                Assert.NotNull(x86Entry);
                Assert.NotNull(mdEntry);
                Assert.NotNull(ggmEntry);
                x86Entry!.ExtractToFile(Path.Combine(extractDir, "libil2cpp.so"), overwrite: true);
                mdEntry!.ExtractToFile(Path.Combine(extractDir, "Data", "Managed", "Metadata", "global-metadata.dat"), overwrite: true);
                ggmEntry!.ExtractToFile(Path.Combine(extractDir, "Data", "globalgamemanagers"), overwrite: true);
            }

            var sink = Sink();
            using var ws = Il2CppWorkspace.Load(extractDir, sink, new WorkspaceOptions { SubstituteBcl = true });
            WorkspaceSetup.Attach(ws);

            Assert.Equal(16, ws.Metadata.Version.Major);
            Assert.NotNull(ws.Binary);
            Assert.Equal(CpuArchitecture.X86, ws.Binary!.Architecture);
            Assert.NotNull(ws.Registration);
            Assert.True(ws.Registration!.IsComplete);
            Assert.Empty(sink.Query(DiagnosticSeverity.Error));

            var summary = ExportService.ExportAll(
                ws, outDir, includeIl: false,
                filter: a => a.Name == "Assembly-CSharp");
            Assert.Equal(0, summary.Warnings);
            Assert.Equal(0, summary.Errors);

            var extraPath = Path.Combine(outDir, "Assembly-CSharp", "csharp", "-", "ExtraCoverageTests.cs");
            var extraCs = File.ReadAllText(extraPath);
            Assert.Contains("class ExtraCoverageTests", extraCs, StringComparison.Ordinal);
            Assert.DoesNotContain("Token: 0x00000000", extraCs, StringComparison.Ordinal);
        }
        finally
        {
            if (Directory.Exists(extractDir)) Directory.Delete(extractDir, true);
            if (Directory.Exists(outDir)) Directory.Delete(outDir, true);
        }
    }

    [Fact]
    public void WebGl530f1_AsmJs_DetectsToolchainAndExportsGroundTruth()
    {
        var webglDir = TargetDir("template", "530f1", "webgl");
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(webglDir, sink, new WorkspaceOptions { SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.Equal(16, ws.Metadata.Version.Major);
        Assert.IsType<AsmJsBinaryImage>(ws.Binary);
        Assert.Equal(NativeCompiler.Emscripten, ws.Toolchain.Compiler);
        Assert.Contains("asm.js", ws.Toolchain.Display, StringComparison.OrdinalIgnoreCase);
        Assert.Empty(sink.Query(DiagnosticSeverity.Warning));
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));

        var extraType = Assert.Single(ws.FindTypes("ExtraCoverageTests"));
        var boxType = Assert.Single(ws.FindTypes("GenericBox`1"));
        var extraCode = ws.Render(extraType, null, CodeView.CSharp);
        var boxCode = ws.Render(boxType, null, CodeView.CSharp);
        Assert.Contains("class ExtraCoverageTests", extraCode, StringComparison.Ordinal);
        Assert.Contains("GenericSwap<T>", extraCode, StringComparison.Ordinal);
        Assert.Contains("TestGenerics", extraCode, StringComparison.Ordinal);
        Assert.Contains("class GenericBox<T>", boxCode, StringComparison.Ordinal);
        Assert.DoesNotContain("Token: 0x00000000", extraCode, StringComparison.Ordinal);
        Assert.DoesNotContain("Token: 0x00000000", boxCode, StringComparison.Ordinal);

        var outDir = Path.Combine(Path.GetTempPath(), $"il2cpp-530-webgl-out-{Guid.NewGuid():N}");
        try
        {
            var summary = ExportService.ExportAll(
                ws, outDir, includeIl: false,
                filter: a => a.Name is "Assembly-CSharp" or "Assembly-CSharp-firstpass");
            Assert.Equal(0, summary.Warnings);
            Assert.Equal(0, summary.Errors);
        }
        finally
        {
            if (Directory.Exists(outDir)) Directory.Delete(outDir, true);
        }
    }

    [Fact]
    public void BclReferenceProvider_PrioritizesLegacyMonoOnlyForPre2018Unity()
    {
        var legacyMonoUnity = Path.Combine(
            Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles),
            "Unity", "Hub", "Editor", "5.3.0f1", "Editor", "Data", "Mono", "lib", "mono", "unity");
        var net48 = Path.Combine(
            Environment.GetFolderPath(Environment.SpecialFolder.ProgramFilesX86),
            "Reference Assemblies", "Microsoft", "Framework", ".NETFramework", "v4.8");
        if (!File.Exists(Path.Combine(legacyMonoUnity, "mscorlib.dll"))
            || !File.Exists(Path.Combine(net48, "mscorlib.dll")))
        {
            Assert.Skip("Requires both Unity 5.3.0f1 legacy Mono and .NET Framework 4.8 reference assemblies.");
        }

        var legacyProvider = new BclReferenceProvider(null, "5.3.0f1", null, NullDiagnosticSink.Instance);
        Assert.Equal(legacyMonoUnity, legacyProvider.SearchDirectories[0]);

        var modernProvider = new BclReferenceProvider(null, "2022.3.52f1", null, NullDiagnosticSink.Instance);
        var net48Index = modernProvider.SearchDirectories.ToList().FindIndex(
            d => string.Equals(d, net48, StringComparison.OrdinalIgnoreCase));
        var legacyIndex = modernProvider.SearchDirectories.ToList().FindIndex(
            d => string.Equals(d, legacyMonoUnity, StringComparison.OrdinalIgnoreCase));
        Assert.True(net48Index >= 0);
        Assert.True(legacyIndex < 0 || net48Index < legacyIndex);
    }

    [Fact]
    public void BclReferenceProvider_PrefersUnityAotOver471ApiFor2018To2020()
    {
        var hub = Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles), "Unity", "Hub", "Editor");
        var mono2020 = Path.Combine(hub, "2020.3.49f1", "Editor", "Data", "MonoBleedingEdge", "lib", "mono");
        var unityAot = Path.Combine(mono2020, "unityaot");
        var api471 = Path.Combine(mono2020, "4.7.1-api");
        if (!File.Exists(Path.Combine(unityAot, "mscorlib.dll")) || !File.Exists(Path.Combine(api471, "mscorlib.dll")))
            Assert.Skip("Requires Unity 2020.3.49f1 MonoBleedingEdge unityaot and 4.7.1-api.");

        var provider = new BclReferenceProvider(null, "2020.3.49f1", null, NullDiagnosticSink.Instance);
        var list = provider.SearchDirectories.ToList();
        var aotIdx = list.FindIndex(d => string.Equals(d, unityAot, StringComparison.OrdinalIgnoreCase));
        var apiIdx = list.FindIndex(d => string.Equals(d, api471, StringComparison.OrdinalIgnoreCase));
        Assert.True(aotIdx >= 0);
        Assert.True(apiIdx >= 0 && aotIdx < apiIdx);
    }

    [Fact]
    public void AsmJsBinaryImage_LoadsUncompressedUnityWebPair()
    {
        var tmp = Path.Combine(Path.GetTempPath(), "Il2CppStudio_AsmJsTest_" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(tmp);
        try
        {
            var jsPath = Path.Combine(tmp, "game.asm.code.unityweb");
            var memPath = Path.Combine(tmp, "game.asm.memory.unityweb");
            File.WriteAllText(jsPath, "var STATIC_BASE = 8; (function(global,env,buffer){ \"use asm\";function f0(){ return 0; } var FUNCTION_TABLE = [f0]; return { f0: f0 }; }) EMSCRIPTEN_END_ASM");
            File.WriteAllBytes(memPath, new byte[64]);

            Assert.True(AsmJsBinaryImage.CanLoad(jsPath));
            var sink = Sink();
            var img = AsmJsBinaryImage.TryLoad(jsPath, sink);
            Assert.True(img is not null, string.Join(" | ", sink.Snapshot().Select(e => e.Message)));
            Assert.True(img!.FunctionCount >= 1);
            Assert.Equal(8, img.StaticBase);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void Il2CppType_ByRefBitShift_V27UsesBit30AndV29UsesBit29()
    {
        var dir20 = TargetDir("template", "2020349f1", "windows", "64");
        var dir22 = TargetDir("template", "2022330f1", "windows", "64");

        using (var ws20 = Il2CppWorkspace.Load(dir20, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = false }))
        {
            Assert.Equal(27, ws20.Metadata.Version.Major);
            var dict = ws20.Model.Types.First(t => t.Name.StartsWith("Dictionary", StringComparison.Ordinal) && t.Methods.Any(m => m.Name == "TryGetValue"));
            var tgv = dict.Methods.First(m => m.Name == "TryGetValue");
            var mdef = ws20.Metadata.Methods[tgv.Index];
            var p1 = ws20.Metadata.Parameters[mdef.ParameterStart + 1];
            Assert.True(ws20.Registration!.TryGetType(p1.TypeIndex, out var tr));
            Assert.True(tr.ByRef);
            Assert.False(tr.Pinned);
        }
        using (var ws22 = Il2CppWorkspace.Load(dir22, NullDiagnosticSink.Instance, new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = false }))
        {
            Assert.Equal(29, ws22.Metadata.Version.Major);
            var dict = ws22.Model.Types.First(t => t.Name.StartsWith("Dictionary", StringComparison.Ordinal) && t.Methods.Any(m => m.Name == "TryGetValue"));
            var tgv = dict.Methods.First(m => m.Name == "TryGetValue");
            var mdef = ws22.Metadata.Methods[tgv.Index];
            var p1 = ws22.Metadata.Parameters[mdef.ParameterStart + 1];
            Assert.True(ws22.Registration!.TryGetType(p1.TypeIndex, out var tr));
            Assert.True(tr.ByRef);
            Assert.False(tr.Pinned);
        }
    }
}
