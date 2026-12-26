using System.Buffers.Binary;
using System.IO.Compression;
using System.Security.Cryptography;
using System.Text;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Fingerprinting;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Plugins;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Cross-platform bring-up: synthetic builds for every platform shape must locate and parse
/// their metadata, and native images must load and yield registration data. Real-build rows
/// that remain below skip when their local test data is absent.
/// </summary>
public sealed class PlatformMatrixTests
{
    private static string? Build(string name) => Target(name, requireDirectory: true);

    private static string? Target(string name, bool requireDirectory = false)
    {
        var root = TemplateBuildFixture.RepositoryRoot;
        var path = root is null ? null : Path.Combine(root, "testdata", name);
        var exists = path is not null && (Directory.Exists(path) || (!requireDirectory && File.Exists(path)));
        if (!exists) Assert.Skip($"Test target '{name}' not found.");
        return path;
    }

    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    [Theory]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 24)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX86, 24)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX86, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfX64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm32, 24)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.MachOArm64, 31)]
    public void Metadata_IsFoundAndParsed(SyntheticWorkspaceFixture.BinaryKind kind, int major)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(kind, new MetadataVersion(major));
        var sink = Sink();
        var files = GameFolderLocator.Locate(build.Root, sink);
        using var archiveOwner = files.Archive;
        Assert.Equal(build.MetadataPath, files.MetadataPath);
        Assert.Equal(build.BinaryPath, files.BinaryPath);
        using var md = GlobalMetadata.Load(files.MetadataPath!, sink);
        Assert.Equal(major, md.Version.Major);
        Assert.Equal(2, md.Images.Length);
        Assert.Equal(2, md.TypeDefinitions.Length);
        Assert.Equal(2, md.Methods.Length);
        Assert.Equal(SyntheticWorkspaceFixture.Literal, md.GetStringLiteral(0));
        var model = MetadataModel.Build(md, sink);
        var player = Assert.Single(model.Types, t => t.FullName == "Game.Player");
        Assert.Equal(["Run", "CallRun"], player.Methods.Select(m => m.Name));
        Assert.Equal(["hp", "lane"], player.Fields.Select(f => f.Name));
        Assert.All(md.SectionReports, r => { Assert.True(r.InBounds); Assert.True(r.Aligned); });
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
    }

    [Theory]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfX64, CpuArchitecture.X64)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm64, CpuArchitecture.Arm64)]
    public void Elf_LoadsWithRelocationsAndExports(
        SyntheticWorkspaceFixture.BinaryKind kind, CpuArchitecture arch)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(kind, new MetadataVersion(31));
        var sink = Sink();
        var files = GameFolderLocator.Locate(build.Root, sink);
        Assert.Equal(build.BinaryPath, files.BinaryPath);
        using var img = ElfBinaryImage.Load(files.BinaryPath!, sink);
        Assert.Equal(arch, img.Architecture);
        Assert.True(img.Is64Bit);
        Assert.Equal(
            [".text", ".plt", ".dynsym", ".dynstr", ".rela.plt", ".dynamic", ".rodata", ".data"],
            img.Sections.Select(s => s.Name));
        Assert.Equal(
            [("il2cpp_object_new", (ulong)SyntheticWorkspaceFixture.TextRva + 0x100),
             ("il2cpp_init", (ulong)SyntheticWorkspaceFixture.TextRva + 0x110)],
            img.GetSymbols().Where(s => s.Name.StartsWith("il2cpp_", StringComparison.Ordinal)));
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
    }

    [Theory]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 24)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX86, 24)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX86, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfX64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm32, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.MachOArm64, 31)]
    public void Workspace_RecoversRegistration(SyntheticWorkspaceFixture.BinaryKind kind, int major)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(kind, new MetadataVersion(major));
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(build.Root, sink);
        WorkspaceSetup.Attach(ws);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete, string.Join(" | ", sink.Query(DiagnosticSeverity.Warning).Select(e => e.Message)));
        Assert.Equal(2, ws.Registration.CodeGenModules.Count);
        Assert.Equal(["Assembly-CSharp.dll", "mscorlib.dll"], ws.Registration.CodeGenModules.Select(m => m.Name));
        var t = Assert.Single(ws.FindTypes("Game.Player"));
        Assert.Equal(
            [(ulong)SyntheticWorkspaceFixture.RunRva, (ulong)SyntheticWorkspaceFixture.CallRunRva],
            t.Methods.Select(ws.GetMethodRva));
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
    }

    /// <summary>Every CPU gets a native view, and calls into managed methods resolve to their names.</summary>
    [Theory]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX86)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm64)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm32)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeArm64)]
    public void Disassembly_ResolvesManagedCalls(SyntheticWorkspaceFixture.BinaryKind kind)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(kind, new MetadataVersion(31));
        using var ws = Il2CppWorkspace.Load(build.Root, Sink());
        WorkspaceSetup.Attach(ws);
        var m = Assert.Single(ws.FindTypes("Game.Player")).Methods.Single(x => x.Name == "CallRun");
        var asm = ws.DisassembleMethod(m);
        Assert.NotNull(asm);
        Assert.Contains("Game.Player::Run", asm);
    }

    [Theory]
    [InlineData("Template il2cpp android/Baldi's Basics Classic.arm64-v8a.apk", "2022.3.62f3", "data.unity3d")]
    [InlineData("Template il2cpp webgl", "2022.3.62f3", "data.unity3d")]
    [InlineData("2019 game il2cpp switch", "2019.4.27f1", "globalgamemanagers")]
    public void UnityFs_DetectsVersionAcrossPlatforms(string target, string expectedVersion, string expectedSource)
    {
        using var ws = Il2CppWorkspace.Load(Target(target)!, Sink());
        Assert.Equal(expectedVersion, ws.Environment.UnityVersion);
        Assert.Equal(expectedSource, ws.Environment.UnityVersionSource);
    }

    [Fact]
    public void UnityFs_DetectsVersionInSwitchTitleLayoutAndWebBundle()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-ufs-{Guid.NewGuid():N}");
        try
        {
            var dataDir = Path.Combine(tmp, "1", "Data");
            Directory.CreateDirectory(dataDir);
            var ufsPath = Path.Combine(dataDir, "data.unity3d");
            File.WriteAllBytes(ufsPath, BuildUnityBundle("UnityFS\0", 8, "5.x.x", "2021.3.29f1"));
            var env = EnvironmentDetector.Detect(tmp, null, null, null, Sink());
            Assert.Equal("2021.3.29f1", env.UnityVersion);
            Assert.Equal("data.unity3d", env.UnityVersionSource);

            var webPath = Path.Combine(tmp, "web.unity3d");
            File.WriteAllBytes(webPath, BuildUnityBundle("UnityWeb\0", 6, "5.x.x", "2019.4.40f1"));
            Assert.Equal("2019.4.40f1", EnvironmentDetector.ReadVersionFromSerializedFile(webPath));
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    [Fact]
    public void BinaryVersionStrings_RequireMajorityAgreementAndMetadataCompatibility()
    {
        static byte[] Embed(params string[] versions) =>
            Encoding.ASCII.GetBytes(string.Join("\0\0padding\0", versions));

        // Repeated runtime version strings with one stray candidate: majority wins.
        Assert.Equal("6000.0.58f2", EnvironmentDetector.ReadVersionFromBinaryBytes(
            Embed("6000.0.58f2", "6000.0.58f2", "6000.0.58f2", "6000.0.58f2", "2019.4.40f1"), metadataMajor: 31));
        // A single occurrence proves nothing.
        Assert.Null(EnvironmentDetector.ReadVersionFromBinaryBytes(Embed("6000.0.58f2"), metadataMajor: 31));
        // Split candidates decline rather than guessing.
        Assert.Null(EnvironmentDetector.ReadVersionFromBinaryBytes(
            Embed("6000.0.58f2", "6000.0.58f2", "6000.0.58f2", "2022.3.62f3", "2022.3.62f3"), metadataMajor: 31));
        // Metadata-incompatible winner declines.
        Assert.Null(EnvironmentDetector.ReadVersionFromBinaryBytes(
            Embed("2019.4.40f1", "2019.4.40f1", "2019.4.40f1", "2019.4.40f1"), metadataMajor: 31));
        // 31.1 is inferred from a proven Unity 6000.x version, never a header fact.
        Assert.Equal("31.1 (inferred from Unity version; header stores 31)",
            EnvironmentDetector.DisplayMetadataVersion("31", "6000.0.58f2"));
        Assert.Equal("31", EnvironmentDetector.DisplayMetadataVersion("31", "2022.3.62f3"));
        Assert.Equal("31", EnvironmentDetector.DisplayMetadataVersion("31", null));
    }

    [Fact]
    public void SwitchNsoPlugin_DecompressesLz4AndAppliesMod0Relocations()
    {
        var text = new byte[0x80];
        BinaryPrimitives.WriteUInt32LittleEndian(text.AsSpan(4, 4), 0x10);
        "MOD0"u8.CopyTo(text.AsSpan(0x10, 4));
        BinaryPrimitives.WriteInt32LittleEndian(text.AsSpan(0x14, 4), 0x20);
        BinaryPrimitives.WriteInt64LittleEndian(text.AsSpan(0x30, 8), 7);       // DT_RELA
        BinaryPrimitives.WriteUInt64LittleEndian(text.AsSpan(0x38, 8), 0x100);
        BinaryPrimitives.WriteInt64LittleEndian(text.AsSpan(0x40, 8), 8);       // DT_RELASZ
        BinaryPrimitives.WriteUInt64LittleEndian(text.AsSpan(0x48, 8), 24);
        BinaryPrimitives.WriteInt64LittleEndian(text.AsSpan(0x50, 8), 0);       // DT_NULL

        // Raw LZ4 literal-only block for 0x80 bytes: token 0xF0 (litLen=15) + ext byte 113 + literals.
        var compText = new byte[2 + text.Length];
        compText[0] = 0xF0;
        compText[1] = (byte)(text.Length - 15);
        text.CopyTo(compText.AsSpan(2));

        var rodata = new byte[0x40];
        BinaryPrimitives.WriteUInt64LittleEndian(rodata.AsSpan(0, 8), 0x200);   // r_offset
        BinaryPrimitives.WriteUInt64LittleEndian(rodata.AsSpan(8, 8), 1027);    // R_AARCH64_RELATIVE
        BinaryPrimitives.WriteInt64LittleEndian(rodata.AsSpan(16, 8), unchecked((long)0xCAFEBABE12345678UL));

        const uint textFileOff = 0x100;
        var roFileOff = textFileOff + (uint)compText.Length;
        var dataFileOff = roFileOff + (uint)rodata.Length;
        var raw = new byte[dataFileOff + 0x40];

        "NSO0"u8.CopyTo(raw.AsSpan(0, 4));
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x0C, 4), 1);       // .text LZ4 compressed
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x10, 4), textFileOff);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x14, 4), 0x0);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x18, 4), (uint)text.Length);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x20, 4), roFileOff);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x24, 4), 0x100);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x28, 4), (uint)rodata.Length);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x30, 4), dataFileOff);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x34, 4), 0x200);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x38, 4), 0x40);
        BinaryPrimitives.WriteUInt32LittleEndian(raw.AsSpan(0x60, 4), (uint)compText.Length);
        compText.CopyTo(raw.AsSpan((int)textFileOff));
        rodata.CopyTo(raw.AsSpan((int)roFileOff));

        var plugin = new SwitchNsoPlugin();
        Assert.True(plugin.CanLoad(raw.AsSpan(0, 16), "main"));
        using var img = plugin.Load("main", raw, Sink());
        Assert.Equal(BinaryFormat.Nso, img.Format);
        Assert.Equal(CpuArchitecture.Arm64, img.Architecture);
        Assert.Equal(0xCAFEBABE12345678UL, BinaryPrimitives.ReadUInt64LittleEndian(img.Data.Span.Slice(0x200, 8)));
    }

    [Theory]
    [InlineData("template il2cpp 2022 linux")]
    [InlineData("template il2cpp 2018 win 32")]
    [InlineData("Template il2cpp webgl no brotli")]
    [InlineData("template il2cpp 2019.3 webgl")]
    [InlineData("Template il2cpp android/Baldi's Basics Classic.arm64-v8a")]
    [InlineData("Template il2cpp android/Baldi's Basics Classic.armeabi-v7a")]
    public void MultiPlatform_LiftsAndDecompilesMethodBody(string build)
    {
        using var ws = Il2CppWorkspace.Load(Build(build)!, Sink());
        WorkspaceSetup.Attach(ws);
        var type = ws.FindTypes("CameraScript").Single();
        var start = type.Methods.Single(m => m.Name == "Start");
        var cs = ws.Render(type, start, CodeView.CSharp);
        Assert.True(cs.Contains("offset =", StringComparison.Ordinal) || cs.Contains("offset.x =", StringComparison.Ordinal), cs);
        Assert.Contains("player.transform.position", cs, StringComparison.Ordinal);
        Assert.DoesNotContain("throw null", cs, StringComparison.Ordinal);
    }

    [Fact]
    public void SwitchRealBuild_RecoversRegistrationAndDecompiles()
    {
        using var ws = Il2CppWorkspace.Load(Build("2019 game il2cpp switch")!, Sink());
        WorkspaceSetup.Attach(ws);
        Assert.Equal(24, ws.Metadata.Version.Major);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.True(ws.Registration.GenericMethodPointers.Count > 30000);
        var type = ws.FindTypes("AzukariyaWork").Single();
        var clear = type.Methods.Single(m => m.Name == "Clear");
        var cs = ws.Render(type, clear, CodeView.CSharp);
        Assert.Contains("PlayerWork.AzukariyaData.Clear()", cs, StringComparison.Ordinal);
    }

    [Fact]
    public void Ps4RealBuild_UnpacksSelfRecoversRegistrationAndDecompiles()
    {
        var dir = Build("Unity Game Ps4 template")!;
        using var ws = Il2CppWorkspace.Load(dir, Sink());
        WorkspaceSetup.Attach(ws);
        var elf = Assert.IsType<ElfBinaryImage>(ws.Binary);
        Assert.Equal(CpuArchitecture.X64, elf.Architecture);
        Assert.True(elf.AppliedRelocations > 100000);
        Assert.Equal(Core.Lifting.NativeAbi.SysV, ws.Abi);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.True(ws.AddressMap!.ResolvedMethodCount > 1000);

        // Direct .prx load also locates metadata and Unity headers from the PS4 game root.
        var prx = Path.Combine(dir, "Media", "Modules", "Il2CppUserAssemblies.prx");
        using var wsPrx = Il2CppWorkspace.Load(prx, Sink());
        Assert.True(wsPrx.Registration?.IsComplete);
        Assert.Equal(ws.Environment.UnityVersion, wsPrx.Environment.UnityVersion);

        var acs = ws.Model.Assemblies.First(a => a.Name == "Assembly-CSharp");
        var candidates = acs.Namespaces.SelectMany(n => n.Types)
            .Where(t => !t.Raw.IsInterface && !t.Raw.IsEnum && t.GenericParameters.Count == 0 && !t.Name.StartsWith('<'))
            .SelectMany(t => t.Methods.Where(m => !m.IsAbstract && !m.Name.StartsWith('.') && ws.GetMethodRva(m) != 0).Select(m => (t, m)))
            .Take(12);
        var rendered = candidates.Select(p => ws.Render(p.t, p.m, CodeView.CSharp)).ToList();
        Assert.Contains(rendered, cs => cs.Contains('{') && !cs.Contains("throw null;", StringComparison.Ordinal));
    }

    [Fact]
    public void AndroidSampleApk_LoadsAndRecoversRegistration()
    {
        var apk = Target("sample game unity android.apk")!;
        using var ws = Il2CppWorkspace.Load(apk, Sink());
        WorkspaceSetup.Attach(ws);
        var elf = Assert.IsType<ElfBinaryImage>(ws.Binary);
        Assert.Equal(CpuArchitecture.Arm64, elf.Architecture);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.True(ws.AddressMap!.ResolvedMethodCount > 1000);

        var acs = ws.Model.Assemblies.First(a => a.Name == "Assembly-CSharp");
        var candidates = acs.Namespaces.SelectMany(n => n.Types)
            .Where(t => !t.Raw.IsInterface && !t.Raw.IsEnum && t.GenericParameters.Count == 0 && !t.Name.StartsWith('<'))
            .SelectMany(t => t.Methods.Where(m => !m.IsAbstract && !m.Name.StartsWith('.') && ws.GetMethodRva(m) != 0).Select(m => (t, m)))
            .Take(12);
        var rendered = candidates.Select(p => ws.Render(p.t, p.m, CodeView.CSharp)).ToList();
        Assert.Contains(rendered, cs => cs.Contains('{') && !cs.Contains("throw null;", StringComparison.Ordinal));
    }

    [Fact]
    public void Ps4PkgExtractor_ExtractsPfscIndirectAndUserKeyedXtsWithoutExternalTools()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-pkg-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            // >12 direct blocks (14 * 0x1000 = 56 KiB) to exercise ib[0] indirect block table resolution.
            var prxBytes = new byte[14 * 0x1000 + 73];
            new Random(42).NextBytes(prxBytes);
            "SELF"u8.CopyTo(prxBytes);
            var metaBytes = new byte[] { 0xAF, 0x1B, 0xB1, 0xFA, 29, 0, 0, 0 };
            var unityBundle = BuildUnityBundle("UnityFS\0", 8, "5.x.x", "2020.3.42f1");

            // 1. Unencrypted outer PFS wrapping PFSC zlib-compressed inner PFS with indirect blocks.
            var innerPfs = BuildPfsImage(signed: false, blockSize: 0x1000,
            [
                ("Media/Modules/Il2CppUserAssemblies.prx", prxBytes),
                ("Media/Metadata/global-metadata.dat", metaBytes),
                ("Media/data.unity3d", unityBundle),
            ]);
            var pfscPayload = CompressPfsc(innerPfs, blockSize: 0x1000);
            var outerPlainPfs = BuildPfsImage(signed: false, blockSize: 0x1000, [("pfs_image.dat", pfscPayload)]);
            var plainPkgPath = Path.Combine(tmp, "unencrypted-pfsc.pkg");
            File.WriteAllBytes(plainPkgPath, WrapCntPkg(outerPlainPfs));

            var sink = Sink();
            var extractedDir = Ps4PkgExtractor.Extract(plainPkgPath, sink);
            Assert.NotNull(extractedDir);
            Assert.Equal(prxBytes, File.ReadAllBytes(Path.Combine(extractedDir!, "Media", "Modules", "Il2CppUserAssemblies.prx")));
            Assert.Equal(metaBytes, File.ReadAllBytes(Path.Combine(extractedDir, "Media", "Metadata", "global-metadata.dat")));
            var env = EnvironmentDetector.Detect(extractedDir, Path.Combine(extractedDir, "Media"), null, null, sink);
            Assert.Equal("2020.3.42f1", env.UnityVersion);
            Assert.Equal("data.unity3d", env.UnityVersionSource);

            // 2. Signed dinodeS32 + user-supplied EKPFS AES-128-XTS encrypted PFS.
            var outerSignedPfs = BuildPfsImage(signed: true, blockSize: 0x1000, [("pfs_image.dat", pfscPayload)]);
            var ekpfs = new byte[32];
            for (var i = 0; i < ekpfs.Length; i++) ekpfs[i] = (byte)(i + 1);
            var cryptSeed = new byte[16];
            for (var i = 0; i < cryptSeed.Length; i++) cryptSeed[i] = (byte)(0xA0 + i);
            EncryptPfsXts(outerSignedPfs, blockSize: 0x1000, ekpfs, cryptSeed);
            var xtsPkgPath = Path.Combine(tmp, "signed-xts.pkg");
            File.WriteAllBytes(xtsPkgPath, WrapCntPkg(outerSignedPfs));

            var sinkXts = Sink();
            var extractedXts = Ps4PkgExtractor.Extract(xtsPkgPath, sinkXts, ekpfs);
            Assert.NotNull(extractedXts);
            Assert.Equal(prxBytes, File.ReadAllBytes(Path.Combine(extractedXts!, "Media", "Modules", "Il2CppUserAssemblies.prx")));
            Assert.False(Ps4PkgExtractor.NeedsUserKey(plainPkgPath));
            Assert.True(Ps4PkgExtractor.NeedsUserKey(xtsPkgPath));

            // 3. Real encrypted FPKG (testdata\Unity Game Ps4 template.pkg) decrypts and loads natively with zero prompts.
            var root = TemplateBuildFixture.RepositoryRoot;
            var realPkg = root is null ? null : Path.Combine(root, "testdata", "Unity Game Ps4 template.pkg");
            if (realPkg is not null && File.Exists(realPkg))
            {
                Assert.False(Ps4PkgExtractor.NeedsUserKey(realPkg));
                var sinkReal = Sink();
                using var ws = Il2CppWorkspace.Load(realPkg, sinkReal);
                WorkspaceSetup.Attach(ws);
                Assert.NotNull(ws.Binary);
                Assert.True(ws.Registration!.IsComplete);
                Assert.True(ws.AddressMap!.ResolvedMethodCount > 1000);
            }
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    [Fact]
    public void SwitchNspExtractor_ExtractsNestedPfs0AndRomFs_ReportsEncryptedNca()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-nsp-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var mainNso = new byte[0x100];
            "NSO0"u8.CopyTo(mainNso);
            var exefsPfs = BuildPfs0([("main", mainNso)]);
            var metaBytes = new byte[] { 0xAF, 0x1B, 0xB1, 0xFA, 24, 0, 0, 0 };
            var unityBundle = BuildUnityBundle("UnityFS\0", 8, "5.x.x", "2021.3.15f1");
            var romfs = BuildRomFs(
            [
                ("Data/Managed/Metadata/global-metadata.dat", metaBytes),
                ("Data/data.unity3d", unityBundle),
            ]);

            var nspPath = Path.Combine(tmp, "sample-unencrypted.nsp");
            File.WriteAllBytes(nspPath, BuildPfs0([("exefs.pfs0", exefsPfs), ("romfs.bin", romfs)]));

            var sink = Sink();
            var files = GameFolderLocator.Locate(nspPath, sink);
            Assert.NotNull(files.BinaryPath);
            Assert.EndsWith("main", files.BinaryPath!, StringComparison.OrdinalIgnoreCase);
            Assert.NotNull(files.MetadataPath);
            Assert.EndsWith("global-metadata.dat", files.MetadataPath!, StringComparison.OrdinalIgnoreCase);
            Assert.NotNull(files.DataFolder);
            var env = EnvironmentDetector.Detect(files.Root, files.DataFolder, files.BinaryPath, null, sink);
            Assert.Equal("2021.3.15f1", env.UnityVersion);
            Assert.Equal("data.unity3d", env.UnityVersionSource);

            var encNspPath = Path.Combine(tmp, "encrypted.nsp");
            File.WriteAllBytes(encNspPath, BuildPfs0([("0000000000000000.nca", new byte[64])]));
            Assert.True(SwitchNspExtractor.RequiresKeyset(encNspPath));
            var sinkEnc = Sink();
            Assert.Null(SwitchNspExtractor.Extract(encNspPath, sinkEnc));
            Assert.Contains(sinkEnc.Query(DiagnosticSeverity.Error), d => d.Message.Contains(".nca", StringComparison.OrdinalIgnoreCase));
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    [Fact]
    public void SwitchNspExtractor_DecryptsSyntheticNca3WithByokKeyset_KeyAreaAndTicket()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-byok-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            // Generate fresh random keys at runtime (zero hardcoded Nintendo keys).
            var headerKey = RandomNumberGenerator.GetBytes(32);
            var masterKey0 = RandomNumberGenerator.GetBytes(16);
            var aesKekSrc = RandomNumberGenerator.GetBytes(16);
            var aesKeySrc = RandomNumberGenerator.GetBytes(16);
            var kakAppSrc = RandomNumberGenerator.GetBytes(16);
            var titleKekSrc = RandomNumberGenerator.GetBytes(16);

            Span<byte> s1 = stackalloc byte[16], s2 = stackalloc byte[16];
            var kak0 = new byte[16];
            AesEcbDecrypt(masterKey0, aesKekSrc, s1);
            AesEcbDecrypt(s1, kakAppSrc, s2);
            AesEcbDecrypt(s2, aesKeySrc, kak0);

            var titleKek0 = new byte[16];
            AesEcbDecrypt(masterKey0, titleKekSrc, titleKek0);

            var keysPath = Path.Combine(tmp, "test.prod.keys");
            File.WriteAllText(keysPath, string.Join('\n',
                $"header_key = {Convert.ToHexStringLower(headerKey)}",
                $"master_key_00 = {Convert.ToHexStringLower(masterKey0)}",
                $"aes_kek_generation_source = {Convert.ToHexStringLower(aesKekSrc)}",
                $"aes_key_generation_source = {Convert.ToHexStringLower(aesKeySrc)}",
                $"key_area_key_application_source = {Convert.ToHexStringLower(kakAppSrc)}",
                $"titlekek_source = {Convert.ToHexStringLower(titleKekSrc)}"));

            var mainNso = new byte[0x180];
            RandomNumberGenerator.Fill(mainNso);
            "NSO0"u8.CopyTo(mainNso);
            var metaBytes = new byte[] { 0xAF, 0x1B, 0xB1, 0xFA, 24, 0, 0, 0, 1, 2, 3, 4 };
            var unityBundle = BuildUnityBundle("UnityFS\0", 8, "5.x.x", "2022.3.10f1");
            var exefsPfs = BuildPfs0([("main", mainNso)]);
            var romfs = BuildRomFs([("Data/Managed/Metadata/global-metadata.dat", metaBytes), ("Data/data.unity3d", unityBundle)]);

            // Case A: NCA3 encrypted via KeyArea slot 2 (key_area_key_application_00).
            var ctrKeyA = RandomNumberGenerator.GetBytes(16);
            var ncaA = BuildSyntheticNca3(headerKey, kak0, ctrKeyA, rightsId: null, exefsPfs, romfs);
            var nspA = Path.Combine(tmp, "game-keyarea.nsp");
            File.WriteAllBytes(nspA, BuildPfs0([("program.nca", ncaA)]));

            Assert.True(SwitchNspExtractor.RequiresKeyset(nspA));
            Assert.False(SwitchNspExtractor.RequiresKeyset(Path.Combine(tmp, "missing.nsp")));
            Assert.Null(SwitchNspExtractor.Extract(nspA, Sink()));

            var filesA = GameFolderLocator.Locate(nspA, Sink(), new WorkspaceOptions { SwitchKeysetPath = keysPath });
            Assert.NotNull(filesA.BinaryPath);
            Assert.NotNull(filesA.MetadataPath);
            Assert.Equal(mainNso, File.ReadAllBytes(filesA.BinaryPath!));
            Assert.Equal(metaBytes, File.ReadAllBytes(filesA.MetadataPath!));
            var envA = EnvironmentDetector.Detect(filesA.Root, filesA.DataFolder, filesA.BinaryPath, null, Sink());
            Assert.Equal("2022.3.10f1", envA.UnityVersion);

            // Case B: NCA3 encrypted via RightsId + ES Ticket V2 (.tik) common title key.
            var rightsId = RandomNumberGenerator.GetBytes(16);
            rightsId[15] = 0x01;
            var titleKeyB = RandomNumberGenerator.GetBytes(16);
            var encTitleKeyB = new byte[16];
            AesEcbEncrypt(titleKek0, titleKeyB, encTitleKeyB);
            var tik = BuildSyntheticTicketV2(encTitleKeyB, masterKeyRev: 1, rightsId);
            var ncaB = BuildSyntheticNca3(headerKey, kak0, titleKeyB, rightsId, exefsPfs, romfs);
            var nspB = Path.Combine(tmp, "game-ticket.nsp");
            File.WriteAllBytes(nspB, BuildPfs0([("program.nca", ncaB), ("title.tik", tik)]));

            Assert.True(SwitchNspExtractor.RequiresKeyset(nspB));
            var filesB = GameFolderLocator.Locate(nspB, Sink(), new WorkspaceOptions { SwitchKeysetPath = keysPath });
            Assert.NotNull(filesB.BinaryPath);
            Assert.NotNull(filesB.MetadataPath);
            Assert.Equal(mainNso, File.ReadAllBytes(filesB.BinaryPath!));
            Assert.Equal(metaBytes, File.ReadAllBytes(filesB.MetadataPath!));
        }
        finally
        {
            if (Directory.Exists(tmp)) Directory.Delete(tmp, recursive: true);
        }
    }

    [Fact]
    public void SwitchRealNsp_LoadsWithByokProdKeys_BothSiblingTitleKeysAndEmbeddedTikFallback()
    {
        var nsp = Target(Path.Combine("2019 unity game", "Pokemon Shining Pearl [010018E011D92000][v0].nsp"))!;
        var prodKeys = Target(Path.Combine("Switch_ProdKeys", "prod.keys"))!;

        // 1. User supplies prod.keys with sibling title.keys in the same folder.
        var sinkWithSibling = Sink();
        using (var ws = Il2CppWorkspace.Load(nsp, sinkWithSibling, new WorkspaceOptions { SwitchKeysetPath = prodKeys }))
        {
            Assert.NotNull(ws.Registration);
            Assert.True(ws.Registration!.IsComplete);
            Assert.True(ws.AddressMap?.ResolvedMethodCount > 10_000);
            Assert.Equal("2019.4.27f1", ws.Environment.UnityVersion);
            Assert.Empty(sinkWithSibling.Query(DiagnosticSeverity.Warning));
            Assert.Empty(sinkWithSibling.Query(DiagnosticSeverity.Error));
        }

        // 2. Isolated prod.keys ONLY (no sibling title.keys): falls back cleanly to embedded .tik inside the .nsp.
        var tmpKeysDir = Path.Combine(Path.GetTempPath(), $"il2cppstudio-byok-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmpKeysDir);
        try
        {
            var isolatedProdKeys = Path.Combine(tmpKeysDir, "prod.keys");
            File.Copy(prodKeys, isolatedProdKeys);

            var sinkTikOnly = Sink();
            using var wsTik = Il2CppWorkspace.Load(nsp, sinkTikOnly, new WorkspaceOptions { SwitchKeysetPath = isolatedProdKeys });
            Assert.NotNull(wsTik.Registration);
            Assert.True(wsTik.Registration!.IsComplete);
            Assert.True(wsTik.AddressMap?.ResolvedMethodCount > 10_000);
            Assert.Equal("2019.4.27f1", wsTik.Environment.UnityVersion);
            Assert.Empty(sinkTikOnly.Query(DiagnosticSeverity.Warning));
            Assert.Empty(sinkTikOnly.Query(DiagnosticSeverity.Error));
        }
        finally
        {
            if (Directory.Exists(tmpKeysDir)) Directory.Delete(tmpKeysDir, recursive: true);
        }
    }

    [Fact]
    public void WebGl2019_SplitFunctionTable_RecoversGenericPointersMetadataUsagesAndDecompilesCleanly()
    {
        if (Build("template il2cpp 2019.3 webgl") is not { } dir) return;
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(dir, sink);
        WorkspaceSetup.Attach(ws);
        var wasm = Assert.IsType<WasmBinaryImage>(ws.Binary);
        Assert.True(wasm.IsSplitFunctionTable);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.GenericMethodPointers.Count > 10_000, $"Expected >10000 generic method pointers, got {ws.Registration.GenericMethodPointers.Count}");
        Assert.True(ws.Registration.MetadataUsages.Count > 11_000, $"Expected >11000 metadata usages, got {ws.Registration.MetadataUsages.Count}");

        string RenderType(string name) => ws.Render(ws.Model.Types.Single(t => t.Name == name && t.DeclaringType is null), null, CodeView.CSharp);

        var cam = RenderType("CameraScript");
        Assert.Contains("offset = ", cam);
        Assert.DoesNotContain("m_CachedPtr", cam);
        Assert.DoesNotContain("throw null;", cam);

        var amb = RenderType("AmbienceScript");
        Assert.Contains("Random.Range", amb);
        Assert.Contains("PlayOneShot", amb);
        Assert.DoesNotContain("throw null;", amb);

        var click = RenderType("ClickableTest");
        Assert.Contains("\"Player\"", click);
        Assert.Contains("\"Notebook\"", click);
        Assert.DoesNotContain("wasm_fn_", click);
        Assert.DoesNotContain("throw null;", click);

        var player = RenderType("PlayerScript");
        Assert.Contains("Singleton<InputManager>", player);
        Assert.Contains("\"Baldi\"", player);
        Assert.Contains("\"Playtime\"", player);
        Assert.Contains("frozenPosition = ", player);
        Assert.DoesNotContain("throw null;", player);
    }

    [Fact]
    public void WebGl2019_DirectWasmCodeUnityweb_LoadsAndLifts()
    {
        if (Build("template il2cpp 2019.3 webgl") is not { } dir) return;
        var wasmPath = Path.Combine(dir, "Build", "Neuer Ordner.wasm.code.unityweb");
        if (!File.Exists(wasmPath)) return;

        using var ws = Il2CppWorkspace.Load(wasmPath, Sink());
        WorkspaceSetup.Attach(ws);
        Assert.IsType<WasmBinaryImage>(ws.Binary);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.GenericMethodPointers.Count > 10_000);
        var click = ws.Render(ws.Model.Types.Single(t => t.Name == "ClickableTest" && t.DeclaringType is null), null, CodeView.CSharp);
        Assert.Contains("\"Player\"", click);
        Assert.DoesNotContain("throw null;", click);
    }

    [Fact]
    public void WebGl2022_NonSplitFunctionTable_IsFalse()
    {
        if (Build("Template il2cpp webgl") is not { } dir) return;
        using var ws = Il2CppWorkspace.Load(dir, Sink());
        var wasm = Assert.IsType<WasmBinaryImage>(ws.Binary);
        Assert.False(wasm.IsSplitFunctionTable);
    }

    private static byte[] BuildUnityBundle(string magic, int formatVer, string playerVer, string revision)
    {
        using var ms = new MemoryStream();
        ms.Write(Encoding.ASCII.GetBytes(magic));
        Span<byte> ver = stackalloc byte[4];
        BinaryPrimitives.WriteInt32BigEndian(ver, formatVer);
        ms.Write(ver);
        ms.Write(Encoding.ASCII.GetBytes(playerVer));
        ms.WriteByte(0);
        ms.Write(Encoding.ASCII.GetBytes(revision));
        ms.WriteByte(0);
        ms.Write(new byte[32]);
        return ms.ToArray();
    }

    private static byte[] WrapCntPkg(byte[] pfs)
    {
        const ulong pfsOff = 0x1000;
        var pkg = new byte[(int)pfsOff + pfs.Length];
        BinaryPrimitives.WriteUInt32BigEndian(pkg.AsSpan(0, 4), 0x7F434E54);
        BinaryPrimitives.WriteUInt64BigEndian(pkg.AsSpan(0x410, 8), pfsOff);
        BinaryPrimitives.WriteUInt64BigEndian(pkg.AsSpan(0x418, 8), (ulong)pfs.Length);
        pfs.CopyTo(pkg.AsSpan((int)pfsOff));
        return pkg;
    }

    private static byte[] CompressPfsc(byte[] raw, uint blockSize)
    {
        var blockCount = (int)((raw.Length + blockSize - 1) / blockSize);
        var offsetsStart = 0x40UL;
        var dataStart = offsetsStart + (ulong)((blockCount + 1) * 8);
        using var ms = new MemoryStream();
        ms.Write(new byte[(int)dataStart]);
        var offsets = new ulong[blockCount + 1];
        for (var i = 0; i < blockCount; i++)
        {
            offsets[i] = (ulong)ms.Position;
            var off = i * (int)blockSize;
            var len = Math.Min((int)blockSize, raw.Length - off);
            using var zbuf = new MemoryStream();
            using (var z = new ZLibStream(zbuf, CompressionLevel.Fastest, leaveOpen: true))
                z.Write(raw, off, len);
            var packed = zbuf.ToArray();
            if (len == (int)blockSize && packed.Length >= len)
                ms.Write(raw, off, len);
            else
                ms.Write(packed);
        }
        offsets[blockCount] = (ulong)ms.Position;
        var res = ms.ToArray();
        BinaryPrimitives.WriteUInt32LittleEndian(res.AsSpan(0x00, 4), 0x43534650);
        BinaryPrimitives.WriteUInt32LittleEndian(res.AsSpan(0x0C, 4), blockSize);
        BinaryPrimitives.WriteUInt64LittleEndian(res.AsSpan(0x18, 8), offsetsStart);
        BinaryPrimitives.WriteUInt64LittleEndian(res.AsSpan(0x20, 8), dataStart);
        BinaryPrimitives.WriteUInt64LittleEndian(res.AsSpan(0x28, 8), (ulong)raw.Length);
        for (var i = 0; i <= blockCount; i++)
            BinaryPrimitives.WriteUInt64LittleEndian(res.AsSpan((int)offsetsStart + i * 8, 8), offsets[i]);
        return res;
    }

    private static byte[] BuildPfsImage(bool signed, uint blockSize, (string Path, byte[] Data)[] files)
    {
        // Unified inode allocation (0 = dummy, 1 = superroot).
        var inoDirChildren = new Dictionary<int, List<(string Name, int ChildIno, bool IsDir)>> { [1] = [] };
        var inoData = new Dictionary<int, byte[]>();
        var nextIno = 2;

        int EnsureDir(int parent, string name)
        {
            foreach (var c in inoDirChildren[parent])
                if (c.IsDir && c.Name == name) return c.ChildIno;
            var id = nextIno++;
            inoDirChildren[parent].Add((name, id, true));
            inoDirChildren[id] = [];
            return id;
        }

        foreach (var (path, data) in files)
        {
            var parts = path.Split('/');
            var cur = 1;
            for (var i = 0; i < parts.Length - 1; i++)
                cur = EnsureDir(cur, parts[i]);
            var fIno = nextIno++;
            inoDirChildren[cur].Add((parts[^1], fIno, false));
            inoData[fIno] = data;
        }

        foreach (var (dirIno, children) in inoDirChildren)
        {
            using var dms = new MemoryStream();
            foreach (var (name, childIno, isDir) in children)
            {
                var nb = Encoding.UTF8.GetBytes(name);
                var entSize = ((16 + nb.Length + 7) / 8) * 8;
                var ent = new byte[entSize];
                BinaryPrimitives.WriteInt32LittleEndian(ent.AsSpan(0, 4), childIno);
                BinaryPrimitives.WriteInt32LittleEndian(ent.AsSpan(4, 4), isDir ? 3 : 2);
                BinaryPrimitives.WriteInt32LittleEndian(ent.AsSpan(8, 4), nb.Length);
                BinaryPrimitives.WriteInt32LittleEndian(ent.AsSpan(12, 4), entSize);
                nb.CopyTo(ent.AsSpan(16));
                dms.Write(ent);
            }
            inoData[dirIno] = dms.ToArray();
        }

        var inodeSize = signed ? 0x2C8 : 0xA8;
        var entryStride = signed ? 36 : 4;
        var entryBlockOff = signed ? 32 : 0;
        var ptrsPerBlock = (int)(blockSize / (uint)entryStride);
        var totalInodes = nextIno;
        var inodesPerBlock = (int)(blockSize / (uint)inodeSize);
        var inodeBlocks = (totalInodes + inodesPerBlock - 1) / inodesPerBlock;
        var nextFreeBlock = 1 + inodeBlocks;

        var imgBlocks = new List<byte[]>();
        for (var i = 0; i < nextFreeBlock; i++) imgBlocks.Add(new byte[blockSize]);

        for (var ino = 1; ino < totalInodes; ino++)
        {
            var data = inoData[ino];
            var needed = Math.Max(1, (int)((data.Length + blockSize - 1) / blockSize));
            var alloc = new List<int>(needed);
            for (var b = 0; b < needed; b++)
            {
                var blkBuf = new byte[blockSize];
                var off = b * (int)blockSize;
                if (off < data.Length)
                    Array.Copy(data, off, blkBuf, 0, Math.Min((int)blockSize, data.Length - off));
                alloc.Add(nextFreeBlock++);
                imgBlocks.Add(blkBuf);
            }

            var inoBlkIdx = 1 + ino / inodesPerBlock;
            var inoOffInBlk = (ino % inodesPerBlock) * inodeSize;
            var inoSpan = imgBlocks[inoBlkIdx].AsSpan(inoOffInBlk, inodeSize);
            BinaryPrimitives.WriteUInt16LittleEndian(inoSpan.Slice(0, 2), (ushort)(inoDirChildren.ContainsKey(ino) ? 0x416D : 0x816D));
            BinaryPrimitives.WriteUInt64LittleEndian(inoSpan.Slice(8, 8), (ulong)data.Length);
            BinaryPrimitives.WriteUInt32LittleEndian(inoSpan.Slice(0x60, 4), (uint)alloc.Count);

            for (var d = 0; d < 12 && d < alloc.Count; d++)
                BinaryPrimitives.WriteInt32LittleEndian(inoSpan.Slice(0x64 + d * entryStride + entryBlockOff, 4), alloc[d]);

            if (alloc.Count > 12)
            {
                var indBlkNo = nextFreeBlock++;
                var indBuf = new byte[blockSize];
                imgBlocks.Add(indBuf);
                BinaryPrimitives.WriteInt32LittleEndian(inoSpan.Slice(0x64 + 12 * entryStride + entryBlockOff, 4), indBlkNo);
                for (var idx = 12; idx < alloc.Count && idx - 12 < ptrsPerBlock; idx++)
                    BinaryPrimitives.WriteInt32LittleEndian(indBuf.AsSpan((idx - 12) * entryStride + entryBlockOff, 4), alloc[idx]);
            }
        }

        // Write PFS superblock at block 0 per orbis-pfs/src/header.rs (0x30=ndinode, 0x40=ndinodeblock, 0x48=superroot_ino).
        var super = imgBlocks[0].AsSpan();
        BinaryPrimitives.WriteUInt64LittleEndian(super.Slice(0, 8), 1);
        BinaryPrimitives.WriteUInt32LittleEndian(super.Slice(8, 4), 0x01332A0B);
        BinaryPrimitives.WriteUInt16LittleEndian(super.Slice(0x1C, 2), (ushort)(signed ? 1 : 0));
        BinaryPrimitives.WriteUInt32LittleEndian(super.Slice(0x20, 4), blockSize);
        BinaryPrimitives.WriteUInt64LittleEndian(super.Slice(0x28, 8), (ulong)imgBlocks.Count);
        BinaryPrimitives.WriteUInt64LittleEndian(super.Slice(0x30, 8), (ulong)totalInodes);
        BinaryPrimitives.WriteUInt64LittleEndian(super.Slice(0x38, 8), (ulong)(imgBlocks.Count - 1 - inodeBlocks));
        BinaryPrimitives.WriteUInt64LittleEndian(super.Slice(0x40, 8), (ulong)inodeBlocks);
        BinaryPrimitives.WriteUInt64LittleEndian(super.Slice(0x48, 8), 1);

        var output = new byte[imgBlocks.Count * (int)blockSize];
        for (var i = 0; i < imgBlocks.Count; i++)
            imgBlocks[i].CopyTo(output.AsSpan(i * (int)blockSize));
        return output;
    }

    private static void EncryptPfsXts(byte[] pfs, uint blockSize, byte[] ekpfs, byte[] cryptSeed)
    {
        var mode = BinaryPrimitives.ReadUInt16LittleEndian(pfs.AsSpan(0x1C, 2));
        BinaryPrimitives.WriteUInt16LittleEndian(pfs.AsSpan(0x1C, 2), (ushort)(mode | 0x4));
        cryptSeed.CopyTo(pfs.AsSpan(0x370, 16));

        Span<byte> msg = stackalloc byte[20];
        BinaryPrimitives.WriteUInt32LittleEndian(msg, 1);
        cryptSeed.CopyTo(msg[4..]);
        Span<byte> derived = stackalloc byte[32];
        HMACSHA256.HashData(ekpfs, msg, derived);

        using var aesT = Aes.Create();
        aesT.Mode = CipherMode.ECB;
        aesT.Padding = PaddingMode.None;
        aesT.Key = derived[..16].ToArray();

        using var aesD = Aes.Create();
        aesD.Mode = CipherMode.ECB;
        aesD.Padding = PaddingMode.None;
        aesD.Key = derived.Slice(16, 16).ToArray();

        const int sectorSize = 0x1000;
        Span<byte> tweakIn = stackalloc byte[16];
        Span<byte> tweak = stackalloc byte[16];
        Span<byte> tmp = stackalloc byte[16];
        for (var off = (int)blockSize; off < pfs.Length; off += sectorSize)
        {
            var sec = (ulong)(off / sectorSize);
            tweakIn.Clear();
            BinaryPrimitives.WriteUInt64LittleEndian(tweakIn, sec);
            aesT.EncryptEcb(tweakIn, tweak, PaddingMode.None);

            var end = Math.Min(sectorSize, pfs.Length - off);
            for (var sub = 0; sub + 16 <= end; sub += 16)
            {
                var slice = pfs.AsSpan(off + sub, 16);
                for (var i = 0; i < 16; i++) slice[i] ^= tweak[i];
                aesD.EncryptEcb(slice, tmp, PaddingMode.None);
                for (var i = 0; i < 16; i++) slice[i] = (byte)(tmp[i] ^ tweak[i]);

                var carry = 0;
                for (var i = 0; i < 16; i++)
                {
                    var next = (tweak[i] >> 7) & 1;
                    tweak[i] = (byte)((tweak[i] << 1) | carry);
                    carry = next;
                }
                if (carry != 0) tweak[0] ^= 0x87;
            }
        }
    }

    private static byte[] BuildPfs0((string Name, byte[] Data)[] files)
    {
        using var strMs = new MemoryStream();
        var nameOffs = new uint[files.Length];
        for (var i = 0; i < files.Length; i++)
        {
            nameOffs[i] = (uint)strMs.Position;
            strMs.Write(Encoding.UTF8.GetBytes(files[i].Name));
            strMs.WriteByte(0);
        }
        while (strMs.Length % 16 != 0) strMs.WriteByte(0);
        var strTable = strMs.ToArray();

        var dataStart = 16 + files.Length * 24 + strTable.Length;
        using var outMs = new MemoryStream();
        outMs.Write(new byte[dataStart]);
        var relOff = 0UL;
        var meta = outMs.GetBuffer();
        for (var i = 0; i < files.Length; i++)
        {
            var e = 16 + i * 24;
            BinaryPrimitives.WriteUInt64LittleEndian(outMs.GetBuffer().AsSpan(e, 8), relOff);
            BinaryPrimitives.WriteUInt64LittleEndian(outMs.GetBuffer().AsSpan(e + 8, 8), (ulong)files[i].Data.Length);
            BinaryPrimitives.WriteUInt32LittleEndian(outMs.GetBuffer().AsSpan(e + 16, 4), nameOffs[i]);
            relOff += (ulong)files[i].Data.Length;
        }
        foreach (var (_, data) in files) outMs.Write(data);

        var buf = outMs.ToArray();
        "PFS0"u8.CopyTo(buf);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(4, 4), (uint)files.Length);
        BinaryPrimitives.WriteUInt32LittleEndian(buf.AsSpan(8, 4), (uint)strTable.Length);
        strTable.CopyTo(buf.AsSpan(16 + files.Length * 24));
        return buf;
    }

    private static byte[] BuildRomFs((string Path, byte[] Data)[] files)
    {
        // Build simple Switch RomFS (header 0x50, dirTable, fileTable, aligned data at 0x200 + tables).
        using var dirStream = new MemoryStream();
        using var fileStream = new MemoryStream();
        using var dataStream = new MemoryStream();

        var dirs = new Dictionary<string, (uint Off, uint Parent, uint Sibling, uint Child, uint File, string Name)>
        {
            [string.Empty] = (0, 0, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, string.Empty),
        };
        var dirOrder = new List<string> { string.Empty };
        var dirFiles = new Dictionary<string, List<(string Name, uint Off, ulong DataOff, ulong DataSize)>> { [string.Empty] = [] };

        uint curDirOff = 0x18; // root has nameLen=0 -> 0x18 bytes
        uint EnsureDir(string path)
        {
            if (dirs.TryGetValue(path, out var existing)) return existing.Off;
            var slash = path.LastIndexOf('/');
            var parentPath = slash < 0 ? string.Empty : path[..slash];
            var name = slash < 0 ? path : path[(slash + 1)..];
            var parentOff = EnsureDir(parentPath);
            var off = curDirOff;
            var nb = Encoding.UTF8.GetBytes(name);
            curDirOff += (uint)(0x18 + ((nb.Length + 3) & ~3));
            dirs[path] = (off, parentOff, 0xFFFFFFFF, 0xFFFFFFFF, 0xFFFFFFFF, name);
            dirOrder.Add(path);
            dirFiles[path] = [];
            var p = dirs[parentPath];
            if (p.Child == 0xFFFFFFFF)
                dirs[parentPath] = (p.Off, p.Parent, p.Sibling, off, p.File, p.Name);
            else
            {
                // Link at front of child chain by pointing new dir's sibling to old child and updating parent.child.
                var d = dirs[path];
                dirs[path] = (d.Off, d.Parent, p.Child, d.Child, d.File, d.Name);
                dirs[parentPath] = (p.Off, p.Parent, p.Sibling, off, p.File, p.Name);
            }
            return off;
        }

        uint curFileOff = 0;
        foreach (var (path, data) in files)
        {
            var slash = path.LastIndexOf('/');
            var dirPath = slash < 0 ? string.Empty : path[..slash];
            var fName = slash < 0 ? path : path[(slash + 1)..];
            var dOff = EnsureDir(dirPath);
            var dataOff = (ulong)dataStream.Position;
            dataStream.Write(data);

            var fOff = curFileOff;
            var nb = Encoding.UTF8.GetBytes(fName);
            curFileOff += (uint)(0x20 + ((nb.Length + 3) & ~3));
            dirFiles[dirPath].Add((fName, fOff, dataOff, (ulong)data.Length));

            var d = dirs[dirPath];
            dirs[dirPath] = (d.Off, d.Parent, d.Sibling, d.Child, fOff, d.Name);
        }

        foreach (var dp in dirOrder)
        {
            var d = dirs[dp];
            var nb = Encoding.UTF8.GetBytes(d.Name);
            var ent = new byte[0x18 + ((nb.Length + 3) & ~3)];
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x00, 4), d.Parent);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x04, 4), d.Sibling);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x08, 4), d.Child);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x0C, 4), d.File);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x10, 4), 0xFFFFFFFF);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x14, 4), (uint)nb.Length);
            nb.CopyTo(ent.AsSpan(0x18));
            dirStream.Write(ent);
        }

        // Write files in offset order, linking each file to the previous file added in the same directory.
        var lastInDir = new Dictionary<string, uint>();
        var flatFiles = new List<(string Dir, string Name, uint Off, ulong DataOff, ulong DataSize)>();
        foreach (var (dp, list) in dirFiles)
            foreach (var f in list)
                flatFiles.Add((dp, f.Name, f.Off, f.DataOff, f.DataSize));
        flatFiles.Sort((a, b) => a.Off.CompareTo(b.Off));
        foreach (var f in flatFiles)
        {
            var nb = Encoding.UTF8.GetBytes(f.Name);
            var ent = new byte[0x20 + ((nb.Length + 3) & ~3)];
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x00, 4), dirs[f.Dir].Off);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x04, 4), lastInDir.TryGetValue(f.Dir, out var prev) ? prev : 0xFFFFFFFF);
            BinaryPrimitives.WriteUInt64LittleEndian(ent.AsSpan(0x08, 8), f.DataOff);
            BinaryPrimitives.WriteUInt64LittleEndian(ent.AsSpan(0x10, 8), f.DataSize);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x18, 4), 0xFFFFFFFF);
            BinaryPrimitives.WriteUInt32LittleEndian(ent.AsSpan(0x1C, 4), (uint)nb.Length);
            nb.CopyTo(ent.AsSpan(0x20));
            fileStream.Write(ent);
            lastInDir[f.Dir] = f.Off;
        }

        const ulong dataBase = 0x200;
        var dirBytes = dirStream.ToArray();
        var fileBytes = fileStream.ToArray();
        var dataBytes = dataStream.ToArray();

        const ulong dirHashOff = dataBase;
        const ulong dirHashSz = 0x10;
        var dirTableOff = dirHashOff + dirHashSz;
        var fileHashOff = dirTableOff + (ulong)dirBytes.Length;
        const ulong fileHashSz = 0x10;
        var fileTableOff = fileHashOff + fileHashSz;
        var payloadOff = fileTableOff + (ulong)fileBytes.Length;

        var total = new byte[(int)payloadOff + dataBytes.Length];
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x00, 8), 0x50);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x08, 8), dirHashOff);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x10, 8), dirHashSz);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x18, 8), dirTableOff);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x20, 8), (ulong)dirBytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x28, 8), fileHashOff);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x30, 8), fileHashSz);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x38, 8), fileTableOff);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x40, 8), (ulong)fileBytes.Length);
        BinaryPrimitives.WriteUInt64LittleEndian(total.AsSpan(0x48, 8), payloadOff);
        dirBytes.CopyTo(total.AsSpan((int)dirTableOff));
        fileBytes.CopyTo(total.AsSpan((int)fileTableOff));
        dataBytes.CopyTo(total.AsSpan((int)payloadOff));
        return total;
    }

    private static void AesEcbEncrypt(ReadOnlySpan<byte> key, ReadOnlySpan<byte> src, Span<byte> dst)
    {
        using var aes = Aes.Create();
        aes.Key = key.ToArray();
        aes.EncryptEcb(src, dst, PaddingMode.None);
    }

    private static void AesEcbDecrypt(ReadOnlySpan<byte> key, ReadOnlySpan<byte> src, Span<byte> dst)
    {
        using var aes = Aes.Create();
        aes.Key = key.ToArray();
        aes.DecryptEcb(src, dst, PaddingMode.None);
    }

    private static byte[] BuildSyntheticTicketV2(byte[] encTitleKey, byte masterKeyRev, byte[] rightsId)
    {
        var tik = new byte[0x140 + 0x2C0];
        BinaryPrimitives.WriteUInt32LittleEndian(tik.AsSpan(0, 4), 0x00010004); // RSA-2048 SHA-256 -> 0x140 sig block
        var body = tik.AsSpan(0x140);
        encTitleKey.CopyTo(body.Slice(0x40, 16));
        body[0x140] = 2; // ticket format v2
        body[0x141] = 0; // common AES title key
        body[0x145] = masterKeyRev;
        rightsId.CopyTo(body.Slice(0x160, 16));
        return tik;
    }

    private static byte[] BuildSyntheticNca3(byte[] headerKey, byte[] kak0, byte[] ctrKey, byte[]? rightsId, byte[] exefsPfs, byte[] romfs)
    {
        static int AlignUp(int v, int a) => (v + a - 1) / a * a;

        const int sectorSize = 0x200;
        const int exefsPayloadOff = 0x200;
        const int romfsPayloadOff = 0x200;
        var sec0Plain = new byte[AlignUp(exefsPayloadOff + exefsPfs.Length, sectorSize)];
        exefsPfs.CopyTo(sec0Plain.AsSpan(exefsPayloadOff));
        var sec1Plain = new byte[AlignUp(romfsPayloadOff + romfs.Length, sectorSize)];
        romfs.CopyTo(sec1Plain.AsSpan(romfsPayloadOff));

        var sec0StartSector = 0xC00 / sectorSize; // 6
        var sec0EndSector = sec0StartSector + sec0Plain.Length / sectorSize;
        var sec1StartSector = sec0EndSector;
        var sec1EndSector = sec1StartSector + sec1Plain.Length / sectorSize;

        var totalBytes = sec1EndSector * sectorSize;
        var nca = new byte[totalBytes];
        var hdr = nca.AsSpan(0, 0xC00);
        "NCA3"u8.CopyTo(hdr.Slice(0x200, 4));
        hdr[0x205] = 0; // Program
        hdr[0x206] = 0;
        hdr[0x207] = 0; // KeyArea application
        hdr[0x220] = 0; // KeyGen 0

        if (rightsId is not null)
            rightsId.CopyTo(hdr.Slice(0x230, 16));
        else
            AesEcbEncrypt(kak0, ctrKey, hdr.Slice(0x300 + 2 * 16, 16));

        // FsEntry[0] & FsEntry[1]
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.Slice(0x240, 4), (uint)sec0StartSector);
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.Slice(0x244, 4), (uint)sec0EndSector);
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.Slice(0x250, 4), (uint)sec1StartSector);
        BinaryPrimitives.WriteUInt32LittleEndian(hdr.Slice(0x254, 4), (uint)sec1EndSector);

        // FsHeader[0]: PartitionFS + HierarchicalSha256 + AesCtr
        var fsh0 = hdr.Slice(0x400, 0x200);
        BinaryPrimitives.WriteUInt16LittleEndian(fsh0.Slice(0x00, 2), 2);
        fsh0[0x02] = 1; // PartitionFS
        fsh0[0x03] = 2; // HierarchicalSha256
        fsh0[0x04] = 3; // AesCtr
        BinaryPrimitives.WriteUInt32LittleEndian(fsh0.Slice(0x2C, 4), 2); // 2 layers
        BinaryPrimitives.WriteUInt64LittleEndian(fsh0.Slice(0x40, 8), exefsPayloadOff);
        BinaryPrimitives.WriteUInt64LittleEndian(fsh0.Slice(0x48, 8), (ulong)exefsPfs.Length);
        var ctr0 = RandomNumberGenerator.GetBytes(8);
        ctr0.CopyTo(fsh0.Slice(0x140, 8));

        // FsHeader[1]: RomFS + HierarchicalIntegrity(IVFC) + AesCtr
        var fsh1 = hdr.Slice(0x600, 0x200);
        BinaryPrimitives.WriteUInt16LittleEndian(fsh1.Slice(0x00, 2), 2);
        fsh1[0x02] = 0; // RomFS
        fsh1[0x03] = 3; // HierarchicalIntegrity
        fsh1[0x04] = 3; // AesCtr
        "IVFC"u8.CopyTo(fsh1.Slice(0x08, 4));
        BinaryPrimitives.WriteUInt32LittleEndian(fsh1.Slice(0x14, 4), 7); // MaxLayers = 7 -> level 5 data
        BinaryPrimitives.WriteUInt64LittleEndian(fsh1.Slice(0x18 + 5 * 0x18, 8), romfsPayloadOff);
        BinaryPrimitives.WriteUInt64LittleEndian(fsh1.Slice(0x18 + 5 * 0x18 + 8, 8), (ulong)romfs.Length);
        var ctr1 = RandomNumberGenerator.GetBytes(8);
        ctr1.CopyTo(fsh1.Slice(0x140, 8));

        // Encrypt section payloads in-place using AES-128-CTR and copy into NCA image.
        CryptNcaCtr(sec0Plain, (long)sec0StartSector * sectorSize, ctrKey, ctr0);
        CryptNcaCtr(sec1Plain, (long)sec1StartSector * sectorSize, ctrKey, ctr1);
        sec0Plain.CopyTo(nca.AsSpan(sec0StartSector * sectorSize));
        sec1Plain.CopyTo(nca.AsSpan(sec1StartSector * sectorSize));

        // Encrypt 0xC00 header using Nintendo AES-128-XTS (big-endian sector tweak).
        EncryptNintendoXts(nca.AsSpan(0, 0xC00), headerKey.AsSpan(0, 16), headerKey.AsSpan(16, 16));
        return nca;
    }

    [Fact]
    public void IosIpa_Granny_LoadsMachOAndDecompilesRealMethods()
    {
        var ipa = Target("sample game unity ios.ipa")!;
        using var ws = Il2CppWorkspace.Load(ipa, Sink());
        WorkspaceSetup.Attach(ws);
        var macho = Assert.IsType<MachOBinaryImage>(ws.Binary);
        Assert.Equal(CpuArchitecture.Arm64, macho.Architecture);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete);
        Assert.True(ws.AddressMap!.ResolvedMethodCount > 1000);

        var acs = ws.Model.Assemblies.First(a => a.Name == "Assembly-CSharp");
        var candidates = acs.Namespaces.SelectMany(n => n.Types)
            .Where(t => !t.Raw.IsInterface && !t.Raw.IsEnum && t.GenericParameters.Count == 0 && !t.Name.StartsWith('<'))
            .SelectMany(t => t.Methods.Where(m => !m.IsAbstract && !m.Name.StartsWith('.') && ws.GetMethodRva(m) != 0).Select(m => (t, m)))
            .Take(12);
        var rendered = candidates.Select(p => ws.Render(p.t, p.m, CodeView.CSharp)).ToList();
        Assert.Contains(rendered, cs => cs.Contains('{') && !cs.Contains("throw null;", StringComparison.Ordinal));
    }

    private static void CryptNcaCtr(Span<byte> buf, long sectionOffset, byte[] key, ReadOnlySpan<byte> sectionCtr)
    {
        using var aes = Aes.Create();
        aes.Key = key;
        Span<byte> ctr = stackalloc byte[16];
        Span<byte> keystream = stackalloc byte[16];
        for (var j = 0; j < 8; j++) ctr[j] = sectionCtr[7 - j];
        for (var off = 0; off < buf.Length; off += 16)
        {
            BinaryPrimitives.WriteUInt64BigEndian(ctr.Slice(8, 8), (ulong)((sectionOffset + off) >> 4));
            aes.EncryptEcb(ctr, keystream, PaddingMode.None);
            var n = Math.Min(16, buf.Length - off);
            for (var b = 0; b < n; b++) buf[off + b] ^= keystream[b];
        }
    }

    private static void EncryptNintendoXts(Span<byte> buf, ReadOnlySpan<byte> dataKey, ReadOnlySpan<byte> tweakKey)
    {
        using var aesT = Aes.Create();
        aesT.Key = tweakKey.ToArray();
        using var aesD = Aes.Create();
        aesD.Key = dataKey.ToArray();
        Span<byte> tweakIn = stackalloc byte[16];
        Span<byte> tweak = stackalloc byte[16];
        Span<byte> tmp = stackalloc byte[16];
        for (var secOff = 0; secOff + 0x200 <= buf.Length; secOff += 0x200)
        {
            tweakIn.Clear();
            BinaryPrimitives.WriteUInt64BigEndian(tweakIn.Slice(8, 8), (ulong)(secOff / 0x200));
            aesT.EncryptEcb(tweakIn, tweak, PaddingMode.None);
            for (var b = 0; b < 0x200; b += 16)
            {
                var slice = buf.Slice(secOff + b, 16);
                for (var i = 0; i < 16; i++) slice[i] ^= tweak[i];
                aesD.EncryptEcb(slice, tmp, PaddingMode.None);
                for (var i = 0; i < 16; i++) slice[i] = (byte)(tmp[i] ^ tweak[i]);
                var carry = 0;
                for (var i = 0; i < 16; i++)
                {
                    var next = (tweak[i] >> 7) & 1;
                    tweak[i] = (byte)((tweak[i] << 1) | carry);
                    carry = next;
                }
                if (carry != 0) tweak[0] ^= 0x87;
            }
        }
    }
}
