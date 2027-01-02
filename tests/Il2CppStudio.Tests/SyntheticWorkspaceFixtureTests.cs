using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// The synthetic build generator itself: every binary kind and metadata
/// version it claims to produce must load with a complete registration and
/// exact method addresses, so converted fixture-gated tests rest on it.
/// </summary>
public sealed class SyntheticWorkspaceFixtureTests
{
    private static DiagnosticCollector Sink() => new(new Serilog.LoggerConfiguration().CreateLogger());

    [Theory]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX86, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfX64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm32, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.MachOArm64, 31)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 24)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 27)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.PeX64, 29)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm32, 16)]
    [InlineData(SyntheticWorkspaceFixture.BinaryKind.ElfArm64, 23)]
    public void SyntheticBuild_LoadsWithCompleteRegistrationAndExactAddresses(
        SyntheticWorkspaceFixture.BinaryKind kind, int major)
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(kind, new MetadataVersion(major));
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(build.Root, sink,
            new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        Assert.Equal(major, ws.Metadata.Version.Major);
        Assert.Equal(SyntheticWorkspaceFixture.Architecture(kind), ws.Binary!.Architecture);
        Assert.Equal(SyntheticWorkspaceFixture.Is64Bit(kind), ws.Binary.Is64Bit);
        Assert.NotNull(ws.Registration);
        Assert.True(ws.Registration!.IsComplete,
            string.Join(" | ", sink.Query(DiagnosticSeverity.Warning).Select(e => e.Message)));
        Assert.Equal(5, ws.Registration.TypeCount);
        Assert.Equal(0x10, ws.Registration.GetFieldOffset(0, 0));
        Assert.Equal(0x18, ws.Registration.GetFieldOffset(0, 1));
        Assert.Equal(0x20, ws.Registration.GetInstanceSize(0));

        var player = Assert.Single(ws.FindTypes("Game.Player"));
        Assert.Equal(["Run", "CallRun"], player.Methods.Select(m => m.Name));
        Assert.Equal(
            [(ulong)SyntheticWorkspaceFixture.RunRva, (ulong)SyntheticWorkspaceFixture.CallRunRva],
            player.Methods.Select(ws.GetMethodRva));
        Assert.Empty(sink.Query(DiagnosticSeverity.Error));
    }

    [Fact]
    public void SyntheticBuild_RendersAndDisassemblesExactGoldens()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31));
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(build.Root, sink,
            new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var player = Assert.Single(ws.FindTypes("Game.Player"));
        var cs = ws.Render(player, null, CodeView.CSharp).Replace("\r\n", "\n");
        Assert.Equal(
            "// Assembly-CSharp.dll — reconstructed from IL2CPP metadata + lifted native code\n" +
            "namespace Game\n{\n" +
            "\tpublic class Player // Token: 0x02000001 RID: 1\n\t{\n" +
            "\t\tprivate int hp; // Token: 0x04000001 RID: 1 Offset: 0x10\n\n" +
            "\t\tprivate int lane; // Token: 0x04000002 RID: 2 Offset: 0x18\n\n" +
            "\t\tpublic string Run(int x) // Token: 0x06000001 RID: 1 RVA: 0x00001040 File Offset: 0x00001040\n" +
            "\t\t{\n\t\t\tlane = hp;\n\t\t\treturn \"synthetic_literal\";\n\t\t}\n\n" +
            "\t\tpublic void CallRun() // Token: 0x06000002 RID: 2 RVA: 0x00001080 File Offset: 0x00001080\n" +
            "\t\t{\n\t\t\tRun(7);\n\t\t}\n\t}\n}\n",
            cs);
        Assert.DoesNotContain("NativeIntrinsics", cs);

        var asmLines = (ws.DisassembleMethod(player.Methods[1]) ?? "")
            .Replace("\r\n", "\n").Split('\n').Take(3).Select(l => l.TrimEnd());
        Assert.Equal(
            ["00001080  BA07000000              mov       edx, 7",
             "00001085  4531C0                  xor       r8d, r8d",
             "00001088  E8B3FFFFFF              call      Game.Player::Run"],
            asmLines);
    }

    [Fact]
    public void UnresolvedRegisterTailBranchStaysVisibleAsNativeResidue()
    {
        // jmp rax with no delegate/RGCTX/PInvoke proof: the transfer must
        // not vanish from the body (a declined tail invoke otherwise
        // leaves only its guard load behind).
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31));
        var bytes = File.ReadAllBytes(build.BinaryPath);
        bytes[SyntheticWorkspaceFixture.RunRva] = 0xFF;     // jmp rax
        bytes[SyntheticWorkspaceFixture.RunRva + 1] = 0xE0;
        bytes[SyntheticWorkspaceFixture.RunRva + 2] = 0xC3; // ret (unreached)
        File.WriteAllBytes(build.BinaryPath, bytes);
        var sink = Sink();
        using var ws = Il2CppWorkspace.Load(build.Root, sink,
            new WorkspaceOptions { UseBuildBackup = false, SubstituteBcl = true });
        WorkspaceSetup.Attach(ws);

        var player = Assert.Single(ws.FindTypes("Game.Player"));
        var cs = ws.Render(player, player.Methods[0], CodeView.CSharp);
        Assert.True(cs.Contains("CallNative", StringComparison.Ordinal), cs);
        Assert.True(cs.Contains("indirect-tail@", StringComparison.Ordinal), cs);
    }
}
