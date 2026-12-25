using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Export determinism: written PE images, scrubbed C# and the error log are
/// byte-identical across runs, and the fingerprint hash prefilter never
/// separates bodies the full fingerprint would match.
/// </summary>
public sealed class ExportDeterminismTests
{
    private static byte[] BuildModule()
    {
        var module = new ModuleDefinition("Synthetic.dll");
        var assembly = new AssemblyDefinition("Synthetic", new Version(1, 0, 0, 0));
        assembly.Modules.Add(module);
        var type = new TypeDefinition("Synthetic", "Widget",
            TypeAttributes.NotPublic | TypeAttributes.Sealed)
        {
            BaseType = module.CorLibTypeFactory.Object.ToTypeDefOrRef(),
        };
        module.TopLevelTypes.Add(type);
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }

    [Fact]
    public void PublicizedReferenceIsByteIdenticalAcrossWrites()
    {
        var bytes = BuildModule();
        var first = ReferencePublicizer.Publicize(bytes);
        var second = ReferencePublicizer.Publicize(bytes);
        Assert.Equal(first, second);
        // The module identity is content-derived, not a fresh random GUID.
        Assert.Equal(
            ModuleDefinition.FromBytes(first).Mvid,
            ModuleDefinition.FromBytes(second).Mvid);
        Assert.NotEqual(Guid.Empty, ModuleDefinition.FromBytes(first).Mvid);
    }

    [Theory]
    [InlineData("class A { }\n", "class A { }\n")]
    [InlineData("// Token: 0x06000001 RID: 1 RVA: 0x1000\nvoid M() {\n//IL_0001: Expected I, but got I8\n}\n",
        "// Token: 0x06000001 RID: 1 RVA: 0x1000\nvoid M() {\n}\n\n")]
    [InlineData("void M() { /*Error near IL_0002*/ }\n", "void M() {  }\n\n")]
    [InlineData("void M() {\r\n}\r\n", "void M() {\r\n}\r\n")]
    public void ScrubPreservesUntouchedLinesAndRemovesDiagnostics(string code, string expected)
    {
        var log = new DecompilationErrorLog();
        Assert.Equal(expected, OutputScrubber.Scrub(code, "Synthetic.dll", log));
    }

    [Fact]
    public void ErrorLogFormatIsTimestampFreeAndOrderStable()
    {
        var entries = new[]
        {
            new DecompilationErrorLog.Entry(DateTimeOffset.UnixEpoch.AddDays(2), "KindB", "Member", "0x2", "second", null),
            new DecompilationErrorLog.Entry(DateTimeOffset.UnixEpoch, "KindA", "Member", "0x1", "first", null),
        };
        var forward = DecompilationErrorLog.Format("Synthetic.dll", entries);
        var reversed = DecompilationErrorLog.Format("Synthetic.dll", entries.Reverse().ToArray());
        Assert.Equal(forward, reversed);
        Assert.DoesNotContain("generated", forward);
    }

    [Fact]
    public void FingerprintHashAgreesWithFingerprintEquality()
    {
        static List<Instruction> Decode(byte[] code, ulong ip)
        {
            var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), ip);
            var list = new List<Instruction>();
            while (decoder.IP < ip + (ulong)code.Length)
            {
                decoder.Decode(out var ins);
                list.Add(ins);
            }
            return list;
        }

        // Guard-flag compare at different private flags: equal print, equal hash.
        var a = Decode([0x80, 0x3D, 0x00, 0x01, 0x00, 0x00, 0x00, 0xC3], 0x180001000UL);
        var b = Decode([0x80, 0x3D, 0x00, 0x02, 0x00, 0x00, 0x00, 0xC3], 0x180001000UL);
        Assert.Equal(FunctionFingerprint.Compute(a, 0x180001000UL, 0x180001008UL),
                     FunctionFingerprint.Compute(b, 0x180001000UL, 0x180001008UL));
        Assert.Equal(FunctionFingerprint.ComputeHash(a, 0x180001000UL, 0x180001008UL),
                     FunctionFingerprint.ComputeHash(b, 0x180001000UL, 0x180001008UL));

        // Register byte store to different globals: different print and hash.
        var c = Decode([0x88, 0x05, 0x00, 0x01, 0x00, 0x00, 0xC3], 0x180001000UL);
        var d = Decode([0x88, 0x05, 0x00, 0x02, 0x00, 0x00, 0xC3], 0x180001000UL);
        Assert.NotEqual(FunctionFingerprint.ComputeHash(c, 0x180001000UL, 0x180001007UL),
                        FunctionFingerprint.ComputeHash(d, 0x180001000UL, 0x180001007UL));
    }
}
