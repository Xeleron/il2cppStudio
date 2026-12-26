using System.Text.RegularExpressions;
using Il2CppStudio.Core.CodeGen;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

public sealed class Il2CppHeaderGeneratorTests
{
    [Fact]
    public void TopologicalOrder_RespectsInheritanceAndByValueStructs_AndAllowsRecursiveRefs()
    {
        // Reverse declaration order so output order proves topological sorting.
        var input = new HeaderGenerationInput(
            Is64Bit: true,
            MetadataVersion: new MetadataVersion(31),
            HasTypeObjectField: false,
            UnityVersion: "2022.3.62f3",
            Types:
            [
                // Derived class (index 0) depends on Parent (1) and by-value Inner (2)
                new HeaderTypeSpec(0, "Demo.Child", "Demo.Child", false, false, false, false, 1, 0x30, 2, 4, "int32_t",
                [
                    new HeaderFieldSpec("inner", "__VALUETYPE_2__", 0x18, 8, 4, false, ValueTypeDefIndex: 2),
                    new HeaderFieldSpec("next", "__REFTYPE_0__", 0x20, 8, 8, false),
                ]),
                new HeaderTypeSpec(1, "Demo.Parent", "Demo.Parent", false, false, false, false, 3, 0x18, 1, 4, "int32_t",
                [
                    new HeaderFieldSpec("parentVal", "int32_t", 0x10, 4, 4, false),
                ]),
                new HeaderTypeSpec(2, "Demo.Inner", "Demo.Inner", true, false, false, false, -1, 0x18, 0, 4, "int32_t",
                [
                    new HeaderFieldSpec("x", "int32_t", 0x0, 4, 4, false),
                    new HeaderFieldSpec("y", "int32_t", 0x4, 4, 4, false),
                ]),
                new HeaderTypeSpec(3, "Demo.GrandParent", "Demo.GrandParent", false, false, false, false, -1, 0x10, 0, 4, "int32_t", []),
            ]);

        var res = Il2CppHeaderGenerator.Generate(input);
        Assert.Equal(0, res.CyclicBreaks);
        Assert.Equal(4, res.TypeCount);

        var gpPos = res.Content.IndexOf("struct Demo_GrandParent_Fields {", StringComparison.Ordinal);
        var pPos = res.Content.IndexOf("struct Demo_Parent_Fields {", StringComparison.Ordinal);
        var innerPos = res.Content.IndexOf("struct Demo_Inner_Fields {", StringComparison.Ordinal);
        var childPos = res.Content.IndexOf("struct Demo_Child_Fields {", StringComparison.Ordinal);
        Assert.True(gpPos > 0 && pPos > gpPos);
        Assert.True(innerPos > 0 && childPos > innerPos && childPos > pPos);
        Assert.Contains("typedef struct Demo_Child_o Demo_Child_o;", res.Content);
        Assert.Contains("typedef struct Demo_Child_c Demo_Child_c;", res.Content);
        Assert.Contains("typedef struct Demo_Child_array Demo_Child_array;", res.Content);
        Assert.Contains("struct Demo_Child_o* next;", res.Content);
        Assert.Contains("struct Demo_Inner_o inner;", res.Content);
    }

    [Fact]
    public void CyclicValueType_BreaksGracefullyWithoutDroppingTypes()
    {
        var input = new HeaderGenerationInput(
            Is64Bit: true,
            MetadataVersion: new MetadataVersion(29),
            HasTypeObjectField: false,
            UnityVersion: "2021.3",
            Types:
            [
                new HeaderTypeSpec(0, "Bad.A", "Bad.A", true, false, false, false, -1, 0x18, 0, 4, "int32_t",
                    [new HeaderFieldSpec("b", "__VALUETYPE_1__", 0x0, 4, 4, false, ValueTypeDefIndex: 1)]),
                new HeaderTypeSpec(1, "Bad.B", "Bad.B", true, false, false, false, -1, 0x18, 0, 4, "int32_t",
                    [new HeaderFieldSpec("a", "__VALUETYPE_0__", 0x0, 4, 4, false, ValueTypeDefIndex: 0)]),
            ]);

        var res = Il2CppHeaderGenerator.Generate(input);
        Assert.True(res.CyclicBreaks >= 1);
        Assert.Equal(2, res.TypeCount);
        Assert.Contains("uint8_t", res.Content);
    }

    [Fact]
    public void TailPaddingAnd32BitVs64BitLayouts_AreExact()
    {
        // Parent has int64@0x10 (8) + uint8@0x18 (1) -> C struct tail-pads size to 16 (0x10..0x20).
        // Child packs uint8@0x19 inside the parent's tail padding -> must flatten instead of embedding super!
        HeaderGenerationInput MakeInput(bool is64)
        {
            var hdr = is64 ? 16 : 8;
            return new HeaderGenerationInput(
                Is64Bit: is64,
                MetadataVersion: new MetadataVersion(is64 ? 112 : 24),
                HasTypeObjectField: is64,
                UnityVersion: is64 ? "7000.0.0a23" : "2018.4.36f1",
                Types:
                [
                    new HeaderTypeSpec(0, "Layout.Base", "Layout.Base", false, false, false, false, -1, hdr + 16, 0, 4, "int32_t",
                    [
                        new HeaderFieldSpec("a", "int64_t", hdr, 8, is64 ? 8 : 4, false),
                        new HeaderFieldSpec("b", "uint8_t", hdr + 8, 1, 1, false),
                    ]),
                    new HeaderTypeSpec(1, "Layout.Sub", "Layout.Sub", false, false, false, false, 0, hdr + 16, 0, 4, "int32_t",
                    [
                        new HeaderFieldSpec("c", "uint8_t", hdr + 9, 1, 1, false),
                    ]),
                ]);
        }

        var r64 = Il2CppHeaderGenerator.Generate(MakeInput(true)).Content;
        Assert.Contains("PointerSize: 64-bit", r64);
        Assert.Contains("void* typeObject;", r64);
        Assert.DoesNotContain("struct Layout_Base_Fields super;", r64);
        Assert.Contains("uint8_t b; /* 0x18 */", r64);
        Assert.Contains("uint8_t c; /* 0x19 */", r64);

        var r32 = Il2CppHeaderGenerator.Generate(MakeInput(false)).Content;
        Assert.Contains("PointerSize: 32-bit", r32);
        Assert.Contains("typedef __int32 intptr_t;", r32);
        Assert.DoesNotContain("virtualMethodPointer", r32);
        Assert.Contains("uint8_t b; /* 0x10 */", r32);
        Assert.Contains("uint8_t c; /* 0x11 */", r32);
    }

    [Fact]
    public void ExplicitLayoutAndIdentifierSanitization_EmitValidUnionsAndSafeNames()
    {
        var input = new HeaderGenerationInput(
            Is64Bit: true,
            MetadataVersion: new MetadataVersion(31),
            HasTypeObjectField: false,
            UnityVersion: "2022.3",
            Types:
            [
                new HeaderTypeSpec(0, "123.struct", "123.struct", true, false, false, true, -1, 0x18, 0, 4, "int32_t",
                [
                    new HeaderFieldSpec("int", "int32_t", 0x0, 4, 4, false),
                    new HeaderFieldSpec("float", "float", 0x0, 4, 4, false),
                    new HeaderFieldSpec("class", "uint8_t", 0x4, 1, 1, false),
                    new HeaderFieldSpec("class", "uint8_t", 0x5, 1, 1, false),
                ]),
                new HeaderTypeSpec(1, "123.struct", "123.struct (dup)", false, false, false, false, -1, 0x10, 0, 4, "int32_t", []),
            ]);

        var res = Il2CppHeaderGenerator.Generate(input);
        Assert.Contains("struct _123_struct_Fields {", res.Content);
        Assert.Contains("struct _123_struct_1_Fields {", res.Content);
        Assert.Contains("union {", res.Content);
        Assert.Contains("int32_t int_; /* 0x0 */", res.Content);
        Assert.Contains("float float_; /* 0x0 */", res.Content);
        Assert.Contains("uint8_t class_; /* 0x4 */", res.Content);
        Assert.Contains("uint8_t class__0x5; /* 0x5 */", res.Content);
    }

    [Fact]
    public void Generate_SyntheticFixture_IsDeterministicAndStructurallySound()
    {
        using var build = SyntheticWorkspaceFixture.WriteFolder(
            SyntheticWorkspaceFixture.BinaryKind.PeX64, new MetadataVersion(31), extraTypes: 40);
        var sink = new DiagnosticCollector(new Serilog.LoggerConfiguration().CreateLogger());
        using var ws = Il2CppWorkspace.Load(build.Root, sink, new WorkspaceOptions { UseBuildBackup = false });
        WorkspaceSetup.Attach(ws);

        var r1 = Il2CppHeaderGenerator.Generate(ws);
        var r2 = Il2CppHeaderGenerator.Generate(ws);

        Assert.Equal(42, r1.TypeCount);
        Assert.Equal(r1.TypeCount, r2.TypeCount);
        Assert.Equal(r1.StructCount, r2.StructCount);
        Assert.Equal(r1.Content, r2.Content);
        Assert.Contains("Game_Player", r1.Content);
        Assert.Contains("Game_Widget00", r1.Content);
        Assert.Contains("Game_Widget39", r1.Content);

        var defPositions = new Dictionary<string, int>(StringComparer.Ordinal);
        foreach (Match m in Regex.Matches(r1.Content, @"^struct\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{", RegexOptions.Multiline))
            Assert.True(defPositions.TryAdd(m.Groups[1].Value, m.Index), $"Duplicate struct definition: {m.Groups[1].Value}");
        Assert.Equal(226, defPositions.Count);

        // Every by-value embedded metadata struct (not followed by '*') must already be defined earlier in the file.
        foreach (Match m in Regex.Matches(r1.Content, @"^\s+struct\s+([A-Za-z_][A-Za-z0-9_]*_(?:Fields|o|VTable))\s+[A-Za-z_][A-Za-z0-9_]*\s*;", RegexOptions.Multiline))
        {
            var name = m.Groups[1].Value;
            Assert.True(defPositions.TryGetValue(name, out var defPos) && defPos < m.Index,
                $"Unresolved or out-of-order by-value struct reference: {name} at {m.Index}");
        }
    }
}
