using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core.Plugins;
using Il2CppStudio.Core.Provenance;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// export surfaces, all synthetic/generic: name sanitisation + name map,
/// validate (syntax/binding separation, strict fallback), evidence cards, controlled
/// controlled writes, checkpoint manifest verification, diff normalization, registries, and
/// the MCP evidence_cards/apply_write tools.
/// </summary>
public sealed class ExportSurfaceTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), $"il2cppstudio-export-surface-{Guid.NewGuid():N}");
        Directory.CreateDirectory(dir);
        return dir;
    }

    // ------------------------------------------------------------------ names

    [Theory]
    [InlineData("Widget", "Widget")]
    [InlineData("class", "@class")]
    [InlineData("9lives", "_9lives")]
    [InlineData("Foo`1", "Foo_1")]
    [InlineData("a-b.c", "a_b_c")]
    [InlineData("", "_")]
    [InlineData("a b", "a_b")]
    [InlineData("<init>", "_init_")]
    public void SanitizeIdentifier_HostileNames(string input, string expected) =>
        Assert.Equal(expected, NameSanitizer.SanitizeIdentifier(input));

    [Fact]
    public void NameMap_CollisionsAreStableRegardlessOfDiscoveryOrder()
    {
        var first = new NameMapBuilder();
        first.Add("Scope", "a-b");
        first.Add("Scope", "a_b");
        first.Add("Scope", "a.b");
        var second = new NameMapBuilder();
        second.Add("Scope", "a.b");
        second.Add("Scope", "a_b");
        second.Add("Scope", "a-b");
        Assert.Equal(
            first.Entries.Select(e => (e.Original, e.Sanitized)),
            second.Entries.Select(e => (e.Original, e.Sanitized)));
        Assert.Equal(3, first.Entries.Select(e => e.Sanitized).Distinct().Count());
    }

    [Fact]
    public void SanitizedHostileNames_CompileWithZeroSyntaxErrors()
    {
        var builder = new NameMapBuilder();
        string[] hostile = ["class", "9lives", "Foo`1", "a-b", "a.b", "", "event", "<init>"];
        foreach (var name in hostile) builder.Add("Ns", name);
        var members = string.Join("\n", hostile.Select((name, i) =>
            $"    public int {builder.Resolve("Ns", name)} {{ get; set; }} // {i}"));
        var source = $"namespace Ns {{\npublic class Holder {{\n{members}\n}}\n}}\n";
        var result = CompileGate.Check(new Dictionary<string, string> { ["Holder.cs"] = source });
        if (!result.CompilerAvailable)
            SdkCompilerGate.Unavailable(result.Note);
        Assert.Equal(0, result.SyntaxErrors);
        Assert.Equal(0, result.BindingErrors);
    }

    // ------------------------------------------------------------------ validate

    [Fact]
    public void Validate_SeparatesSyntaxBindingAndFallback()
    {
        var dir = TempDir();
        try
        {
            File.WriteAllText(Path.Combine(dir, "Good.cs"),
                "namespace Ns { public class Good { public int Value => 1; } }\n");
            File.WriteAllText(Path.Combine(dir, "Binding.cs"),
                "namespace Ns { public class Binding { public MissingType Field; } }\n");
            File.WriteAllText(Path.Combine(dir, "Fallback.cs"),
                "namespace Ns { public class Fallback { public long Run() => NativeIntrinsics.Asm(\"nop\"); " +
                "public object Stub() { throw null; } } }\n");
            var result = CompileGate.ValidateDirectory(dir);
            if (!result.CompilerAvailable)
                SdkCompilerGate.Unavailable(result.Note);
            Assert.Equal(3, result.Files);
            Assert.Equal(0, result.SyntaxErrors);
            Assert.True(result.BindingErrors > 0, "missing type must count as binding, not syntax");
            Assert.Equal(1, result.FallbackMarkers);
            Assert.Equal(1, result.ThrowNullBodies);
            Assert.True(result.Passed);
            Assert.False(result.StrictPassed);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void Validate_SyntaxErrorFailsEvenWithoutStrict()
    {
        var dir = TempDir();
        try
        {
            File.WriteAllText(Path.Combine(dir, "Broken.cs"), "namespace Ns { public class Broken { public int ; } }\n");
            var result = CompileGate.ValidateDirectory(dir);
            if (!result.CompilerAvailable)
                SdkCompilerGate.Unavailable(result.Note);
            Assert.True(result.SyntaxErrors > 0);
            Assert.False(result.Passed);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void Validate_NestedAndFlatNamesDoNotOverwriteEachOther()
    {
        // A nested path and a flat name that flatten to the same staging
        // name must both reach the compiler: the syntax error lives in
        // the nested file, and dropping it would report a false pass.
        var dir = TempDir();
        try
        {
            Directory.CreateDirectory(Path.Combine(dir, "A"));
            File.WriteAllText(Path.Combine(dir, "A", "B.cs"),
                "namespace Ns { public class Nested { public int ; } }\n");
            File.WriteAllText(Path.Combine(dir, "A_B.cs"),
                "namespace Ns { public class Flat { public int Value => 1; } }\n");
            var result = CompileGate.ValidateDirectory(dir);
            if (!result.CompilerAvailable)
                SdkCompilerGate.Unavailable(result.Note);
            Assert.Equal(2, result.Files);
            Assert.True(result.SyntaxErrors > 0, "nested file must reach the compiler");
            Assert.False(result.Passed);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void Check_SameFileNameInDifferentFoldersCompilesBoth()
    {
        var result = CompileGate.Check(new Dictionary<string, string>
        {
            [Path.Combine("x", "Widget.cs")] = "namespace Ns { public class Left { public int Value => 1; } }\n",
            [Path.Combine("y", "Widget.cs")] = "namespace Ns { public class Right { public int Value => 2; } }\n",
        });
        if (!result.CompilerAvailable)
            SdkCompilerGate.Unavailable(result.Note);
        Assert.Equal(0, result.SyntaxErrors);
        Assert.Equal(0, result.BindingErrors);
    }

    [Fact]
    public void Validate_MarkersInCommentsAndStrings_AreNotCounted()
    {
        var dir = TempDir();
        try
        {
            File.WriteAllText(Path.Combine(dir, "Comments.cs"),
                "// NativeIntrinsics.Asm(); throw null;\n" +
                "/* NativeIntrinsics.Stmt(); throw null; */\n" +
                "namespace Ns { public class Strings {\n" +
                "public string A = \"NativeIntrinsics.Asm throw null;\";\n" +
                "public string B = @\"throw null; \"\"NativeIntrinsics.Asm\"\"\";\n" +
                "public char C = '\\'';\n" +
                "public string E = $\"{1} NativeIntrinsics.Asm throw null;\";\n" +
                "public string H = $@\"{1} NativeIntrinsics.Asm throw null;\";\n" +
                "} }\n");
            var result = CompileGate.ValidateDirectory(dir);
            if (!result.CompilerAvailable)
                SdkCompilerGate.Unavailable(result.Note);
            Assert.True(result.Passed, string.Join("\n", result.Diagnostics));
            Assert.Equal(0, result.FallbackMarkers);
            Assert.Equal(0, result.ThrowNullBodies);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    [Fact]
    public void Validate_MarkerInsideInterpolationHole_IsStillCounted()
    {
        var dir = TempDir();
        try
        {
            File.WriteAllText(Path.Combine(dir, "Interp.cs"), """
                namespace Ns { public class Interp {
                    public object M() => $"{NativeIntrinsics.Asm()}";
                    public object N() => $@"{NativeIntrinsics.Asm()}";
                } }
                """);
            var result = CompileGate.ValidateDirectory(dir);
            if (!result.CompilerAvailable)
                SdkCompilerGate.Unavailable(result.Note);
            Assert.Equal(2, result.FallbackMarkers);
            Assert.False(result.StrictPassed);
        }
        finally { Directory.Delete(dir, recursive: true); }
    }

    // ------------------------------------------------------------------ evidence cards

    [Fact]
    public void EvidenceCards_BoundedDeterministicAndResidueOnly()
    {
        var census = SyntheticCorpus.BuildReport();
        var cards = EvidenceCards.FromCensus(census, limit: 2);
        Assert.Equal(2, cards.Count);
        Assert.All(cards, c => Assert.NotEqual("restored", c.Category));
        var again = EvidenceCards.FromCensus(census, limit: 2);
        Assert.Equal(cards.Select(c => c.Id), again.Select(c => c.Id));
        Assert.All(cards, c => Assert.Equal(16, c.Id.Length));
        var markdown = EvidenceCards.ToMarkdown(cards);
        Assert.Contains(cards[0].Id, markdown);
        // Cap is hard even when the caller asks for more.
        Assert.True(EvidenceCards.FromCensus(census, limit: 10_000).Count <= EvidenceCards.MaxCards);
    }

    // ------------------------------------------------------------------ controlled writes

    [Fact]
    public void ControlledWrite_DryRunRefuseOverwriteSnapshotAndContainment()
    {
        var root = TempDir();
        try
        {
            var dry = ControlledWrite.Apply(root, "sub/Widget.cs", "class Widget {}", dryRun: true);
            Assert.True(dry.DryRun);
            Assert.False(File.Exists(Path.Combine(root, "sub", "Widget.cs")));

            var written = ControlledWrite.Apply(root, "sub/Widget.cs", "class Widget {}");
            Assert.True(written.Written);
            Assert.False(written.Existed);

            // Refuse-overwrite by default.
            Assert.Throws<InvalidOperationException>(() =>
                ControlledWrite.Apply(root, "sub/Widget.cs", "class Widget { int X; }"));

            // Explicit overwrite snapshots the previous content first.
            var replaced = ControlledWrite.Apply(root, "sub/Widget.cs", "class Widget { int X; }",
                allowOverwrite: true);
            Assert.NotNull(replaced.SnapshotPath);
            Assert.Equal("class Widget {}", File.ReadAllText(replaced.SnapshotPath!));
            Assert.Equal("class Widget { int X; }",
                File.ReadAllText(Path.Combine(root, "sub", "Widget.cs")));

            // Containment and extension allowlist.
            Assert.Throws<InvalidOperationException>(() =>
                ControlledWrite.Apply(root, "../escape.cs", "class Escape {}"));
            Assert.Throws<InvalidOperationException>(() =>
                ControlledWrite.Apply(root, "evil.exe", "MZ"));
            Assert.Throws<InvalidOperationException>(() =>
                ControlledWrite.Apply(root, "big.cs", new string('x', ControlledWrite.MaxBytes + 1)));
        }
        finally { Directory.Delete(root, recursive: true); }
    }

    // ------------------------------------------------------------------ checkpoint

    [Fact]
    public void Checkpoint_VerifiesTreeHashAndFingerprint()
    {
        var root = TempDir();
        try
        {
            var asmDir = Path.Combine(root, "WidgetAssembly");
            Directory.CreateDirectory(Path.Combine(asmDir, "csharp"));
            File.WriteAllText(Path.Combine(asmDir, "csharp", "Widget.cs"), "class Widget {}");
            var checkpoint = ExportCheckpoint.Load(root);
            Directory.CreateDirectory(checkpoint.CheckpointDir);
            File.WriteAllText(Path.Combine(checkpoint.CheckpointDir, "WidgetAssembly.census.json"), "{}");
            checkpoint.Record("WidgetAssembly", "WidgetAssembly", "fingerprint-1",
                "WidgetAssembly.census.json", types: 1, methodsLifted: 2,
                substituted: false, stubFile: null, cppFile: null);

            var reloaded = ExportCheckpoint.Load(root);
            Assert.True(reloaded.TryGetComplete("WidgetAssembly", "fingerprint-1", out var entry));
            Assert.Equal(1, entry.Files);
            // Wrong fingerprint (different input/options) is never trusted.
            Assert.False(reloaded.TryGetComplete("WidgetAssembly", "fingerprint-2", out _));
            // Tampered tree is never trusted.
            File.WriteAllText(Path.Combine(asmDir, "csharp", "Widget.cs"), "class Widget { int X; }");
            Assert.False(reloaded.TryGetComplete("WidgetAssembly", "fingerprint-1", out _));
        }
        finally { Directory.Delete(root, recursive: true); }
    }

    [Fact]
    public void HashTree_IsOrderIndependentAndContentSensitive()
    {
        var root = TempDir();
        try
        {
            File.WriteAllText(Path.Combine(root, "b.cs"), "class B {}");
            File.WriteAllText(Path.Combine(root, "a.cs"), "class A {}");
            var first = ExportCheckpoint.HashTree(root);
            var second = ExportCheckpoint.HashTree(root);
            Assert.Equal(first, second);
            Assert.Equal(2, first.Files);
            File.WriteAllText(Path.Combine(root, "a.cs"), "class A { int X; }");
            Assert.NotEqual(first.Sha256, ExportCheckpoint.HashTree(root).Sha256);
        }
        finally { Directory.Delete(root, recursive: true); }
    }

    // ------------------------------------------------------------------ diff + registries

    [Fact]
    public void DiffNormalize_StripsAddressCommentsAndNormalizesEndings()
    {
        var source = "namespace Ns\r\n{\r\n\t// Token: 0x06000001 RID: 1 RVA: 0x1234 File Offset: 0x1000\r\n" +
                     "\tpublic class Widget { }   \r\n}\r\n\r\n";
        var normalized = InteropExport.DiffNormalize(source);
        Assert.DoesNotContain("RVA", normalized);
        Assert.DoesNotContain("\r", normalized);
        Assert.EndsWith("}\n", normalized);
        Assert.Equal(normalized, InteropExport.DiffNormalize(normalized));
    }

    [Fact]
    public void Registries_ListDeterministicallyAndRefuseDuplicates()
    {
        var formats = OutputFormatRegistry.BuiltIns();
        Assert.Contains(formats.List(), f => f.Id == "script-json");
        Assert.Contains(formats.List(), f => f.Id == "decls");
        Assert.Throws<InvalidOperationException>(() =>
            formats.Register(new OutputFormat("csharp", "shadow", ".cs")));
        var processors = ProcessorRegistry.BuiltIns();
        Assert.Contains(processors.List(), p => p.Id == "validate");
        Assert.Throws<InvalidOperationException>(() =>
            processors.Register(new Processor("lift", "2-lift", "shadow")));
    }

    // ------------------------------------------------------------------ MCP

    [Fact]
    public void Mcp_ApplyWrite_DryRunByDefaultAndConfined()
    {
        var root = TempDir();
        try
        {
            using var server = new McpServer(allowedRoots: [root]);
            var tools = server.HandleMessage(
                """{"jsonrpc":"2.0","id":1,"method":"tools/list"}""")!;
            Assert.Contains("evidence_cards", tools);
            Assert.Contains("apply_write", tools);

            static string ApplyCall(int id, string rootPath, string relative, string content, bool dryRun) =>
                new System.Text.Json.Nodes.JsonObject
                {
                    ["jsonrpc"] = "2.0",
                    ["id"] = id,
                    ["method"] = "tools/call",
                    ["params"] = new System.Text.Json.Nodes.JsonObject
                    {
                        ["name"] = "apply_write",
                        ["arguments"] = new System.Text.Json.Nodes.JsonObject
                        {
                            ["root"] = rootPath,
                            ["relative_path"] = relative,
                            ["content"] = content,
                            ["dry_run"] = dryRun,
                        },
                    },
                }.ToJsonString();

            var dry = server.HandleMessage(ApplyCall(2, root, "Widget.cs", "class Widget {}", dryRun: true))!;
            Assert.Contains("DryRun", dry);
            Assert.False(File.Exists(Path.Combine(root, "Widget.cs")));

            var escape = server.HandleMessage(
                ApplyCall(3, root, "../escape.cs", "class Escape {}", dryRun: false))!;
            Assert.Contains("outside", escape);
            Assert.False(File.Exists(Path.Combine(Path.GetDirectoryName(root)!, "escape.cs")));
        }
        finally { Directory.Delete(root, recursive: true); }
    }

    [Fact]
    public void CompileGate_LargeSourceSetExceedingCommandLineLimit_UsesResponseFile()
    {
        var sources = new Dictionary<string, string>(StringComparer.Ordinal);
        var padding = new string('a', 60);
        var totalNameChars = 0;
        for (var i = 0; i < 550; i++)
        {
            var fileName = i == 0
                ? $"With Space 000_{padding}.cs"
                : $"Synthetic_{i:D4}_{padding}.cs";
            totalNameChars += fileName.Length + 1;
            sources[fileName] = $"namespace SyntheticLarge {{ public sealed class C{i:D4} {{}} }}\n";
        }
        Assert.True(totalNameChars > 32_767, $"expected combined filenames > 32,767 chars, got {totalNameChars}");

        var result = CompileGate.Check(sources);
        if (!result.CompilerAvailable)
            SdkCompilerGate.Unavailable(result.Note);
        Assert.Equal(0, result.SyntaxErrors);
        Assert.Equal(0, result.BindingErrors);
        Assert.True(result.Passed);
    }

    [Fact]
    public void CompileGate_AllowsRefStructConstraint_CompilesWithZeroErrors()
    {
        const string source = """
            namespace Il2CppStudio.Native
            {
                internal static class NativeIntrinsics
                {
                    public static T Reinterpret<T>(object value) where T : allows ref struct => throw new System.NotSupportedException("reinterpret");
                    public static ref T AsRef<T>(object value) where T : allows ref struct => throw new System.NotSupportedException("reinterpret");
                }
            }
            """;
        var result = CompileGate.Check(new Dictionary<string, string> { ["Native.cs"] = source });
        if (!result.CompilerAvailable)
            SdkCompilerGate.Unavailable(result.Note);
        Assert.Equal(0, result.SyntaxErrors);
        Assert.Equal(0, result.BindingErrors);
        Assert.True(result.Passed);
    }
}
