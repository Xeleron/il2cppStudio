using System.IO.Compression;
using System.Text;
using System.Text.Json.Nodes;
using System.Xml.Linq;
using Il2CppStudio.Cli.Mcp;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Workspace;
using Il2CppStudio.Gui.Services;

namespace Il2CppStudio.Tests;

/// <summary>Hostile-input regression tests using only synthetic names and fixtures.</summary>
public sealed class SecurityProjectPathTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), "synthetic-sec-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(dir);
        return dir;
    }

    // ---- (a) MSBuild injection ----

    [Fact]
    public void ProjectFile_HostileAssemblyName_CannotInjectMsBuildTarget()
    {
        var dir = TempDir();
        try
        {
            var hostile = "x</AssemblyName></PropertyGroup><Target Name=\"Build\" BeforeTargets=\"CoreCompile\">" +
                          "<Exec Command=\"echo pwned\"/></Target><PropertyGroup><AssemblyName>y";
            var path = ProjectFileWriter.Write(dir, hostile,
                [Path.Combine(dir, "a&b\"<c>.dll"), "C:\\refs\\$(Evil);x.dll"]);
            Assert.Equal(dir, Path.GetDirectoryName(path));
            var doc = XDocument.Load(path);
            Assert.Empty(doc.Descendants("Target"));
            Assert.Empty(doc.Descendants("Exec"));
            var asmName = doc.Descendants("AssemblyName").Single().Value;
            Assert.DoesNotContain("$(", asmName);
            foreach (var hint in doc.Descendants("HintPath"))
                Assert.DoesNotContain("$(", hint.Value);
            foreach (var reference in doc.Descendants("Reference"))
                Assert.DoesNotContain("$(", reference.Attribute("Include")!.Value);
        }
        finally { Directory.Delete(dir, true); }
    }

    [Fact]
    public void ProjectFile_ControlCharacters_AreRejectedFromXmlValues()
    {
        var dir = TempDir();
        try
        {
            var path = ProjectFileWriter.Write(dir, "Synthetic\u0001\u0002Name",
                [Path.Combine(dir, "Ref\u0007.dll")]);
            var text = File.ReadAllText(path);
            Assert.DoesNotContain('\u0001', text);
            Assert.DoesNotContain('\u0007', text);
            _ = XDocument.Load(path); // must be well-formed
        }
        finally { Directory.Delete(dir, true); }
    }

    // ---- (b) metadata names as paths ----

    [Theory]
    [InlineData("../../evil.dll")]
    [InlineData("..\\..\\evil.dll")]
    [InlineData("/etc/evil.dll")]
    [InlineData("C:\\evil.dll")]
    [InlineData("CON.dll")]
    [InlineData("nul")]
    [InlineData("a/b/c.dll")]
    [InlineData("name\u0000.dll")]
    [InlineData("trailing. .dll ")]
    [InlineData("")]
    [InlineData("...")]
    public void SafePath_HostileNames_StayInsideRoot(string hostile)
    {
        var root = TempDir();
        try
        {
            var path = SafePath.ContainedPath(root, hostile);
            Assert.True(SafePath.IsUnderRoot(root, path), path);
            Assert.Equal(Path.GetFullPath(root), Path.GetDirectoryName(path));
            var segment = Path.GetFileName(path);
            Assert.DoesNotContain('/', segment);
            Assert.DoesNotContain('\\', segment);
            Assert.DoesNotContain('\0', segment);
        }
        finally { Directory.Delete(root, true); }
    }

    [Fact]
    public void SafePath_Collisions_AreDeterministicAndCaseInsensitive()
    {
        var used = new HashSet<string>(StringComparer.OrdinalIgnoreCase);
        Assert.Equal("Synthetic.dll", SafePath.UniqueSegment("Synthetic.dll", used));
        Assert.Equal("synthetic_2.DLL", SafePath.UniqueSegment("synthetic.DLL", used));
        Assert.Equal("Synthetic_3.dll", SafePath.UniqueSegment("Synthetic.dll", used));
        // Sanitization collisions (invalid chars) also disambiguate.
        Assert.Equal("a_b.dll", SafePath.UniqueSegment("a:b.dll", used));
        Assert.Equal("a_b_2.dll", SafePath.UniqueSegment("a*b.dll", used));
    }

    [Fact]
    public void SafePath_LongNames_TruncateDeterministicallyWithHashSuffix()
    {
        var a = SafePath.SanitizeSegment(new string('a', 300) + "1.dll");
        var b = SafePath.SanitizeSegment(new string('a', 300) + "2.dll");
        Assert.True(a.Length <= 160, a);
        Assert.NotEqual(a, b);
        Assert.Equal(a, SafePath.SanitizeSegment(new string('a', 300) + "1.dll"));
    }

    [Fact]
    public void ErrorLog_HostileAssemblyName_WritesInsideDirectory()
    {
        var dir = TempDir();
        try
        {
            var log = new DecompilationErrorLog();
            log.Add("../../evil", "Kind", "Member", null, "message");
            log.Add("..\\..\\evil", "Kind", "Member", null, "message");
            var written = log.WriteAll(dir);
            Assert.Equal(2, written.Count);
            foreach (var path in written)
                Assert.Equal(Path.GetFullPath(dir), Path.GetDirectoryName(path));
        }
        finally { Directory.Delete(dir, true); }
    }


}
