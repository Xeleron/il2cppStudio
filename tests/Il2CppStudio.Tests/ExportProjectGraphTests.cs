using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// Per-assembly projects reference sibling exported projects where acyclic, so
/// editors navigate reconstructed source across assemblies; cycles and BCL
/// dependencies keep stub/pristine DLL references. Synthetic names only.
/// </summary>
public sealed class ExportProjectGraphTests
{
    private static ExportProjectGraph.Node Node(string name, bool hasProject = true, bool isBcl = false) =>
        new(name, name, name + ".dll", hasProject, isBcl);

    [Fact]
    public void AcyclicDependency_BecomesProjectReference_AndDropsStub()
    {
        var nodes = new[] { Node("Alpha"), Node("Beta") };
        var deps = new Dictionary<string, IReadOnlyList<string>>
        {
            ["Alpha"] = ["Beta", "mscorlib"],
            ["Beta"] = [],
        };
        var links = ExportProjectGraph.Compute(nodes, deps);

        Assert.Equal(["../Beta/Beta.csproj"], links["Alpha"].ProjectReferencePaths);
        Assert.Contains("Beta.dll", links["Alpha"].StubFileNamesToDrop);
        Assert.Empty(links["Beta"].ProjectReferencePaths);
        // Beta grants Alpha the internal access the publicized stub gave it.
        Assert.Equal(["Alpha"], links["Beta"].InternalsVisibleTo);
    }

    [Fact]
    public void CyclicDependencies_KeepStubReferences()
    {
        var nodes = new[] { Node("Alpha"), Node("Beta"), Node("Gamma") };
        var deps = new Dictionary<string, IReadOnlyList<string>>
        {
            ["Alpha"] = ["Beta"],
            ["Beta"] = ["Alpha", "Gamma"],
            ["Gamma"] = [],
        };
        var links = ExportProjectGraph.Compute(nodes, deps);

        // Alpha <-> Beta is a cycle: neither may project-reference the other.
        Assert.Empty(links["Alpha"].ProjectReferencePaths);
        Assert.Empty(links["Alpha"].StubFileNamesToDrop);
        // Beta -> Gamma leaves the cycle, so it still becomes a project reference.
        Assert.Equal(["../Gamma/Gamma.csproj"], links["Beta"].ProjectReferencePaths);
        Assert.Equal(["Beta"], links["Gamma"].InternalsVisibleTo);
    }

    [Fact]
    public void BclAndUnexportedDependencies_NeverBecomeProjectReferences()
    {
        var nodes = new[] { Node("Alpha"), Node("mscorlib", isBcl: true), Node("Delta", hasProject: false) };
        var deps = new Dictionary<string, IReadOnlyList<string>>
        {
            ["Alpha"] = ["mscorlib", "Delta", "NotExported"],
        };
        var links = ExportProjectGraph.Compute(nodes, deps);

        Assert.Empty(links["Alpha"].ProjectReferencePaths);
        Assert.Empty(links["Alpha"].StubFileNamesToDrop);
    }

    [Fact]
    public void Solution_ListsProjectsDeterministically_WithSanitizedNames()
    {
        var nodes = new[] { Node("Beta"), Node("Alpha"), Node("Delta", hasProject: false), Node("Evil\"Name") };
        var text = ExportProjectGraph.BuildSolutionText(nodes);

        Assert.Contains("Microsoft Visual Studio Solution File", text);
        Assert.Contains("\"Alpha\", \"Alpha\\Alpha.csproj\"", text);
        Assert.Contains("\"Beta\", \"Beta\\Beta.csproj\"", text);
        Assert.DoesNotContain("Delta", text);
        Assert.DoesNotContain("Evil\"Name", text);
        Assert.Equal(text, ExportProjectGraph.BuildSolutionText(nodes));
        Assert.True(text.IndexOf("\"Alpha\"", StringComparison.Ordinal)
            < text.IndexOf("\"Beta\"", StringComparison.Ordinal));
    }

    [Fact]
    public void ProjectFileWriter_EmitsProjectReferenceAndInternalsVisibleTo()
    {
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-projref-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var path = ProjectFileWriter.Write(tmp, "Alpha",
                [Path.Combine(tmp, "_references", "mscorlib.dll")],
                projectReferencePaths: ["../Beta/Beta.csproj"],
                internalsVisibleTo: ["Gamma", "Evil\"\\Name"]);
            var csproj = File.ReadAllText(path);
            Assert.Contains("<ProjectReference Include=\"../Beta/Beta.csproj\">", csproj);
            Assert.Contains("<PrivateAssets>all</PrivateAssets>", csproj);
            Assert.Contains("mscorlib", csproj);

            var shim = File.ReadAllText(Path.Combine(tmp, "Il2CppStudio.Native.cs"));
            Assert.Contains(
                "[assembly: global::System.Runtime.CompilerServices.InternalsVisibleTo(\"Gamma\")]", shim);
            // Assembly attributes must precede namespace declarations (CS1730).
            Assert.True(shim.IndexOf("InternalsVisibleTo", StringComparison.Ordinal)
                < shim.IndexOf("namespace", StringComparison.Ordinal));
            Assert.Contains("InternalsVisibleTo(\"Evil\\\"\\\\Name\")", shim);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }

    [Fact]
    public void ProjectFileWriter_NeverReferencesItsOwnAssembly()
    {
        // The corlib project declaring System.Object by source while also
        // referencing its own same-named DLL defines every predefined type
        // twice. Other references must survive untouched.
        var tmp = Path.Combine(Path.GetTempPath(), $"il2cppstudio-selfref-{Guid.NewGuid():N}");
        Directory.CreateDirectory(tmp);
        try
        {
            var path = ProjectFileWriter.Write(tmp, "mscorlib",
                [Path.Combine(tmp, "_references", "mscorlib.dll"),
                 Path.Combine(tmp, "_references", "System.dll")],
                projectReferencePaths: ["../mscorlib/mscorlib.csproj", "../System/System.csproj"]);
            var csproj = File.ReadAllText(path);
            Assert.DoesNotContain("<Reference Include=\"mscorlib\">", csproj);
            Assert.Contains("<Reference Include=\"System\">", csproj);
            Assert.DoesNotContain("mscorlib.csproj", csproj);
            Assert.Contains("../System/System.csproj", csproj);
        }
        finally
        {
            try { Directory.Delete(tmp, recursive: true); } catch { }
        }
    }
}
