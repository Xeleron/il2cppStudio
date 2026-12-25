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
public sealed class SecuritySecretTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), "synthetic-sec-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(dir);
        return dir;
    }

    // ---- (e) secrets ----

    [Fact]
    public void Secret_HexKeyParseErrors_DoNotEchoTheKey()
    {
        const string syntheticSecret = "SYNTHETICSECRETZZ";
        Assert.False(MetadataDecryptor.TryParseHexKey(syntheticSecret, out _, out var error));
        Assert.DoesNotContain(syntheticSecret, error);
        Assert.False(MetadataDecryptor.TryParseHexKey("ABC", out _, out var error2));
        Assert.DoesNotContain("ABC", error2);
    }

    [Fact]
    public void Secret_WrongExplicitKeyDiagnostics_DoNotEchoTheKey()
    {
        var sink = new DiagnosticCollector();
        var raw = new byte[256];
        var key = new byte[] { 0xDE, 0xAD, 0xBE, 0xEF, 0x42 };
        Assert.Throws<MetadataLoadException>(() =>
            MetadataDecryptor.TryRecover(raw, key, sink, "synthetic.dat"));
        foreach (var diagnostic in sink.Snapshot())
            Assert.DoesNotContain("DEADBEEF42", diagnostic.Message);
    }

    [Fact]
    public void Secret_UserSettings_DoNotPersistXorKey()
    {
        var settings = new UserSettings { SwitchKeysetPath = "/synthetic/keys", MetadataXorKey = "SYNTHETICSECRET" };
        var json = System.Text.Json.JsonSerializer.Serialize(settings);
        Assert.DoesNotContain("SYNTHETICSECRET", json);
        Assert.DoesNotContain("MetadataXorKey", json);
    }

    [Fact]
    public void Secret_SwitchKeySet_ExplicitMissingPath_DoesNotFallBack()
    {
        var missing = Path.Combine(Path.GetTempPath(), "synthetic-missing-" + Guid.NewGuid().ToString("N"), "prod.keys");
        Assert.Null(SwitchKeySet.ResolveDefaultPath(missing));
    }

    [Fact]
    public void Secret_SwitchKeySet_ReturnedKeysAreCopiesAndDisposeZeroizes()
    {
        var dir = TempDir();
        try
        {
            var path = Path.Combine(dir, "prod.keys");
            File.WriteAllText(path, "header_key = " + string.Concat(Enumerable.Repeat("ab", 32)) + "\n" +
                                    "titlekek_00 = " + string.Concat(Enumerable.Repeat("cd", 16)) + "\n");
            var set = SwitchKeySet.LoadFromFile(path);
            Assert.True(set.HasHeaderKey);
            var copy = set.HeaderKey.ToArray();
            copy[0] = 0xFF;
            Assert.Equal(0xAB, set.HeaderKey[0]);
            set.Dispose();
            Assert.False(set.HasHeaderKey);
        }
        finally { Directory.Delete(dir, true); }
    }

    // ---- (f) key-material temp copies ----

    [Fact]
    public void PickedTempCopy_IsDeletedWithItsDirectory_AndOnlyWhenPicked()
    {
        var root = TempDir();
        try
        {
            var pickedDir = Path.Combine(root, "Il2CppStudio", "picked", Guid.NewGuid().ToString("N"));
            Directory.CreateDirectory(pickedDir);
            var copy = Path.Combine(pickedDir, "prod.keys");
            File.WriteAllText(copy, "synthetic");
            Assert.True(PickedTempFile.TryDeletePickedCopy(copy));
            Assert.False(Directory.Exists(pickedDir));

            var ordinary = Path.Combine(root, "prod.keys");
            File.WriteAllText(ordinary, "synthetic");
            Assert.False(PickedTempFile.TryDeletePickedCopy(ordinary));
            Assert.True(File.Exists(ordinary));
        }
        finally { Directory.Delete(root, true); }
    }


}
