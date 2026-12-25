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
public sealed class SecurityCacheTests
{
    private static string TempDir()
    {
        var dir = Path.Combine(Path.GetTempPath(), "synthetic-sec-" + Guid.NewGuid().ToString("N"));
        Directory.CreateDirectory(dir);
        return dir;
    }

    // ---- (d) trusted caches ----

    [Fact]
    public void SecureCache_KeyDependsOnFullContent_NotNameLengthMtime()
    {
        var dir = TempDir();
        try
        {
            var file = Path.Combine(dir, "synthetic.bin");
            var bytes = new byte[4096];
            File.WriteAllBytes(file, bytes);
            var stamp = File.GetLastWriteTimeUtc(file);
            var key1 = SecureCache.ContentKey([file], "v1");
            bytes[2048] = 0xFF; // middle change: same name, length and mtime
            File.WriteAllBytes(file, bytes);
            File.SetLastWriteTimeUtc(file, stamp);
            Assert.NotEqual(key1, SecureCache.ContentKey([file], "v1"));
        }
        finally { Directory.Delete(dir, true); }
    }

    [Fact]
    public void SecureCache_PreplantedUnverifiedDirectory_IsNotTrusted()
    {
        var root = TempDir();
        var src = TempDir();
        try
        {
            var file = Path.Combine(src, "synthetic.bin");
            File.WriteAllBytes(file, [1, 2, 3, 4]);
            var key = SecureCache.ContentKey([file], "v1");
            var expected = Path.Combine(root, "kind", key);
            Directory.CreateDirectory(expected);
            File.WriteAllText(Path.Combine(expected, ".complete"), "planted");
            File.WriteAllText(Path.Combine(expected, "global-metadata.dat"), "planted");

            var (dir, verifiedHit) = SecureCache.Prepare(root, "kind", key);
            Assert.False(verifiedHit);
            Assert.NotEqual(expected, dir);
            Assert.False(File.Exists(Path.Combine(dir, "global-metadata.dat")));

            // Publishing our own extraction makes the next prepare a verified hit.
            File.WriteAllText(Path.Combine(dir, "global-metadata.dat"), "ours");
            var published = SecureCache.Publish(dir, key);
            Assert.Equal(expected, published);
            Assert.Equal("ours", File.ReadAllText(Path.Combine(published, "global-metadata.dat")));
            var (dir2, hit2) = SecureCache.Prepare(root, "kind", key);
            Assert.True(hit2);
            Assert.Equal(published, dir2);
        }
        finally { Directory.Delete(root, true); Directory.Delete(src, true); }
    }

    [Fact]
    public void SecureCache_SymlinkedCacheDirectory_IsNotTrusted()
    {
        if (OperatingSystem.IsWindows()) return;
        var root = TempDir();
        var elsewhere = TempDir();
        try
        {
            Directory.CreateDirectory(Path.Combine(root, "kind"));
            Directory.CreateSymbolicLink(Path.Combine(root, "kind", "abc123"), elsewhere);
            var (dir, hit) = SecureCache.Prepare(root, "kind", "abc123");
            Assert.False(hit);
            Assert.NotEqual(Path.Combine(root, "kind", "abc123"), dir);
        }
        finally { Directory.Delete(root, true); Directory.Delete(elsewhere, true); }
    }


}
