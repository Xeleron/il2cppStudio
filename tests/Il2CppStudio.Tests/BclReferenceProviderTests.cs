using Il2CppStudio.Core;
using Il2CppStudio.Core.Decompilation;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Tests;

/// <summary>
/// Exact per-version BCL cache: a closest-editor fallback class library can rename private
/// fields/layouts, so a user-supplied exact-version directory must win and a fallback must warn.
/// </summary>
[Collection(EnvironmentSwitchCollection.Name)]
public sealed class BclReferenceProviderTests
{
    [Fact]
    public void ExactVersionCacheWinsAndFallbackWarns()
    {
        var root = Directory.CreateTempSubdirectory("bcl-cache-").FullName;
        var previous = Environment.GetEnvironmentVariable(EnvSwitches.BclCacheRoot);
        try
        {
            var exactDir = Path.Combine(root, "2020.3.36f1", "libraries");
            Directory.CreateDirectory(exactDir);
            File.WriteAllBytes(Path.Combine(exactDir, "mscorlib.dll"), [0x4d, 0x5a]);
            Environment.SetEnvironmentVariable(EnvSwitches.BclCacheRoot, root);

            var sink = new DiagnosticCollector();
            var provider = new BclReferenceProvider(null, "2020.3.36f1", null, sink);

            Assert.Equal(exactDir, provider.SearchDirectories[0]);
            Assert.DoesNotContain(sink.Snapshot(), d => d.Code == DiagnosticCodes.BclVersionFallback);

            // No exact cache for this version: whatever directory wins, it is not exact,
            // so the fallback warning must fire (or no BCL is found at all).
            var fallbackSink = new DiagnosticCollector();
            var fallback = new BclReferenceProvider(null, "2019.1.0f1", null, fallbackSink);
            if (fallback.SearchDirectories.Count > 0)
                Assert.Contains(fallbackSink.Snapshot(), d => d.Code == DiagnosticCodes.BclVersionFallback);
        }
        finally
        {
            Environment.SetEnvironmentVariable(EnvSwitches.BclCacheRoot, previous);
            Directory.Delete(root, recursive: true);
        }
    }
}
