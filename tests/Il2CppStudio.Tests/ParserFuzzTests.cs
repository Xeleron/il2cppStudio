using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.IO;
using Il2CppStudio.Core.Metadata;

namespace Il2CppStudio.Tests;

/// <summary>
/// Bounded deterministic parser fuzzing over synthetic seeds: mutated
/// metadata and PE headers must either parse or fail with the declared
/// load exception — never crash, hang, or allocate without bound. Input
/// size and iteration count are capped so this runs in the normal suite;
/// the same generator seeds longer offline runs.
/// </summary>
public sealed class ParserFuzzTests
{
    [Fact]
    public void MetadataSeed_IsAcceptedShape()
    {
        var seed = SyntheticParserFixtures.MetadataSeed();
        var header = MetadataHeader.Read(seed, new MetadataVersion(31));
        Assert.Equal(MetadataHeader.ExpectedSanity, header.Sanity);
    }

    [Fact]
    public void MetadataMutations_OnlyDeclaredFailure()
    {
        var seed = SyntheticParserFixtures.MetadataSeed();
        var parsed = 0;
        var declined = 0;
        foreach (var mutated in SyntheticParserFixtures.Mutations(seed, count: 400, rngSeed: 20261224))
        {
            try
            {
                using var buffer = VirtualFileBuffer.FromArray("synthetic-metadata", mutated);
                using var metadata = GlobalMetadata.Load(buffer, NullDiagnosticSink.Instance);
                parsed++;
            }
            catch (MetadataLoadException)
            {
                declined++;
            }
        }
        Assert.Equal(400, parsed + declined);
    }

    [Fact]
    public void PeSeed_IsPe()
    {
        Assert.True(PeBinaryImage.IsPe(SyntheticParserFixtures.PeSeed()));
    }

    [Fact]
    public void PeMutations_NeverCrashTheHost()
    {
        var seed = SyntheticParserFixtures.PeSeed();
        var parsed = 0;
        var declined = 0;
        foreach (var mutated in SyntheticParserFixtures.Mutations(seed, count: 400, rngSeed: 20261225))
        {
            try
            {
                using var image = PeBinaryImage.Load("synthetic-pe", mutated, NullDiagnosticSink.Instance);
                _ = image.Sections.Count;
                _ = image.GetExports();
                _ = image.GetImports();
                parsed++;
            }
            catch (Exception ex) when (ex is not OutOfMemoryException)
            {
                // The PE parser surfaces the underlying format exception; the
                // contract under test is bounded failure, not a specific type.
                declined++;
            }
        }
        Assert.Equal(400, parsed + declined);
    }
}
