namespace Il2CppStudio.Tests;

/// <summary>
/// Compile-gate availability policy. Locally, a missing SDK compiler skips
/// the reconstructed-C# compile proof; in CI (or when
/// IL2CPPSTUDIO_REQUIRE_SDK_COMPILER=1) it fails loudly instead, so the
/// proof cannot silently disappear.
/// </summary>
internal static class SdkCompilerGate
{
    internal static bool Required =>
        Environment.GetEnvironmentVariable("IL2CPPSTUDIO_REQUIRE_SDK_COMPILER") == "1"
        || Environment.GetEnvironmentVariable("CI") == "true";

    internal static void Unavailable(string? note)
    {
        if (Required)
            Assert.Fail($"SDK compiler required but unavailable: {note}");
        Assert.Skip($"SDK compiler unavailable: {note}");
    }
}
