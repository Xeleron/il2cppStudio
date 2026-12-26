using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Inline exact class-descriptor equality is an <c>isinst</c> only for a
/// sealed target; every other target shape must decline so the compare
/// stays visible instead of widening to a derived-instance test.
/// </summary>
public sealed class ExactKlassCastTests
{
    private const uint Public = 0x1;
    private const uint Abstract = 0x80;
    private const uint Sealed = 0x100;
    private const uint Interface = 0x20;

    [Theory]
    [InlineData(Public | Sealed, false, true)]
    [InlineData(Public, false, false)]
    [InlineData(Public | Abstract | Sealed, false, false)]
    [InlineData(Public | Abstract, false, false)]
    [InlineData(Public | Interface | Abstract, true, false)]
    [InlineData(Public | Interface | Sealed, true, false)]
    public void ExactKlassCastTarget_RequiresSealedNonAbstractClass(uint flags, bool isInterface, bool expected) =>
        Assert.Equal(expected, MemoryResolver.IsExactKlassCastTarget(flags, isInterface));
}
