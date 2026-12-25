using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: generic-spec copy attribution. A copy of a generic
/// instantiation is attributed only when the abstracted fingerprint identifies one method
/// definition and the copy's own instantiation is proven by a single self-rgctx usage;
/// ambiguity in either dimension declines instead of guessing.
/// </summary>
public class GenericSpecCopyTests
{
    private static NativeSymbol Sym(int method, int spec) =>
        new(0x2000, method, spec, $"Widget::Compute{method}", null);

    [Fact]
    public void SingleSelfSpecChoosesThatInstantiation()
    {
        var chosen = GenericSpecCopyMatcher.ChooseSpec(
            [Sym(10, 3), Sym(10, 4)], [Sym(10, 7)]);
        Assert.Equal(7, chosen?.MethodSpecIndex);
        Assert.Equal(10, chosen?.MethodIndex);
    }

    [Fact]
    public void TwoSelfSpecsDecline()
    {
        Assert.Null(GenericSpecCopyMatcher.ChooseSpec(
            [Sym(10, 3)], [Sym(10, 7), Sym(10, 8)]));
    }

    [Fact]
    public void NoSelfSpecWithGenericOriginalsDeclines()
    {
        // The definition is proven but the instantiation is not: attributing the copy to a
        // registered instantiation would fabricate its type arguments.
        Assert.Null(GenericSpecCopyMatcher.ChooseSpec([Sym(10, 3), Sym(10, 4)], []));
    }

    [Fact]
    public void NoSelfSpecWithSingleNonGenericOriginalChoosesIt()
    {
        var chosen = GenericSpecCopyMatcher.ChooseSpec([Sym(10, -1), Sym(10, -1)], []);
        Assert.Equal(-1, chosen?.MethodSpecIndex);
    }

    [Fact]
    public void MixedGenericAndNonGenericOriginalsDeclineWithoutSelfSpec()
    {
        Assert.Null(GenericSpecCopyMatcher.ChooseSpec([Sym(10, -1), Sym(10, 3)], []));
    }

    [Fact]
    public void NonGenericOriginalChoiceIsOrderInvariant()
    {
        var low = new NativeSymbol(0x2000, 10, -1, "Widget::Compute10", null);
        var high = new NativeSymbol(0x3000, 10, -1, "Widget::Compute10", null);
        Assert.Equal(low, GenericSpecCopyMatcher.ChooseSpec([low, high], []));
        Assert.Equal(low, GenericSpecCopyMatcher.ChooseSpec([high, low], []));
    }
}
