using Il2CppStudio.Core.Lifting;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: native-residue producer provenance. The payload text
/// alone does not identify its producer (a global load, an unknown register
/// and a stack argument all template to a bare identifier with a digit), so
/// creation sites tag the generic producer category for the shape counters
/// and the payload class carries no identifier. Generic shapes only.
/// </summary>
public sealed class ProducerProvenanceTests
{
    [Theory]
    [InlineData("global_1A2B3C", "global")]
    [InlineData("*(global_1A2B3C + 0x10)", "deref")]
    [InlineData("stack[0x28]", "stack")]
    [InlineData("stack_arg4", "stack-arg")]
    [InlineData("arg2", "arg")]
    [InlineData("mov eax, ecx", "instruction")]
    [InlineData("r8", "register-like")]
    [InlineData("widget", "bare-id")]
    public void TextClassIsGeneric(string payload, string expected) =>
        Assert.Equal(expected, NativeExpr.TextClass(payload));

    [Fact]
    public void ProducerTagIsCarriedNotEmitted()
    {
        var expr = new NativeExpr("global_1A2B3C", ValueKind.I4) { Producer = "global-read" };
        Assert.Equal("global-read", expr.Producer);
        Assert.Equal("global_1A2B3C", expr.Text);
        Assert.Equal(ValueKind.I4, expr.Kind);
    }
}
