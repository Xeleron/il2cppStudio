using AsmArm64;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Arm32;
using Il2CppStudio.Core.Lifting.Arm64;

namespace Il2CppStudio.Tests;

public class ArmConditionTests
{
    private static readonly Expr Left = new ConstExpr(3, ValueKind.I4);
    private static readonly Expr Right = new ConstExpr(5, ValueKind.I4);

    [Theory]
    [InlineData(Arm64ConditionalKind.VS)]
    [InlineData(Arm64ConditionalKind.VC)]
    [InlineData(Arm64ConditionalKind.MI)]
    [InlineData(Arm64ConditionalKind.PL)]
    public void Arm64CompareOverflowAndSignConditionsAreResidue(Arm64ConditionalKind cond)
    {
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64CompareSignedOrderIsExact()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Compare, Left, Right, Arm64ConditionalKind.LT));

        Assert.Equal(Condition.Lt, expr.Condition);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.VS)]
    [InlineData(Arm64ConditionalKind.VC)]
    [InlineData(Arm64ConditionalKind.HS)]
    [InlineData(Arm64ConditionalKind.LT)]
    [InlineData(Arm64ConditionalKind.GE)]
    public void Arm64ArithmeticResultCarryOverflowConditionsAreResidue(Arm64ConditionalKind cond)
    {
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultSignZero, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64ArithmeticResultSignIsExact()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultSignZero, Left, Right, Arm64ConditionalKind.MI));

        Assert.Equal(Condition.Lt, expr.Condition);
    }

    [Theory]
    [InlineData(Arm64ConditionalKind.VS, 0)]
    [InlineData(Arm64ConditionalKind.VC, 1)]
    [InlineData(Arm64ConditionalKind.HS, 0)]
    [InlineData(Arm64ConditionalKind.LO, 1)]
    public void Arm64LogicalResultClearsCarryAndOverflow(Arm64ConditionalKind cond, long expected)
    {
        var expr = Assert.IsType<ConstExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.ResultLogical, Left, Right, cond));

        Assert.Equal(expected, expr.Value);
    }

    [Fact]
    public void Arm64UnknownFlagsAreResidueNotUnconditional()
    {
        var expr = Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.Unknown, null, null, Arm64ConditionalKind.EQ);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm64FloatOverflowConditionIsUnordered()
    {
        var expr = Assert.IsType<CompareExpr>(Arm64BlockTranslator.Arm64Condition(
            Arm64BlockTranslator.FlagKind.FloatCompare,
            new FloatExpr(1.5, true), new FloatExpr(2.5, true), Arm64ConditionalKind.VS));

        Assert.Equal(Condition.Unordered, expr.Condition);
    }

    [Theory]
    [InlineData("vs")]
    [InlineData("vc")]
    [InlineData("mi")]
    [InlineData("pl")]
    public void Arm32CompareOverflowAndSignConditionsAreResidue(string cond)
    {
        var expr = Arm32Lifter.Arm32Condition(Arm32Lifter.Arm32FlagKind.Compare, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm32CompareSignedOrderIsExact()
    {
        var expr = Assert.IsType<CompareExpr>(Arm32Lifter.Arm32Condition(
            Arm32Lifter.Arm32FlagKind.Compare, Left, Right, "lt"));

        Assert.Equal(Condition.Lt, expr.Condition);
    }

    [Theory]
    [InlineData("vs")]
    [InlineData("vc")]
    [InlineData("hs")]
    [InlineData("lt")]
    [InlineData("ge")]
    public void Arm32ResultCarryOverflowConditionsAreResidue(string cond)
    {
        var expr = Arm32Lifter.Arm32Condition(Arm32Lifter.Arm32FlagKind.ResultSignZero, Left, Right, cond);

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm32UnknownFlagsAreResidueNotNotEqual()
    {
        var expr = Arm32Lifter.Arm32Condition(Arm32Lifter.Arm32FlagKind.Unknown, null, null, "ne");

        Assert.IsType<NativeExpr>(expr);
    }

    [Fact]
    public void Arm32FloatOverflowConditionIsUnordered()
    {
        var expr = Assert.IsType<CompareExpr>(Arm32Lifter.Arm32Condition(
            Arm32Lifter.Arm32FlagKind.FloatCompare,
            new FloatExpr(1.5, true), new FloatExpr(2.5, true), "vs"));

        Assert.Equal(Condition.Unordered, expr.Condition);
    }
}
