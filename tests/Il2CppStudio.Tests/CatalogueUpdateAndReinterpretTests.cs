using Iced.Intel;
using ICSharpCode.Decompiler.CSharp.OutputVisitor;
using ICSharpCode.Decompiler.CSharp.Syntax;
using Il2CppStudio.Core.Decompilation.Transforms;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Workspace;

namespace Il2CppStudio.Tests;

/// <summary>
/// CLI-command catalogue / update-check logic, identity-reinterpret
/// elimination, and exact-shape tests for the boundary cases
/// (boundary/negation/signedness flips must change an asserted output).
/// All fixtures are synthetic.
/// </summary>
public sealed class CatalogueUpdateAndReinterpretTests
{
    // ------------------------------------------------------------------ catalogue / updates

    [Fact]
    public void CatalogCoversGuiMissingFeaturesWithExactCommands()
    {
        Assert.NotEmpty(CliCommandCatalog.MissingFromGui);
        foreach (var entry in CliCommandCatalog.MissingFromGui)
        {
            Assert.StartsWith("il2cppstudio ", entry.Template);
            Assert.False(entry.AvailableInGui);
        }
        var census = CliCommandCatalog.Find("census");
        Assert.NotNull(census);
        Assert.Equal(
            "il2cppstudio census \"C:\\My Game\" --out out",
            CliCommandCatalog.Format(census!, new Dictionary<string, string>
            {
                ["game"] = "C:\\My Game",
                ["out"] = "out",
            }));
        // Unknown placeholders stay visible instead of being guessed.
        Assert.Contains("{game}", CliCommandCatalog.Format(census!, new Dictionary<string, string>()));
    }

    [Theory]
    [InlineData("v1.2.3", "1.2.3", 0)]
    [InlineData("1.3.0", "1.2.9", 1)]
    [InlineData("1.2.3-beta.1", "1.2.3", -1)]
    [InlineData("2.0", "1.9.9", 1)]
    [InlineData("0.9.9", "1.0.0", -1)]
    public void UpdateVersionComparison(string a, string b, int sign) =>
        Assert.Equal(sign, Math.Sign(UpdateCheck.CompareVersions(a, b)));

    [Fact]
    public void UpdateCheckNeverOffersUnparseableOrUnsignedAutoInstall()
    {
        var unknown = UpdateCheck.Evaluate("1.0.0", "not-a-version", null);
        Assert.False(unknown.UpdateAvailable);
        var newer = UpdateCheck.Evaluate("1.0.0", "v1.1.0", "https://example.invalid/r");
        Assert.True(newer.UpdateAvailable);
        Assert.Contains("unsigned", newer.Note);
        Assert.Contains("not publisher identity", newer.Note);
        Assert.Contains("Nothing is downloaded automatically", newer.Note);
    }

    [Fact]
    public void ChecksumVerificationRequiresListedFileAndMatch()
    {
        var content = "widget"u8.ToArray();
        var hash = Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(content)).ToLowerInvariant();
        var sums = $"{hash}  il2cppstudio-win-x64-unsigned.zip\n";
        Assert.True(UpdateCheck.VerifyChecksum(sums, "il2cppstudio-win-x64-unsigned.zip", content));
        Assert.False(UpdateCheck.VerifyChecksum(sums, "other.zip", content));
        Assert.False(UpdateCheck.VerifyChecksum(sums, "il2cppstudio-win-x64-unsigned.zip", "gadget"u8));
    }

    // ------------------------------------------------------------------ identity reinterprets

    private static InvocationExpression Reinterpret(string keyword, Expression arg)
    {
        var target = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Reinterpret");
        target.TypeArguments.Add(new PrimitiveType(keyword));
        var call = new InvocationExpression(target);
        call.Arguments.Add(arg);
        return call;
    }

    private static SyntaxTree Tree(params Statement[] statements)
    {
        var body = new BlockStatement();
        foreach (var s in statements) body.Statements.Add(s);
        var type = new TypeDeclaration { Name = "Widget", ClassType = ClassType.Class };
        type.Members.Add(new MethodDeclaration { Name = "Run", ReturnType = new PrimitiveType("void"), Body = body });
        var tree = new SyntaxTree();
        tree.Members.Add(type);
        return tree;
    }

    private static string Render(SyntaxTree tree)
    {
        var writer = new StringWriter();
        tree.AcceptVisitor(new CSharpOutputVisitor(writer, FormattingOptionsFactory.CreateAllman()));
        return writer.ToString();
    }

    [Theory]
    [InlineData("int")]
    [InlineData("uint")]
    [InlineData("float")]
    [InlineData("double")]
    [InlineData("bool")]
    [InlineData("byte")]
    public void IdentityReinterpretOfSameTypedLocalDrops(string keyword)
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType(keyword), "value", new DefaultValueExpression(new PrimitiveType(keyword))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Reinterpret(keyword, new IdentifierExpression("value")))));
        NativeEscapeSanitizer.Apply(tree);
        var output = Render(tree);
        Assert.DoesNotContain("Reinterpret", output);
        Assert.Contains("value = value;", output);
    }

    [Fact]
    public void GenuineBitReinterpretStaysVisible()
    {
        // int bits read as float is a real reinterpretation, not identity.
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "bits", new PrimitiveExpression(0)),
            new VariableDeclarationStatement(new PrimitiveType("float"), "value", new PrimitiveExpression(0f)),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Reinterpret("float", new IdentifierExpression("bits")))));
        NativeEscapeSanitizer.Apply(tree);
        Assert.Contains("Reinterpret<float>(bits)", Render(tree));
    }

    [Fact]
    public void NestedAndCastIdentityReinterpretsDrop()
    {
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("int"), "value", new PrimitiveExpression(0)),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Reinterpret("int", Reinterpret("int", new IdentifierExpression("value"))))),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                Reinterpret("int", new CastExpression(new PrimitiveType("int"),
                    new IdentifierExpression("value"))))));
        NativeEscapeSanitizer.Apply(tree);
        var output = Render(tree);
        Assert.DoesNotContain("Reinterpret", output);
        Assert.Contains("(int)value", output);
    }

    [Theory]
    [InlineData(BinaryOperatorType.Divide)]
    [InlineData(BinaryOperatorType.Modulus)]
    public void SanitizerKeepsAsmDivisorVisible(BinaryOperatorType op)
    {
        // An unknown divisor must stay visible: collapsing it would change
        // divide-by-zero behaviour for both / and %.
        var asmTarget = new MemberReferenceExpression(new IdentifierExpression("NativeIntrinsics"), "Asm");
        var asm = new InvocationExpression(asmTarget);
        asm.Arguments.Add(new PrimitiveExpression("stack[8]"));
        var tree = Tree(
            new VariableDeclarationStatement(new PrimitiveType("long"), "value", new PrimitiveExpression(0L)),
            new ExpressionStatement(new AssignmentExpression(
                new IdentifierExpression("value"), AssignmentOperatorType.Assign,
                new BinaryOperatorExpression(new PrimitiveExpression(100L), op, asm))));
        NativeEscapeSanitizer.Apply(tree);
        Assert.Contains("Asm(\"stack[8]\")", Render(tree));
    }

    // ------------------------------------------------------------------ mutation survivors

    private static Expr A() => new NativeExpr("a", ValueKind.I4);
    private static Expr B() => new NativeExpr("b", ValueKind.I4);

    [Theory]
    // Signed compare boundaries: jl is Lt, not Le; jle is Le; jg Gt; jge Ge.
    [InlineData(ConditionCode.l, Condition.Lt)]
    [InlineData(ConditionCode.le, Condition.Le)]
    [InlineData(ConditionCode.g, Condition.Gt)]
    [InlineData(ConditionCode.ge, Condition.Ge)]
    // Unsigned compare: jb is LtUn (signedness), jae GeUn, jbe LeUn, ja GtUn.
    [InlineData(ConditionCode.b, Condition.LtUn)]
    [InlineData(ConditionCode.ae, Condition.GeUn)]
    [InlineData(ConditionCode.be, Condition.LeUn)]
    [InlineData(ConditionCode.a, Condition.GtUn)]
    [InlineData(ConditionCode.e, Condition.Eq)]
    [InlineData(ConditionCode.ne, Condition.Ne)]
    public void ConditionMapperCompareBoundariesAndSignedness(ConditionCode cc, Condition expected)
    {
        var mapped = ConditionMapper.Map(new FlagState(FlagSource.Compare, A(), B()), cc);
        Assert.NotNull(mapped);
        Assert.Equal(expected, mapped!.Condition);
    }

    [Theory]
    [InlineData(ConditionCode.s, Condition.Lt)]
    [InlineData(ConditionCode.ns, Condition.Ge)]
    [InlineData(ConditionCode.e, Condition.Eq)]
    [InlineData(ConditionCode.ne, Condition.Ne)]
    public void ConditionMapperZeroTestSignBoundary(ConditionCode cc, Condition expected)
    {
        var mapped = ConditionMapper.Map(new FlagState(FlagSource.Test, A(), A()), cc);
        Assert.NotNull(mapped);
        Assert.Equal(expected, mapped!.Condition);
    }

    [Fact]
    public void ConditionMapperFloatAhMaskEqualityPolarity()
    {
        // AH mask 0x44 (ZF|PF set after fucomi): jnp means ordered-equal.
        var eq = ConditionMapper.Map(new FlagState(FlagSource.FloatAhMask, A(), B(), AhMask: 0x44), ConditionCode.np);
        Assert.NotNull(eq);
        Assert.Equal(Condition.Eq, eq!.Condition);
    }

    [Fact]
    public void ConditionMapperRuntimeCheckRecognisesTypeInfo()
    {
        var check = new CompareExpr(Condition.Ne,
            new NativeExpr("TypeInfo", ValueKind.I8), new ConstExpr(0, ValueKind.I8));
        Assert.True(ConditionMapper.IsRuntimeCheck(check));
        var ordinary = new CompareExpr(Condition.Ne, A(), B());
        Assert.False(ConditionMapper.IsRuntimeCheck(ordinary));
    }

    private static BinaryOperatorExpression Cmp(Expression l, BinaryOperatorType op, Expression r) => new(l, op, r);
    private static IdentifierExpression Id(string name) => new(name);

    [Theory]
    [InlineData(BinaryOperatorType.LessThan, ">=")]
    [InlineData(BinaryOperatorType.LessThanOrEqual, ">")]
    [InlineData(BinaryOperatorType.GreaterThan, "<=")]
    [InlineData(BinaryOperatorType.GreaterThanOrEqual, "<")]
    public void ComparisonNormalizerNegationKeepsBoundary(BinaryOperatorType op, string expectedOp)
    {
        var tree = Tree(new ExpressionStatement(
            new UnaryOperatorExpression(UnaryOperatorType.Not,
                new ParenthesizedExpression(Cmp(Id("a"), op, Id("b"))))));
        ComparisonNormalizer.Apply(tree);
        var output = Render(tree);
        Assert.Contains($"a {expectedOp} b", output);
        Assert.DoesNotContain("!", output);
    }

    [Theory]
    [InlineData(BinaryOperatorType.LessThan, "x > 0.5f")]
    [InlineData(BinaryOperatorType.LessThanOrEqual, "x >= 0.5f")]
    [InlineData(BinaryOperatorType.GreaterThan, "x < 0.5f")]
    [InlineData(BinaryOperatorType.GreaterThanOrEqual, "x <= 0.5f")]
    public void ComparisonNormalizerLiteralLeftFlip(BinaryOperatorType op, string expected)
    {
        var tree = Tree(new ExpressionStatement(Cmp(new PrimitiveExpression(0.5f), op, Id("x"))));
        ComparisonNormalizer.Apply(tree);
        Assert.Contains(expected, Render(tree));
    }

    [Fact]
    public void ComparisonNormalizerNegativeLiteralIsLiteral()
    {
        var tree = Tree(new ExpressionStatement(Cmp(
            new UnaryOperatorExpression(UnaryOperatorType.Minus, new PrimitiveExpression(1)),
            BinaryOperatorType.GreaterThan, Id("x"))));
        ComparisonNormalizer.Apply(tree);
        Assert.Contains("x < -1", Render(tree));
    }

    private static ConditionalExpression Bool01(string name) => new(
        Id(name), new PrimitiveExpression(1u), new PrimitiveExpression(0u));

    [Fact]
    public void BoolNormalizerXorOneNegates()
    {
        var tree = Tree(new ExpressionStatement(Cmp(
            new BinaryOperatorExpression(Bool01("ready"), BinaryOperatorType.ExclusiveOr, new PrimitiveExpression(1u)),
            BinaryOperatorType.InEquality, new PrimitiveExpression(0))));
        BoolNormalizer.Apply(tree);
        var output = Render(tree);
        Assert.Contains("!ready", output);
    }

    [Fact]
    public void BoolNormalizerNotEqualityFlipsToInequality()
    {
        var not = BoolNormalizer.Not(Cmp(Id("a"), BinaryOperatorType.Equality, Id("b")));
        Assert.Equal("a != b", not.ToString());
        var notNe = BoolNormalizer.Not(Cmp(Id("a"), BinaryOperatorType.InEquality, Id("b")));
        Assert.Equal("a == b", notNe.ToString());
    }

    [Fact]
    public void BoolNormalizerKeepsBitwiseAndForImpureRightOperand()
    {
        // (a?1:0) & (Take()?1:0) != 0 must stay & : && would skip Take().
        var impure = new ConditionalExpression(
            new InvocationExpression(Id("Take")), new PrimitiveExpression(1u), new PrimitiveExpression(0u));
        var tree = Tree(new ExpressionStatement(Cmp(
            new BinaryOperatorExpression(Bool01("ready"), BinaryOperatorType.BitwiseAnd, impure),
            BinaryOperatorType.InEquality, new PrimitiveExpression(0))));
        BoolNormalizer.Apply(tree);
        var output = Render(tree);
        Assert.Contains("ready & Take()", output);
        Assert.DoesNotContain("&&", output);
    }

    [Fact]
    public void BoolNormalizerUsesConditionalAndForPureOperands()
    {
        var tree = Tree(new ExpressionStatement(Cmp(
            new BinaryOperatorExpression(Bool01("ready"), BinaryOperatorType.BitwiseAnd, Bool01("willing")),
            BinaryOperatorType.InEquality, new PrimitiveExpression(0))));
        BoolNormalizer.Apply(tree);
        Assert.Contains("ready && willing", Render(tree));
    }

    [Theory]
    [InlineData("sqrtf", 1)]
    [InlineData("atan2", 2)]
    [InlineData("atan2f", 2)]
    [InlineData("pow", 2)]
    [InlineData("fmod", 2)]
    [InlineData("fmodf", 2)]
    [InlineData("modf", 2)]
    [InlineData("modff", 2)]
    [InlineData("_allshr", 2)]
    [InlineData("_aullshr", 2)]
    [InlineData("_allshl", 2)]
    [InlineData("__dtol3", 1)]
    [InlineData("unknown_widget_fn", 0)]
    public void CrtMathArgCounts(string name, int expected)
    {
        Assert.Equal(expected, CrtMath.ArgCount(name));
        Assert.Equal(expected > 0, CrtMath.IsKnown(name));
    }
}
