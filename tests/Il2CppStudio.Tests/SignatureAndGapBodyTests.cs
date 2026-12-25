using AsmResolver.DotNet;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Iced.Intel;
using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: signature generation mechanics
/// (callee-role discrimination, held-out split, closest-version keying),
/// typed gap bodies, typed-promotion metric, protected-metadata assessment.
/// Generic shapes only; no sample-derived data.
/// </summary>
public sealed class SignatureAndGapBodyTests
{
    private static Instruction[] Decode(string hex, ulong ip)
    {
        var code = Convert.FromHexString(hex);
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), ip);
        var list = new List<Instruction>();
        while (decoder.IP < ip + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            list.Add(ins);
        }
        return [.. list];
    }

    [Fact]
    public void Signature_CalleeRoleEncodingDiscriminatesOtherwiseIdenticalBodies()
    {
        // call rel32 (+0x100); ret -- identical bytes, different proven callee.
        var body = Decode("E800010000C3", 0x1000);
        var patternA = HelperSignatureLibrary.NormalizePattern(body,
            _ => RuntimeHelperKind.WriteBarrier);
        var patternB = HelperSignatureLibrary.NormalizePattern(body,
            _ => RuntimeHelperKind.NullCheck);
        var patternUnknown = HelperSignatureLibrary.NormalizePattern(body, null);
        Assert.NotEqual(patternA, patternB);
        Assert.NotEqual(patternA, patternUnknown);
        Assert.Contains("CWriteBarrier", patternA);

        var library = new HelperSignatureLibrary(
            [new HelperSignatureEntry(RuntimeHelperKind.ObjectNew, "6000.0.58f2", "x64", patternA,
                HelperSignatureLibrary.ProvenSource)]);
        Assert.Equal(HelperSignatureMatchStatus.Matched,
            library.Match(body, "6000.0.58f2", "x64", _ => RuntimeHelperKind.WriteBarrier).Status);
        Assert.Equal(HelperSignatureMatchStatus.NoMatch,
            library.Match(body, "6000.0.58f2", "x64", _ => RuntimeHelperKind.NullCheck).Status);
        // Without callee proof the encoded entry does not match: no guessing.
        Assert.Equal(HelperSignatureMatchStatus.NoMatch,
            library.Match(body, "6000.0.58f2", "x64").Status);
    }

    [Fact]
    public void Signature_PaddingIsNotIdentity()
    {
        var plain = Decode("4885C97401C3", 0x1000);
        var padded = Decode("4885C97401C39090CCCC", 0x9000);
        Assert.Equal(
            HelperSignatureLibrary.NormalizePattern(plain),
            HelperSignatureLibrary.NormalizePattern(padded));
    }

    [Fact]
    public void Signature_HeldOutSplitIsDeterministicAndPartial()
    {
        var heldOut = 0;
        for (ulong va = 0x1000; va < 0x1000 + 0x10000; va += 0x10)
        {
            var first = HelperSignatureLibrary.IsHeldOut(va, 5);
            Assert.Equal(first, HelperSignatureLibrary.IsHeldOut(va, 5));
            if (first) heldOut++;
        }
        // Roughly one in five, never all or none over a realistic target set.
        Assert.InRange(heldOut, 500, 2000);
        Assert.False(HelperSignatureLibrary.IsHeldOut(0x1000, 0));
        Assert.False(HelperSignatureLibrary.IsHeldOut(0x1000, 1));
    }

    [Fact]
    public void Signature_StatusForReportsClosestWithoutApplyingIt()
    {
        var library = new HelperSignatureLibrary(
        [
            new(RuntimeHelperKind.NullCheck, "2022.3.62f3", "x64", "p1", HelperSignatureLibrary.ProvenSource),
            new(RuntimeHelperKind.WriteBarrier, "6000.0.58f2", "x64", "p2", HelperSignatureLibrary.ProvenSource),
            new(RuntimeHelperKind.ObjectNew, "6000.0.58f2", "arm64", "p3", HelperSignatureLibrary.ProvenSource),
        ]);
        var exact = library.StatusFor("6000.0.58f2", "x64");
        Assert.Equal(1, exact.ExactKeyEntries);
        Assert.Null(exact.ClosestUnityVersion);

        var miss = library.StatusFor("6000.0.60f1", "x64");
        Assert.Equal(0, miss.ExactKeyEntries);
        Assert.Equal("6000.0.58f2", miss.ClosestUnityVersion);
        Assert.False(miss.UsingClosestFallback);
        Assert.Contains("NOT applied silently", miss.Describe());
        Assert.Contains("closest-version fallback explicitly enabled",
            library.StatusFor("6000.0.60f1", "x64", usingClosestFallback: true).Describe());
    }

    private sealed class GapFixture
    {
        public ModuleDefinition Module { get; } = new("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        public CorLibTypeFactory CorLib => Module.CorLibTypeFactory;
        public TypeDefinition Widget { get; }
        public TypeDefinition Intrinsics { get; }

        public GapFixture()
        {
            Intrinsics = new TypeDefinition("Il2CppStudio.Native", "NativeIntrinsics",
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.Class,
                CorLib.Object.Type);
            Module.TopLevelTypes.Add(Intrinsics);
            AddMethod(Intrinsics, "Stmt", CorLib.Void, CorLib.String);
            var asRef = new MethodDefinition("AsRef",
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
                MethodSignature.CreateStatic(
                    new ByReferenceTypeSignature(new GenericParameterSignature(GenericParameterType.Method, 0)),
                    1, [CorLib.Object]));
            asRef.GenericParameters.Add(new GenericParameter("T"));
            Intrinsics.Methods.Add(asRef);

            Widget = new TypeDefinition("Synthetic", "Widget",
                TypeAttributes.Public | TypeAttributes.Class, CorLib.Object.Type);
            Module.TopLevelTypes.Add(Widget);
        }

        public MethodDefinition AddMethod(TypeDefinition type, string name, TypeSignature ret, params TypeSignature[] ps)
        {
            var m = new MethodDefinition(name,
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
                MethodSignature.CreateStatic(ret, ps));
            type.Methods.Add(m);
            return m;
        }
    }

    [Theory]
    [InlineData("void")]
    [InlineData("int")]
    [InlineData("string")]
    [InlineData("value")]
    [InlineData("byref")]
    [InlineData("pointer")]
    public void GapBody_TypedDefaultNoThrow(string shape)
    {
        var fx = new GapFixture();
        TypeSignature ret = shape switch
        {
            "void" => fx.CorLib.Void,
            "int" => fx.CorLib.Int32,
            "string" => fx.CorLib.String,
            "value" => new GenericParameterSignature(GenericParameterType.Method, 0),
            "byref" => new ByReferenceTypeSignature(fx.CorLib.Int32),
            _ => new PointerTypeSignature(fx.CorLib.Int32),
        };
        var method = fx.AddMethod(fx.Widget, "Gap" + shape, ret);
        StubAssemblyBuilder.SetPlaceholderBody(method);
        var body = method.CilMethodBody!;
        Assert.DoesNotContain(body.Instructions, i => i.OpCode == CilOpCodes.Throw);
        Assert.True(CilFeatures.IsGapBody([.. body.Instructions]), shape);
        Assert.True(CilFeatures.IsPlaceholderBody([.. body.Instructions]), shape);
        Assert.Equal(CilOpCodes.Ret, body.Instructions[^1].OpCode);
        if (shape == "value")
            Assert.Contains(body.Instructions, i => i.OpCode == CilOpCodes.Initobj);
        if (shape == "byref")
            Assert.Contains(body.Instructions, i =>
                i.OpCode == CilOpCodes.Call && i.Operand?.ToString()?.Contains("AsRef") == true);
    }

    [Fact]
    public void GapBody_MarkerDefinitionGetsBareDefaultNotRecursiveMarker()
    {
        var fx = new GapFixture();
        var stmt = fx.Intrinsics.Methods.First(m => m.Name == "Stmt");
        StubAssemblyBuilder.SetPlaceholderBody(stmt);
        Assert.DoesNotContain(stmt.CilMethodBody!.Instructions,
            i => i.OpCode == CilOpCodes.Call);
        Assert.False(CilFeatures.IsGapBody([.. stmt.CilMethodBody!.Instructions]));
    }

    [Fact]
    public void TypedPromotion_PerMethodAndAggregate()
    {
        CensusMethod Method(CensusCategory category, int cil, int intrinsics) => new(
            new MethodIdentity("Synthetic", "Synthetic.Widget", "M", "void M()"),
            category, [], new Dictionary<string, int>(), intrinsics, cil,
            new MethodLedger(null, 0, []));

        Assert.Equal(100.0, Method(CensusCategory.Restored, 10, 0).TypedPromotionPercent);
        Assert.Equal(100.0, Method(CensusCategory.LegitEmpty, 1, 0).TypedPromotionPercent);
        Assert.Equal(75.0, Method(CensusCategory.Partial, 40, 10).TypedPromotionPercent);
        Assert.Equal(0.0, Method(CensusCategory.MarkerOnly, 3, 1).TypedPromotionPercent);
        Assert.Equal(0.0, Method(CensusCategory.Stub, 3, 1).TypedPromotionPercent);

        var report = new CensusReport(1, 0, 4,
            new Dictionary<string, int>
            {
                ["restored"] = 1, ["partial"] = 1, ["marker-only"] = 1, ["legit-empty"] = 1,
            },
            new Dictionary<string, int>(), new Dictionary<string, int>(),
            new LedgerTotals(4, 0, 0, 0, 0, 0, 0),
            [new CensusAssembly("Synthetic",
                new Dictionary<string, int>(), new Dictionary<string, int>(),
                new Dictionary<string, int>(), new LedgerTotals(4, 0, 0, 0, 0, 0, 0),
                [
                    Method(CensusCategory.Restored, 10, 0),
                    Method(CensusCategory.Partial, 40, 10),
                    Method(CensusCategory.MarkerOnly, 3, 1),
                    Method(CensusCategory.LegitEmpty, 1, 0),
                ])]);
        Assert.Equal(3, report.PromotionDenominator);
        Assert.Equal(33.3, report.FullyPromotedPercent);
        Assert.Equal(58.3, report.MeanTypedPromotionPercent);
        Assert.Contains("typed promotion", report.SummaryText());
    }

    [Fact]
    public void ProtectedMetadata_SyntheticCasesExplainAndStop()
    {
        // Truncated.
        var truncated = ProtectedMetadata.Assess(new byte[] { 0xAF, 0x1B });
        Assert.Equal(ProtectedMetadataStatus.Truncated, truncated.Status);
        Assert.False(truncated.CanProceed);

        // Bad magic: protected or not metadata; explanation names the XOR path.
        var badMagic = new byte[512];
        badMagic[0] = 0x11; badMagic[1] = 0x22; badMagic[2] = 0x33; badMagic[3] = 0x44;
        var protectedAssessment = ProtectedMetadata.Assess(badMagic);
        Assert.Equal(ProtectedMetadataStatus.PossiblyProtected, protectedAssessment.Status);
        Assert.Contains("--metadata-xor-key", protectedAssessment.NextStep);
        Assert.Contains("No model is fabricated", protectedAssessment.Explanation);

        // Good magic, implausible version.
        var badVersion = new byte[512];
        BitConverter.GetBytes(MetadataHeader.ExpectedSanity).CopyTo(badVersion, 0);
        BitConverter.GetBytes(999).CopyTo(badVersion, 4);
        Assert.Equal(ProtectedMetadataStatus.UnsupportedVersion,
            ProtectedMetadata.Assess(badVersion).Status);

        // Good magic/version, section leaving the file.
        var badSection = new byte[512];
        BitConverter.GetBytes(MetadataHeader.ExpectedSanity).CopyTo(badSection, 0);
        BitConverter.GetBytes(31).CopyTo(badSection, 4);
        BitConverter.GetBytes(100_000).CopyTo(badSection, 8);
        BitConverter.GetBytes(100_000).CopyTo(badSection, 12);
        Assert.Equal(ProtectedMetadataStatus.SectionOutOfBounds,
            ProtectedMetadata.Assess(badSection).Status);

        // Plausible header proceeds.
        var ok = new byte[4096];
        BitConverter.GetBytes(MetadataHeader.ExpectedSanity).CopyTo(ok, 0);
        BitConverter.GetBytes(31).CopyTo(ok, 4);
        BitConverter.GetBytes(256).CopyTo(ok, 8);
        BitConverter.GetBytes(64).CopyTo(ok, 12);
        var okAssessment = ProtectedMetadata.Assess(ok);
        Assert.Equal(ProtectedMetadataStatus.Ok, okAssessment.Status);
        Assert.True(okAssessment.CanProceed);
    }
}
