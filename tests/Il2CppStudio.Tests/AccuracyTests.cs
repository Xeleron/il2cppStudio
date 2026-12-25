using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Accuracy;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Tests;

/// <summary>Synthetic fixtures for the operand- and intrinsic-aware accuracy metric.</summary>
public sealed class AccuracyTests
{
    private sealed class Fixture
    {
        public ModuleDefinition Module { get; } = new("Synthetic", KnownCorLibs.SystemRuntime_v8_0_0_0);
        public CorLibTypeFactory CorLib => Module.CorLibTypeFactory;
        public TypeDefinition Widget { get; }
        public MethodDefinition Alpha { get; }
        public MethodDefinition Beta { get; }
        public FieldDefinition Count { get; }
        public FieldDefinition Total { get; }

        public Fixture()
        {
            Widget = new TypeDefinition("Synthetic", "Widget",
                TypeAttributes.Public | TypeAttributes.Class, CorLib.Object.Type);
            Module.TopLevelTypes.Add(Widget);
            Alpha = AddMethod(Widget, "Alpha", CorLib.Int32, CorLib.Int32);
            Beta = AddMethod(Widget, "Beta", CorLib.Int32, CorLib.Int32);
            Count = AddField(Widget, "Count");
            Total = AddField(Widget, "Total");
        }

        public MethodDefinition AddMethod(TypeDefinition type, string name, TypeSignature ret, params TypeSignature[] ps)
        {
            var m = new MethodDefinition(name,
                MethodAttributes.Public | MethodAttributes.Static | MethodAttributes.HideBySig,
                MethodSignature.CreateStatic(ret, ps));
            type.Methods.Add(m);
            return m;
        }

        private FieldDefinition AddField(TypeDefinition type, string name)
        {
            var f = new FieldDefinition(name, FieldAttributes.Public | FieldAttributes.Static, new FieldSignature(CorLib.Int32));
            type.Fields.Add(f);
            return f;
        }

        public TypeDefinition AddType(string? ns, string name)
        {
            var t = new TypeDefinition(ns, name,
                TypeAttributes.Public | TypeAttributes.Abstract | TypeAttributes.Sealed | TypeAttributes.Class, CorLib.Object.Type);
            Module.TopLevelTypes.Add(t);
            return t;
        }
    }

    private static CilMethodBody Body(params CilInstruction[] instructions)
    {
        var body = new CilMethodBody();
        foreach (var i in instructions) body.Instructions.Add(i);
        return body;
    }

    private static string[] OperandTokens(CilMethodBody body) =>
        CilFeatures.OperandSequence(body, CilFeatures.Significant(body));

    [Fact]
    public void OperandSequence_DistinguishesCallTargetFieldConstantStringAndBranchTarget()
    {
        var fx = new Fixture();
        var callAlpha = Body(new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Call, fx.Alpha), new CilInstruction(CilOpCodes.Ret));
        var callBeta = Body(new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Call, fx.Beta), new CilInstruction(CilOpCodes.Ret));
        Assert.Equal(CilFeatures.OpcodeSequence(CilFeatures.Significant(callAlpha)),
            CilFeatures.OpcodeSequence(CilFeatures.Significant(callBeta)));
        Assert.NotEqual(OperandTokens(callAlpha), OperandTokens(callBeta));

        var fieldA = Body(new CilInstruction(CilOpCodes.Ldsfld, fx.Count), new CilInstruction(CilOpCodes.Ret));
        var fieldB = Body(new CilInstruction(CilOpCodes.Ldsfld, fx.Total), new CilInstruction(CilOpCodes.Ret));
        Assert.NotEqual(OperandTokens(fieldA), OperandTokens(fieldB));

        var constA = Body(new CilInstruction(CilOpCodes.Ldc_I4, 41), new CilInstruction(CilOpCodes.Ret));
        var constB = Body(new CilInstruction(CilOpCodes.Ldc_I4, 42), new CilInstruction(CilOpCodes.Ret));
        var constMacro = Body(new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ret));
        var constLong = Body(new CilInstruction(CilOpCodes.Ldc_I4, 1), new CilInstruction(CilOpCodes.Ret));
        Assert.NotEqual(OperandTokens(constA), OperandTokens(constB));
        Assert.Equal(OperandTokens(constMacro), OperandTokens(constLong));

        var strA = Body(new CilInstruction(CilOpCodes.Ldstr, "alpha"), new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Ret));
        var strB = Body(new CilInstruction(CilOpCodes.Ldstr, "beta"), new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Ret));
        Assert.NotEqual(OperandTokens(strA), OperandTokens(strB));

        CilMethodBody BranchTo(int targetIndex)
        {
            var target = new CilInstructionLabel();
            var instructions = new List<CilInstruction>
            {
                new(CilOpCodes.Ldc_I4_1),
                new(CilOpCodes.Brtrue, target),
                new(CilOpCodes.Ldc_I4_2),
                new(CilOpCodes.Ret),
                new(CilOpCodes.Ldc_I4_3),
                new(CilOpCodes.Ret),
            };
            target.Instruction = instructions[targetIndex];
            return Body([.. instructions]);
        }
        Assert.NotEqual(OperandTokens(BranchTo(4)), OperandTokens(BranchTo(2)));
        Assert.Equal(OperandTokens(BranchTo(4)), OperandTokens(BranchTo(4)));
    }

    [Fact]
    public void IntrinsicCount_MatchesFullNameAndExactNameFallbackOnly()
    {
        var fx = new Fixture();
        var intrinsics = fx.AddType("Il2CppStudio.Native", "NativeIntrinsics");
        var asm = fx.AddMethod(intrinsics, "Asm", fx.CorLib.Int64, fx.CorLib.String);
        var reinterpret = fx.AddMethod(intrinsics, "Reinterpret", fx.CorLib.Object, fx.CorLib.Object);
        var other = fx.AddMethod(intrinsics, "Helper", fx.CorLib.Void);
        var decoy = fx.AddType("Synthetic", "NativeIntrinsics");
        var decoyAsm = fx.AddMethod(decoy, "Asm", fx.CorLib.Int64, fx.CorLib.String);
        var unqualified = fx.AddType(null, "NativeIntrinsics");
        var unqualifiedStmt = fx.AddMethod(unqualified, "Stmt", fx.CorLib.Void, fx.CorLib.String);

        var body = Body(
            new CilInstruction(CilOpCodes.Ldstr, "x"), new CilInstruction(CilOpCodes.Call, asm), new CilInstruction(CilOpCodes.Pop),
            new CilInstruction(CilOpCodes.Ldnull), new CilInstruction(CilOpCodes.Call, reinterpret), new CilInstruction(CilOpCodes.Pop),
            new CilInstruction(CilOpCodes.Call, other),
            new CilInstruction(CilOpCodes.Ldstr, "y"), new CilInstruction(CilOpCodes.Call, decoyAsm), new CilInstruction(CilOpCodes.Pop),
            new CilInstruction(CilOpCodes.Ldstr, "z"), new CilInstruction(CilOpCodes.Call, unqualifiedStmt),
            new CilInstruction(CilOpCodes.Ret));
        var counts = CilFeatures.IntrinsicCounts(CilFeatures.Significant(body));
        Assert.Equal(1, counts["Asm"]);
        Assert.Equal(1, counts["Reinterpret"]);
        Assert.Equal(1, counts["Stmt"]);
        Assert.Equal(3, counts.Values.Sum());
    }

    [Fact]
    public void PlaceholderBody_CoversDefaultThrowNewAndEmptyShapes()
    {
        var fx = new Fixture();
        var ctor = fx.AddMethod(fx.Widget, ".ctor", fx.CorLib.Void, fx.CorLib.String);
        bool Placeholder(params CilInstruction[] ins) => CilFeatures.IsPlaceholderBody(CilFeatures.Significant(Body(ins)));

        Assert.True(Placeholder());
        Assert.True(Placeholder(new CilInstruction(CilOpCodes.Ret)));
        Assert.True(Placeholder(new CilInstruction(CilOpCodes.Ldnull), new CilInstruction(CilOpCodes.Throw)));
        Assert.True(Placeholder(new CilInstruction(CilOpCodes.Ldnull), new CilInstruction(CilOpCodes.Ret)));
        Assert.True(Placeholder(new CilInstruction(CilOpCodes.Ldc_I4_0), new CilInstruction(CilOpCodes.Ret)));
        Assert.True(Placeholder(new CilInstruction(CilOpCodes.Ldstr, "nope"), new CilInstruction(CilOpCodes.Newobj, ctor), new CilInstruction(CilOpCodes.Throw)));
        Assert.False(Placeholder(new CilInstruction(CilOpCodes.Ldc_I4_5), new CilInstruction(CilOpCodes.Ret)));
        Assert.False(Placeholder(new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Call, fx.Alpha), new CilInstruction(CilOpCodes.Ret)));
    }

    [Fact]
    public void MethodKey_IncludesReturnTypeAndGenericArity()
    {
        var fx = new Fixture();
        var intVersion = fx.AddMethod(fx.Widget, "Pick", fx.CorLib.Int32, fx.CorLib.Int32);
        var longVersion = fx.AddMethod(fx.Widget, "Pick", fx.CorLib.Int64, fx.CorLib.Int32);
        var generic = fx.AddMethod(fx.Widget, "Pick", fx.CorLib.Int32, fx.CorLib.Int32);
        generic.GenericParameters.Add(new GenericParameter("T"));
        Assert.NotEqual(CilFeatures.MethodKey(intVersion), CilFeatures.MethodKey(longVersion));
        Assert.NotEqual(CilFeatures.MethodKey(intVersion), CilFeatures.MethodKey(generic));
    }

    [Fact]
    public void LcsSimilarity_TruncatedComparisonCannotScorePerfect()
    {
        var huge = Enumerable.Repeat("x", CilFeatures.LcsCap + 500).ToArray();
        Assert.True(CilFeatures.LcsTruncated(huge, huge));
        Assert.True(CilFeatures.LcsSimilarity(huge, huge) < 1.0);
        Assert.Equal(1.0, CilFeatures.LcsSimilarity(new[] { "a" }, new[] { "a" }));
    }

    [Fact]
    public void CfgSimilarity_SeesExceptionHandlersAndGrantsNoFreeZeroCredit()
    {
        CilMethodBody WithHandler(bool handler)
        {
            var tryStart = new CilInstructionLabel();
            var handlerStart = new CilInstructionLabel();
            var body = Body(
                new CilInstruction(CilOpCodes.Ldc_I4_1),
                new CilInstruction(CilOpCodes.Pop),
                new CilInstruction(CilOpCodes.Ret),
                new CilInstruction(CilOpCodes.Pop),
                new CilInstruction(CilOpCodes.Ret));
            tryStart.Instruction = body.Instructions[0];
            handlerStart.Instruction = body.Instructions[3];
            if (handler)
                body.ExceptionHandlers.Add(new CilExceptionHandler
                {
                    HandlerType = CilExceptionHandlerType.Exception,
                    TryStart = tryStart,
                    HandlerStart = handlerStart,
                });
            return body;
        }
        var plain = CilFeatures.Cfg(WithHandler(false));
        var guarded = CilFeatures.Cfg(WithHandler(true));
        Assert.Equal(0, plain.ExceptionHandlers);
        Assert.Equal(1, guarded.ExceptionHandlers);
        Assert.True(CilFeatures.CfgSimilarity(plain, guarded) < 1.0);
        Assert.Equal(1.0, CilFeatures.CfgSimilarity(plain, plain));
    }

    [Fact]
    public void Score_IdenticalBodiesArePerfectWithZeroIntrinsics()
    {
        var fx = new Fixture();
        CilMethodBody Make() => Body(
            new CilInstruction(CilOpCodes.Ldc_I4, 41), new CilInstruction(CilOpCodes.Call, fx.Alpha), new CilInstruction(CilOpCodes.Ret));
        var score = CilAccuracyScorer.Score("k", Make(), Make());
        Assert.True(score.Lifted);
        Assert.Equal(100, score.OpcodeSequence);
        Assert.Equal(100, score.OperandSequence);
        Assert.Equal(100, score.Score);
        Assert.Equal(0, score.IntrinsicCount);
        Assert.Equal(0, score.IntrinsicDensity);
    }

    [Fact]
    public void Score_SameShapeDifferentOperandsScoresBelowPerfect()
    {
        var fx = new Fixture();
        var gt = Body(new CilInstruction(CilOpCodes.Ldc_I4, 41), new CilInstruction(CilOpCodes.Call, fx.Alpha), new CilInstruction(CilOpCodes.Ret));
        var wrongTarget = Body(new CilInstruction(CilOpCodes.Ldc_I4, 41), new CilInstruction(CilOpCodes.Call, fx.Beta), new CilInstruction(CilOpCodes.Ret));
        var wrongConstant = Body(new CilInstruction(CilOpCodes.Ldc_I4, 42), new CilInstruction(CilOpCodes.Call, fx.Alpha), new CilInstruction(CilOpCodes.Ret));
        foreach (var lifted in new[] { wrongTarget, wrongConstant })
        {
            var score = CilAccuracyScorer.Score("k", gt, lifted);
            Assert.Equal(100, score.OpcodeSequence);
            Assert.True(score.OperandSequence < 100);
            Assert.True(score.Score < 100);
        }

        var gtString = Body(new CilInstruction(CilOpCodes.Ldstr, "alpha"), new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Ret));
        var wrongString = Body(new CilInstruction(CilOpCodes.Ldstr, "beta"), new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Ret));
        var stringScore = CilAccuracyScorer.Score("k", gtString, wrongString);
        Assert.Equal(100, stringScore.OpcodeSequence);
        Assert.True(stringScore.Score < 100);
    }

    [Fact]
    public void Score_IntrinsicBodyIsCountedAndCappedBelowPerfect()
    {
        var fx = new Fixture();
        var intrinsics = fx.AddType("Il2CppStudio.Native", "NativeIntrinsics");
        var asm = fx.AddMethod(intrinsics, "Asm", fx.CorLib.Int64, fx.CorLib.String);
        CilMethodBody Make() => Body(
            new CilInstruction(CilOpCodes.Ldstr, "x"), new CilInstruction(CilOpCodes.Call, asm),
            new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Ret));
        // Even a token-identical body cannot score as fully accurate while it contains residue:
        // one of four lifted instructions is an intrinsic call, so the cap is 75.
        var score = CilAccuracyScorer.Score("k", Make(), Make());
        Assert.Equal(100, score.OperandSequence);
        Assert.Equal(1, score.IntrinsicCount);
        Assert.Equal(25, score.IntrinsicDensity);
        Assert.Equal(75, score.Score);
    }

    [Fact]
    public void Score_PlaceholderCountsAsNotLiftedUnlessGroundTruthIsIdenticallyTrivial()
    {
        var fx = new Fixture();
        var gt = Body(new CilInstruction(CilOpCodes.Ldc_I4, 41), new CilInstruction(CilOpCodes.Call, fx.Alpha), new CilInstruction(CilOpCodes.Ret));
        var placeholder = Body(new CilInstruction(CilOpCodes.Ldc_I4_0), new CilInstruction(CilOpCodes.Ret));
        var score = CilAccuracyScorer.Score("k", gt, placeholder);
        Assert.False(score.Lifted);
        Assert.Equal(0, score.Score);

        var trivialGt = Body(new CilInstruction(CilOpCodes.Ldc_I4_0), new CilInstruction(CilOpCodes.Ret));
        var trivialLifted = Body(new CilInstruction(CilOpCodes.Ldc_I4, 0), new CilInstruction(CilOpCodes.Ret));
        var trivial = CilAccuracyScorer.Score("k", trivialGt, trivialLifted);
        Assert.True(trivial.Lifted);
        Assert.Equal(100, trivial.Score);
    }

    private static byte[] WriteModule(ModuleDefinition module)
    {
        using var ms = new MemoryStream();
        module.Write(ms);
        return ms.ToArray();
    }

    [Fact]
    public void Compare_AssemblyWithoutGroundTruthIsUnmeasuredAndScoresZeroStrictly()
    {
        var fx = new Fixture();
        var intrinsics = fx.AddType("Il2CppStudio.Native", "NativeIntrinsics");
        var asm = fx.AddMethod(intrinsics, "Asm", fx.CorLib.Int64, fx.CorLib.String);
        fx.Alpha.CilMethodBody = Body(
            new CilInstruction(CilOpCodes.Ldstr, "x"), new CilInstruction(CilOpCodes.Call, asm),
            new CilInstruction(CilOpCodes.Pop), new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ret));
        var dir = Directory.CreateTempSubdirectory("accuracy-unmeasured");
        try
        {
            var report = CilAccuracyScorer.Compare(dir.FullName,
                new Dictionary<string, byte[]> { ["Synthetic.dll"] = WriteModule(fx.Module) },
                "target", "mode", NullDiagnosticSink.Instance);
            Assert.Equal(1, report.UnmeasuredAssemblies);
            Assert.Equal(["Synthetic.dll"], report.UnmeasuredAssemblyNames);
            Assert.True(report.UnmeasuredMethods >= 1);
            Assert.Equal(0, report.StrictScore);
            Assert.Equal(0, report.LiftCoverage);
            var assembly = Assert.Single(report.Assemblies);
            Assert.False(assembly.Measured);
            Assert.Equal(1, report.IntrinsicCount);
            Assert.Equal(1, report.IntrinsicKinds!["Asm"]);
        }
        finally { dir.Delete(true); }
    }

    [Fact]
    public void Compare_AmbiguousMethodKeyIsReportedAndDeclined()
    {
        var gt = new Fixture();
        gt.Alpha.CilMethodBody = Body(new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ret));

        var lifted = new Fixture();
        lifted.Alpha.CilMethodBody = Body(new CilInstruction(CilOpCodes.Ldc_I4_1), new CilInstruction(CilOpCodes.Ret));
        var duplicate = lifted.AddMethod(lifted.Widget, "Alpha", lifted.CorLib.Int32, lifted.CorLib.Int32);
        duplicate.CilMethodBody = Body(new CilInstruction(CilOpCodes.Ldc_I4_2), new CilInstruction(CilOpCodes.Ret));

        var dir = Directory.CreateTempSubdirectory("accuracy-collision");
        try
        {
            File.WriteAllBytes(Path.Combine(dir.FullName, "Synthetic.dll"), WriteModule(gt.Module));
            var report = CilAccuracyScorer.Compare(dir.FullName,
                new Dictionary<string, byte[]> { ["Synthetic.dll"] = WriteModule(lifted.Module) },
                "target", "mode", NullDiagnosticSink.Instance);
            Assert.True(report.MethodKeyCollisions >= 1);
            Assert.Equal(0, report.UnmeasuredAssemblies);
            var assembly = Assert.Single(report.Assemblies);
            Assert.True(assembly.Measured);
            Assert.Equal(0, assembly.MatchedMethods);
            Assert.Equal(0, report.StrictScore);
        }
        finally { dir.Delete(true); }
    }
}
