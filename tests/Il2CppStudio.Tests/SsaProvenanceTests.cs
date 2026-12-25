using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Lifting.Runtime;
using Xunit;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures for the SSA provenance slice: merge rules (agree = keep,
/// disagree = decline), class-from-type helper discovery, inline compare-exchange,
/// bit test, and packed double lanes. Generic shapes only.
/// </summary>
public sealed class SsaProvenanceTests
{
    private static ModuleDefinition NewModule() =>
        new("Provenance", KnownCorLibs.SystemRuntime_v8_0_0_0);

    [Fact]
    public void ProvenanceMerge_MarkerAgreementKeepsIdentity()
    {
        var a = ValueProvenance.Of(new MarkerExpr(MarkerKind.TypeInfo, 7, "t"));
        var b = ValueProvenance.Of(new MarkerExpr(MarkerKind.TypeInfo, 7, "t"));
        var merged = ValueProvenance.Merge(a, b);
        Assert.Equal(ProvenanceKind.Marker, merged.Kind);
        Assert.Equal(7, merged.Marker!.Index);
    }

    [Fact]
    public void ProvenanceMerge_MarkerDisagreementKeepsPerArmUnion()
    {
        var a = ValueProvenance.Of(new MarkerExpr(MarkerKind.TypeInfo, 7, "t"));
        var b = ValueProvenance.Of(new MarkerExpr(MarkerKind.TypeInfo, 9, "t"));
        var merged = ValueProvenance.Merge(a, b);
        // Per-arm: both identities are retained, but no single marker is proven,
        // so single-identity consumers still decline.
        Assert.Equal(ProvenanceKind.Union, merged.Kind);
        Assert.Null(merged.Marker);
        Assert.Equal(2, merged.ProvenArms.Count);
        Assert.False(merged.IsRefLike);
    }

    [Fact]
    public void ProvenanceMerge_KlassFromDifferentReceiversDeclines()
    {
        var module = NewModule();
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, module.CorLibTypeFactory);
        var recvA = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Object));
        var recvB = new LocalExpr(regs.NewLocal(module.CorLibTypeFactory.Object));
        var a = ValueProvenance.Of(new MarkerExpr(MarkerKind.Klass, 3, "k", recvA));
        var b = ValueProvenance.Of(new MarkerExpr(MarkerKind.Klass, 3, "k", recvB));
        var merged = ValueProvenance.Merge(a, b);
        Assert.Equal(ProvenanceKind.Union, merged.Kind);
        Assert.Null(merged.Marker);
    }

    [Fact]
    public void ProvenanceMerge_RefNullAndObjectJoins()
    {
        var module = NewModule();
        var f = module.CorLibTypeFactory;
        var str = new ValueProvenance(ProvenanceKind.RefType, Type: f.String);
        var obj = new ValueProvenance(ProvenanceKind.RefType, Type: f.Object);
        var nul = new ValueProvenance(ProvenanceKind.Null);
        Assert.Equal(f.String, ValueProvenance.Merge(str, nul).Type);
        Assert.Equal(f.Object, ValueProvenance.Merge(str, obj).Type);
        var refOrScalar = ValueProvenance.Merge(str,
            new ValueProvenance(ProvenanceKind.Scalar, Scalar: ValueKind.I8));
        Assert.Equal(ProvenanceKind.Union, refOrScalar.Kind);
        Assert.False(refOrScalar.IsRefLike);
        Assert.Null(refOrScalar.CommonRefType);
    }

    [Fact]
    public void ProvenanceMerge_ScalarWidthMixDeclines()
    {
        var i4 = new ValueProvenance(ProvenanceKind.Scalar, Scalar: ValueKind.I4);
        var i8 = new ValueProvenance(ProvenanceKind.Scalar, Scalar: ValueKind.I8);
        Assert.Equal(ValueKind.I8, ValueProvenance.Merge(i8, i8).Scalar);
        // Width mix stays a per-arm union, never a guessed width.
        Assert.Equal(ProvenanceKind.Union, ValueProvenance.Merge(i4, i8).Kind);
        // An unproven arm poisons the join.
        Assert.True(ValueProvenance.Merge(i8, ValueProvenance.Unknown).IsUnknown);
        // Zero joins a scalar as a proven scalar value.
        var nul = new ValueProvenance(ProvenanceKind.Null);
        Assert.Equal(ValueKind.I8, ValueProvenance.Merge(i8, nul).Scalar);
    }

    [Fact]
    public void ClassFromType_KlassUseAndConstFlagIdentifies()
    {
        var d = HelperDiscoveryScorer.Score(0x1000, new CallSiteStats
        {
            Sites = 200, RcxFromIl2CppType = 180, RdxConst = 190,
            ResultKlassUse = 170, ResultByvalUse = 160, RaxUsedAfter = 10,
        }, new HelperBodyFacts());
        Assert.Equal(HelperDiscoveryStatus.Identified, d.Status);
        Assert.Equal(RuntimeHelperKind.ClassFromType, d.Role);
    }

    [Fact]
    public void ClassFromType_MissingConstFlagDeclines()
    {
        var d = HelperDiscoveryScorer.Score(0x1000, new CallSiteStats
        {
            Sites = 200, RcxFromIl2CppType = 180, RdxConst = 0,
            ResultKlassUse = 170, ResultByvalUse = 160, RaxUsedAfter = 190,
        }, new HelperBodyFacts());
        Assert.NotEqual(RuntimeHelperKind.ClassFromType, d.Role);
    }

    [Fact]
    public void ClassFromType_MissingKlassUseStaysAmbiguous()
    {
        var d = HelperDiscoveryScorer.Score(0x1000, new CallSiteStats
        {
            Sites = 200, RcxFromIl2CppType = 180, RdxConst = 190,
            ResultKlassUse = 0, RaxUsedAfter = 190,
        }, new HelperBodyFacts());
        Assert.NotEqual(RuntimeHelperKind.ClassFromType, d.Role);
    }

    private static (ModuleDefinition Module, CilMethodBody Body, RegisterTracker Regs,
        OperandReader Reader, OperandWriter Writer, EmitContext Ctx) NewFixture()
    {
        var module = NewModule();
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, module.CorLibTypeFactory) { RspDelta = 64 };
        var slots = new StructSlotTable(regs);
        var reader = new OperandReader(regs, slots, null!, null!, module.CorLibTypeFactory);
        var writer = new OperandWriter(regs, slots, null!);
        var ctx = new EmitContext(body.Instructions, module, StubAssemblyBuilder.CreateIntrinsics(module));
        return (module, body, regs, reader, writer, ctx);
    }

    private static Instruction Decode(params byte[] code)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code));
        decoder.Decode(out var ins);
        return ins;
    }

    [Fact]
    public void CompareExchange_LockRefField_EmitsInterlockedAndZf()
    {
        var (module, body, regs, reader, writer, ctx) = NewFixture();
        var f = module.CorLibTypeFactory;
        var location = new LocalExpr(regs.NewLocal(f.String));
        var value = new LocalExpr(regs.NewLocal(f.String));
        regs.Set(Register.RCX, new AddressExpr(location));
        regs.Set(Register.RDX, value);
        regs.Set(Register.RAX, new ConstExpr(0, ValueKind.I8));
        var arith = new InstructionTranslators(regs, reader, writer, f);
        // lock cmpxchg [rcx], rdx
        Assert.True(arith.Translate(ctx, Decode(0xF0, 0x48, 0x0F, 0xB1, 0x11)));
        Assert.Contains(body.Instructions, i =>
            i.OpCode == CilOpCodes.Call && i.Operand?.ToString()?.Contains("CompareExchange") == true);
        var flags = new FlagState(FlagSource.Result, arith.LastResult, null);
        Assert.Equal(Condition.Eq, ConditionMapper.Map(flags, ConditionCode.e)!.Condition);
        Assert.Equal(Condition.Ne, ConditionMapper.Map(flags, ConditionCode.ne)!.Condition);
        Assert.Null(ConditionMapper.Map(flags, ConditionCode.b));
    }

    [Fact]
    public void CompareExchange_WithoutLockDeclines()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture();
        var f = module.CorLibTypeFactory;
        regs.Set(Register.RCX, new AddressExpr(new LocalExpr(regs.NewLocal(f.String))));
        regs.Set(Register.RDX, new LocalExpr(regs.NewLocal(f.String)));
        regs.Set(Register.RAX, new ConstExpr(0, ValueKind.I8));
        var arith = new InstructionTranslators(regs, reader, writer, f);
        Assert.False(arith.Translate(ctx, Decode(0x48, 0x0F, 0xB1, 0x11)));
    }

    [Fact]
    public void CompareExchange_UnprovenAddressDeclines()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture();
        var f = module.CorLibTypeFactory;
        regs.Set(Register.RCX, new NativeExpr("native", ValueKind.I8));
        regs.Set(Register.RDX, new LocalExpr(regs.NewLocal(f.String)));
        regs.Set(Register.RAX, new ConstExpr(0, ValueKind.I8));
        var arith = new InstructionTranslators(regs, reader, writer, f);
        Assert.False(arith.Translate(ctx, Decode(0xF0, 0x48, 0x0F, 0xB1, 0x11)));
    }

    [Fact]
    public void BitTest_CarryMapsToBitValue()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture();
        var f = module.CorLibTypeFactory;
        regs.Set(Register.RAX, new LocalExpr(regs.NewLocal(f.Int64)));
        regs.Set(Register.RDX, new ConstExpr(5, ValueKind.I4));
        var arith = new InstructionTranslators(regs, reader, writer, f);
        // bt rax, rdx
        Assert.True(arith.Translate(ctx, Decode(0x48, 0x0F, 0xA3, 0xD0)));
        var flags = new FlagState(FlagSource.Result, arith.LastResult, null);
        Assert.Equal(Condition.Gt, ConditionMapper.Map(flags, ConditionCode.b)!.Condition);
        Assert.Equal(Condition.Le, ConditionMapper.Map(flags, ConditionCode.ae)!.Condition);
        Assert.Null(ConditionMapper.Map(flags, ConditionCode.e));
    }

    [Fact]
    public void Sqrtpd_PackedDoubleLanes()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture();
        var f = module.CorLibTypeFactory;
        var idioms = new ScalarIdioms(regs, reader, writer, f, null!, null!);
        regs.Set(Register.XMM0, new PackedFloatsExpr(
            new LocalExpr(regs.NewLocal(f.Double)),
            new LocalExpr(regs.NewLocal(f.Double)), f.Double));
        // sqrtpd xmm0, xmm0
        Assert.True(idioms.TryTranslate(ctx, Decode(0x66, 0x0F, 0x51, 0xC0)));
        var result = Assert.IsType<PackedFloatsExpr>(regs.Get(Register.XMM0));
        Assert.IsType<MathCallExpr>(result.Lane0);
        Assert.IsType<MathCallExpr>(result.Lane1);
    }

    [Fact]
    public void Cvtdq2pd_PackedIntLanes()
    {
        var (module, _, regs, reader, writer, ctx) = NewFixture();
        var f = module.CorLibTypeFactory;
        var idioms = new ScalarIdioms(regs, reader, writer, f, null!, null!);
        regs.Set(Register.XMM0, new PackedIntsExpr(
            new LocalExpr(regs.NewLocal(f.Int32)),
            new LocalExpr(regs.NewLocal(f.Int32))));
        // cvtdq2pd xmm0, xmm0
        Assert.True(idioms.TryTranslate(ctx, Decode(0xF3, 0x0F, 0xE6, 0xC0)));
        var result = Assert.IsType<PackedFloatsExpr>(regs.Get(Register.XMM0));
        Assert.IsType<ConvExpr>(result.Lane0);
        Assert.IsType<ConvExpr>(result.Lane1);
    }
}
