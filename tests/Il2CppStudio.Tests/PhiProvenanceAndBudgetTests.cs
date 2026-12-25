using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Lifting;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic fixtures: per-arm phi-merge provenance (merged
/// references/fields/stack values keep each arm's proof), the typed reference
/// view of a long spill, the per-method lift budget decline, and opt-in shape
/// counters. Generic shapes only; no sample-derived data.
/// </summary>
public sealed class PhiProvenanceAndBudgetTests
{
    private static ModuleDefinition NewModule() =>
        new("PhiProvenance", KnownCorLibs.SystemRuntime_v8_0_0_0);

    [Fact]
    public void MergedRefs_DifferingTypes_UnionWithObjectCommonType()
    {
        var f = NewModule().CorLibTypeFactory;
        var str = new ValueProvenance(ProvenanceKind.RefType, Type: f.String);
        var obj = new ValueProvenance(ProvenanceKind.RefType, Type: f.Object);
        var merged = ValueProvenance.Merge(str, obj);
        Assert.True(merged.IsRefLike);
        Assert.Equal(f.Object, merged.CommonRefType);
    }

    [Fact]
    public void MergedRefs_SiblingTypes_KeepPerArmTypes()
    {
        var module = NewModule();
        var f = module.CorLibTypeFactory;
        var str = new ValueProvenance(ProvenanceKind.RefType, Type: f.String);
        var uri = new ValueProvenance(ProvenanceKind.RefType,
            Type: new TypeReference(module, f.CorLibScope, "System", "Uri").ToTypeSignature(false));
        var merged = ValueProvenance.Merge(str, uri);
        Assert.Equal(ProvenanceKind.Union, merged.Kind);
        Assert.True(merged.IsRefLike);
        // No single type is proven for both arms; consumers get object-or-decline.
        Assert.Null(merged.CommonRefType);
        Assert.Equal(2, merged.ProvenArms.Count);
        // A null arm is retained per-arm and stays reference-like.
        var withNull = ValueProvenance.Merge(merged, new ValueProvenance(ProvenanceKind.Null));
        Assert.True(withNull.IsRefLike);
        Assert.Equal(3, withNull.ProvenArms.Count);
    }

    [Fact]
    public void MergedRefs_AgreedTypePlusNull_KeepsType()
    {
        var f = NewModule().CorLibTypeFactory;
        var str = new ValueProvenance(ProvenanceKind.RefType, Type: f.String);
        var merged = ValueProvenance.Merge(str, new ValueProvenance(ProvenanceKind.Null));
        Assert.Equal(ProvenanceKind.RefType, merged.Kind);
        Assert.Equal(f.String, merged.CommonRefType);
    }

    [Fact]
    public void RefView_LongSpillWithMergedRefArms_TypedObjectView()
    {
        var module = NewModule();
        var f = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, f);
        var spill = regs.NewLocal(f.Int64);
        var strLocal = new LocalExpr(regs.NewLocal(f.String));
        var objLocal = new LocalExpr(regs.NewLocal(f.Object));
        regs.RecordPhiProvenance(spill, [strLocal, objLocal]);
        var view = regs.ProvenanceRefView(new LocalExpr(spill));
        Assert.NotNull(view);
        Assert.Equal(ValueKind.Ref, view!.Kind);
        Assert.Equal(f.Object, view.Type);
    }

    [Fact]
    public void RefView_ScalarArmDeclines()
    {
        var module = NewModule();
        var f = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, f);
        var spill = regs.NewLocal(f.Int64);
        var strLocal = new LocalExpr(regs.NewLocal(f.String));
        var longLocal = new LocalExpr(regs.NewLocal(f.Int64));
        regs.RecordPhiProvenance(spill, [strLocal, longLocal]);
        Assert.Null(regs.ProvenanceRefView(new LocalExpr(spill)));
    }

    [Fact]
    public void RefView_UnknownArmPoisons()
    {
        var module = NewModule();
        var f = module.CorLibTypeFactory;
        var body = new CilMethodBody();
        var regs = new RegisterTracker(body, f);
        var spill = regs.NewLocal(f.Int64);
        var strLocal = new LocalExpr(regs.NewLocal(f.String));
        regs.RecordPhiProvenance(spill, [strLocal, new NativeExpr("native", ValueKind.Struct)]);
        Assert.True(regs.GetLocalProvenance(spill).IsUnknown);
        Assert.Null(regs.ProvenanceRefView(new LocalExpr(spill)));
    }

    [Fact]
    public void LiftBudget_DeclineLedgerAccountsEveryInstruction()
    {
        var ledger = LedgerBuilder.Unlifted(null, 9000,
            LedgerReasonCodes.LiftBudgetExceeded, "native body exceeds the per-method lift budget");
        Assert.Equal(9000, ledger.Accounted);
        Assert.Equal(0, ledger.Unaccounted);
        var entry = Assert.Single(ledger.Entries);
        Assert.Equal(LedgerDisposition.Unresolved, entry.Disposition);
        Assert.Equal(CensusReasonCodes.LiftBudgetExceeded, entry.ReasonCode);
    }

    [Fact]
    public void LiftBudget_DefaultAboveOrdinaryMethods_EnvOverrideShape()
    {
        Assert.True(LifterDriver.LiftBudgetInstructions == 0
            || LifterDriver.LiftBudgetInstructions >= 4096);
    }

    [Fact]
    public void ExprSizeGuard_SharedSubtreeExpansionDeclines()
    {
        // Doubling DAG: unique nodes stay small, expanded size explodes.
        Expr expr = new ConstExpr(1, ValueKind.I8);
        for (var i = 0; i < 18; i++)
            expr = new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.Add, expr, expr, ValueKind.I8);
        Assert.True(expr.ExpandedSizeCapped(1_000_000) > RegisterTracker.MaxExpandedExprNodes);
        Assert.Throws<LiftBudgetException>(() => RegisterTracker.GuardExprSize(expr));
    }

    [Fact]
    public void ExprSizeGuard_OrdinaryExpressionPasses()
    {
        var expr = new BinaryExpr(AsmResolver.PE.DotNet.Cil.CilOpCodes.Add,
            new ConstExpr(1, ValueKind.I8), new ConstExpr(2, ValueKind.I8), ValueKind.I8);
        RegisterTracker.GuardExprSize(expr); // no throw
        Assert.Equal(3, expr.ExpandedSizeCapped(100));
    }

    [Fact]
    public void ShapeCounters_DisabledByDefault_HitIsNoOp()
    {
        if (ShapeCounters.Enabled) return; // opt-in run: nothing to assert
        ShapeCounters.Clear();
        ShapeCounters.Hit("synthetic:shape");
        Assert.Empty(ShapeCounters.Snapshot());
    }
}
