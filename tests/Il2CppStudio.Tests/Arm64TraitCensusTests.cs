using AsmArm64;
using Il2CppStudio.Core.Lifting.Arm64;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic AAPCS64 trait-census fixtures only: hand-encoded A64 words and
/// hand-built trait statistics. No real binaries. The distinctions under
/// test are the honesty ones: a trait conjunction never names a helper on
/// its own, ambiguous singleton contenders decline, an FP argument vetoes
/// kinds that take none, and a body-shape anchor vetoes trait evidence.
/// </summary>
public sealed class Arm64TraitCensusTests
{
    private static List<Arm64Insn> Insns(params uint[] words) =>
        words.Select((w, i) => new Arm64Insn(0x1000 + (ulong)(4 * i), Arm64Instruction.Decode(w))).ToList();

    private static Arm64CallSiteStats Extract(params uint[] words)
    {
        var insns = Insns(words);
        var call = insns.FindIndex(x => x.Ins.Mnemonic == Arm64Mnemonic.BL);
        Assert.True(call >= 0);
        var s = new Arm64CallSiteStats { Sites = 1 };
        Arm64TraitCensus.ExtractTraits(insns, call, s);
        return s;
    }

    [Fact]
    public void GlobalLoadIntoX0AndResultDerefAreRecorded()
    {
        // adrp x0, #0; ldr x0, [x0, #0]; bl +16; ldr x2, [x0, #16]; ret
        var s = Extract(0x90000000u, 0xF9400000u, 0x94000004u, 0xF9400802u, 0xD65F03C0u);
        Assert.Equal(1, s.X0FromGlobalLoad);
        Assert.Equal(1, s.ResultUsedAfter);
        Assert.Equal(1, s.ResultDerefAfter);
        Assert.Equal(0, s.ResultDiscarded);
    }

    [Fact]
    public void GlobalAddressIntoX0IsNotAGlobalLoad()
    {
        // adrp x0, #0; add x0, x0, #16; bl +16; ret
        var s = Extract(0x90000000u, 0x91004000u, 0x94000004u, 0xD65F03C0u);
        Assert.Equal(1, s.X0GlobalAddress);
        Assert.Equal(0, s.X0FromGlobalLoad);
        Assert.Equal(1, s.ResultDiscarded);
    }

    [Fact]
    public void StoreBeforeAndGuardBeforeAreRecorded()
    {
        // cbz x0, +8; str x1, [x2, #16]; bl +16; ret
        var s = Extract(0xB4000040u, 0xF9000841u, 0x94000004u, 0xD65F03C0u);
        Assert.Equal(1, s.GuardBefore);
        Assert.Equal(1, s.StoreBefore);
    }

    [Fact]
    public void FpArgumentAndConstArgumentAreRecorded()
    {
        // fadd s0, s1, s2; mov x1, #5; bl +16; ret
        var s = Extract(0x1E222820u, 0xD28000A1u, 0x94000004u, 0xD65F03C0u);
        Assert.Equal(1, s.FpArgBefore);
        Assert.Equal(1, s.X1Const);
        Assert.Equal(1, s.X1SetBefore);
    }

    private static Arm64CallSiteStats Stats(int sites, Action<Arm64CallSiteStats> fill)
    {
        var s = new Arm64CallSiteStats { Sites = sites };
        s.Callers.Add(1);
        s.Callers.Add(2);
        fill(s);
        return s;
    }

    [Fact]
    public void SingletonWinnerNeedsMarginOverRunnerUp()
    {
        var stats = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(100, s => { s.StoreBefore = 100; s.ResultDiscarded = 100; }),
            [0x3000] = Stats(10, s => { s.StoreBefore = 10; s.ResultDiscarded = 10; }),
        };
        var candidates = Arm64TraitCensus.ClassifyAll(stats);
        var winner = Assert.Single(candidates, c => c.Kind == RuntimeHelperKind.WriteBarrier && !c.Ambiguous);
        Assert.Equal(0x2000UL, winner.Va);
        Assert.True(winner.Singleton);
    }

    [Fact]
    public void AmbiguousSingletonContendersDecline()
    {
        var stats = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(100, s => { s.StoreBefore = 100; s.ResultDiscarded = 100; }),
            [0x3000] = Stats(50, s => { s.StoreBefore = 50; s.ResultDiscarded = 50; }),
        };
        var candidates = Arm64TraitCensus.ClassifyAll(stats);
        Assert.All(candidates.Where(c => c.Kind == RuntimeHelperKind.WriteBarrier),
            c => Assert.True(c.Ambiguous));
    }

    [Fact]
    public void FpArgumentVetoesBarrierCandidate()
    {
        var stats = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(100, s => { s.StoreBefore = 100; s.ResultDiscarded = 100; s.FpArgBefore = 100; }),
        };
        Assert.DoesNotContain(Arm64TraitCensus.ClassifyAll(stats),
            c => c.Kind == RuntimeHelperKind.WriteBarrier);
    }

    [Fact]
    public void AnchorNamingAnotherKindVetoesCandidate()
    {
        var stats = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(100, s => { s.X0FromGlobalLoad = 100; s.X0FromLoad = 100; s.ResultUsedAfter = 100; }),
        };
        var candidates = Arm64TraitCensus.ClassifyAll(stats,
            va => va == 0x2000 ? RuntimeHelperKind.ClassInit : RuntimeHelperKind.Unknown);
        Assert.DoesNotContain(candidates, c => c.Va == 0x2000);
    }

    [Fact]
    public void CastFamilyIsNeverSingleton()
    {
        var stats = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(100, s => { s.X1FromGlobalLoad = 100; s.ResultUsedAfter = 100; }),
        };
        var candidate = Assert.Single(Arm64TraitCensus.ClassifyAll(stats));
        Assert.Equal(RuntimeHelperKind.Cast, candidate.Kind);
        Assert.False(candidate.Singleton);
        Assert.False(candidate.Ambiguous);
    }

    [Fact]
    public void TooFewSitesOrCallersDecline()
    {
        var few = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(3, s => { s.StoreBefore = 3; s.ResultDiscarded = 3; }),
        };
        Assert.Empty(Arm64TraitCensus.ClassifyAll(few));

        var oneCaller = Stats(100, s => { s.StoreBefore = 100; s.ResultDiscarded = 100; });
        oneCaller.Callers.Remove(2);
        Assert.Empty(Arm64TraitCensus.ClassifyAll(
            new Dictionary<ulong, Arm64CallSiteStats> { [0x2000] = oneCaller }));
    }

    [Fact]
    public void AllocationBodyShapeNeedsSizeCallKlassStoreAndReturn()
    {
        // ldr x23, [x0]; ldrsw x21, [x23, #248]; bl +16;
        // str x23, [x22], #16; ret
        var insns = Insns(0xF9400017u, 0xB980FAF5u, 0x94000004u, 0xF80106D7u, 0xD65F03C0u);
        Assert.True(Arm64TraitCensus.AllocationShape(insns));
        // Without the allocator call the same stores decline.
        var noCall = Insns(0xF9400017u, 0xB980FAF5u, 0xF80106D7u, 0xD65F03C0u);
        Assert.False(Arm64TraitCensus.AllocationShape(noCall));
    }

    [Fact]
    public void NoreturnBodyShapeDeclinesGuardHelperThatReturns()
    {
        // bl +16; brk #0  (no return)
        Assert.True(Arm64TraitCensus.NoreturnShape(Insns(0x94000004u, 0xD4200000u)));
        // cbz x0, +8; ret; brk #0 — fast path returns, so not noreturn
        // however throw-like its guarded call sites look.
        Assert.False(Arm64TraitCensus.NoreturnShape(
            Insns(0xB4000040u, 0xD65F03C0u, 0xD4200000u)));
    }

    [Fact]
    public void CastBodyShapeNeedsKlassHierarchyCompareAndReturn()
    {
        // ldr x8, [x0]; ldr x9, [x8, #200]; cmp x9, x1; b.ne +8; ret
        var insns = Insns(0xF9400008u, 0xF9406409u, 0xEB01013Fu, 0x54000041u, 0xD65F03C0u);
        Assert.True(Arm64TraitCensus.CastShape(insns));
        Assert.False(Arm64TraitCensus.CastShape(Insns(0xF9400008u, 0xD65F03C0u)));
    }

    [Fact]
    public void BodyProvenCandidatesSeedButTraitOnlyFamilyDoesNot()
    {
        var stats = new Dictionary<ulong, Arm64CallSiteStats>
        {
            [0x2000] = Stats(100, s => { s.ResultGuardedAfter = 90; }),
            [0x3000] = Stats(100, s => { s.ResultGuardedAfter = 10; }),
        };
        var result = new Arm64TraitCensusResult(
            stats,
            [
                new(0x2000, RuntimeHelperKind.Cast, "e", 100, false, false, BodyProven: true),
                new(0x3000, RuntimeHelperKind.Cast, "e", 100, false, false, BodyProven: true),
                new(0x4000, RuntimeHelperKind.ThrowHelper, "e", 100, false, false),
                new(0x5000, RuntimeHelperKind.ObjectNew, "e", 100, false, true, BodyProven: true),
            ],
            400, 300, 0, 0);
        var seeds = Arm64TraitCensus.ElisionSeeds(result);
        Assert.Equal(Arm64HelperKind.IsInst, seeds[0x2000]);
        Assert.Equal(Arm64HelperKind.Cast, seeds[0x3000]);
        Assert.False(seeds.ContainsKey(0x4000));
        Assert.False(seeds.ContainsKey(0x5000));
    }

    [Fact]
    public void ElisionSeedsOnlySingletonOrBodyProven()
    {
        var result = new Arm64TraitCensusResult(
            new Dictionary<ulong, Arm64CallSiteStats>(),
            [
                new(0x2000, RuntimeHelperKind.WriteBarrier, "e", 100, true, false),
                new(0x3000, RuntimeHelperKind.ClassInit, "e", 100, true, false),
                new(0x4000, RuntimeHelperKind.ObjectNew, "e", 100, true, false),
                new(0x5000, RuntimeHelperKind.ThrowHelper, "e", 100, false, false),
                new(0x6000, RuntimeHelperKind.WriteBarrier, "e", 100, true, true),
                new(0x7000, RuntimeHelperKind.ClassInit, "e", 100, true, false, AnchorConflict: true),
            ],
            600, 200, 0, 0);
        var seeds = Arm64TraitCensus.ElisionSeeds(result);
        Assert.Equal(3, seeds.Count);
        Assert.Equal(Arm64HelperKind.WriteBarrier, seeds[0x2000]);
        Assert.Equal(Arm64HelperKind.ClassInit, seeds[0x3000]);
        Assert.Equal(Arm64HelperKind.ObjectNew, seeds[0x4000]);
    }
}
