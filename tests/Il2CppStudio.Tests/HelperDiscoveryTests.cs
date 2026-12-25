using Iced.Intel;
using Il2CppStudio.Core.Lifting.Runtime;
using Il2CppStudio.Core.Provenance;

namespace Il2CppStudio.Tests;

/// <summary>
/// Synthetic role-discovery fixtures (generic shapes only): per-role positives, one-obligation
/// violations that must decline, ambiguity ties, and precision/recall over the labelled set.
/// </summary>
public class HelperDiscoveryTests
{
    private static HelperDiscovery Score(CallSiteStats stats, HelperBodyFacts? facts = null) =>
        HelperDiscoveryScorer.Score(0x1000, stats, facts ?? new HelperBodyFacts());

    [Fact]
    public void AnchorIdentifiesRole()
    {
        var d = Score(new CallSiteStats { Sites = 40, RaxUsedAfter = 40 },
            new HelperBodyFacts(RuntimeHelperKind.StringNew, "anchor-api"));
        Assert.Equal(HelperDiscoveryStatus.Identified, d.Status);
        Assert.Equal(RuntimeHelperKind.StringNew, d.Role);
        Assert.Null(d.ReasonCode);
    }

    [Fact]
    public void WriteBarrierShapeIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 100, WriteBarrierShape = 95, RaxUsedAfter = 2 });
        Assert.Equal(RuntimeHelperKind.WriteBarrier, d.Role);
    }

    [Fact]
    public void WriteBarrierMinorityShapeDeclines()
    {
        var d = Score(new CallSiteStats { Sites = 100, WriteBarrierShape = 20, RaxUsedAfter = 2 });
        Assert.NotEqual(RuntimeHelperKind.WriteBarrier, d.Role);
        Assert.Equal(HelperDiscoveryStatus.InsufficientEvidence, d.Status);
        Assert.Equal(LedgerReasonCodes.HelperRoleInsufficientEvidence, d.ReasonCode);
    }

    [Fact]
    public void MetadataInitStrongLeaIgnoredResultIdentifies()
    {
        // Scanner window misses the lea at a minority of sites; ignored result separates it
        // from an assignability check with the same argument shape.
        var d = Score(new CallSiteStats { Sites = 1000, RcxLeaUsage = 740, RaxUsedAfter = 5 });
        Assert.Equal(RuntimeHelperKind.MetadataInit, d.Role);
    }

    [Fact]
    public void MetadataInitUsedResultDeclines()
    {
        var d = Score(new CallSiteStats { Sites = 1000, RcxLeaUsage = 920, RaxUsedAfter = 990 });
        Assert.NotEqual(RuntimeHelperKind.MetadataInit, d.Role);
    }

    [Fact]
    public void ClassInitGateBodyIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 900, RcxLeaUsage = 650, RaxUsedAfter = 0 },
            new HelperBodyFacts(ClassInitGate: true));
        Assert.Equal(RuntimeHelperKind.ClassInit, d.Role);
    }

    [Fact]
    public void IsInstBodyProofBeatsCastStatistics()
    {
        // TypeInfo argument visible at only a minority of sites, but the body returns
        // object-or-null: isinst, never castclass.
        var d = Score(new CallSiteStats { Sites = 1000, RdxFromTypeInfo = 420, RaxUsedAfter = 990 },
            new HelperBodyFacts(IsInstBody: true));
        Assert.Equal(RuntimeHelperKind.IsInst, d.Role);
    }

    [Fact]
    public void CastStatisticsWithoutBodyProofDeclineAmbiguous()
    {
        // Castclass and isinst share the TypeInfo-argument/result-used shape; only the body
        // proof (returns object-or-null vs throws) separates them. Statistics alone decline.
        var d = Score(new CallSiteStats { Sites = 100, RdxFromTypeInfo = 90, RaxUsedAfter = 95 });
        Assert.Equal(HelperDiscoveryStatus.Ambiguous, d.Status);
        Assert.Equal(RuntimeHelperKind.Unknown, d.Role);
    }

    [Fact]
    public void TypeInfoArgAloneIsAmbiguousBetweenCastAndIsInstShapes()
    {
        // Majority TypeInfo + used result, no body proof: cast scores ahead of the
        // non-discriminating isinst candidate but within the margin at this ratio.
        var d = Score(new CallSiteStats { Sites = 100, RdxFromTypeInfo = 55, RaxUsedAfter = 90 });
        Assert.Equal(HelperDiscoveryStatus.Ambiguous, d.Status);
        Assert.Equal(LedgerReasonCodes.HelperRoleAmbiguous, d.ReasonCode);
        Assert.Equal(RuntimeHelperKind.Unknown, d.Role);
    }

    [Fact]
    public void RuntimeTypeArgIsAmbiguousWithoutAnchor()
    {
        var d = Score(new CallSiteStats { Sites = 100, RcxFromIl2CppType = 90, RaxUsedAfter = 95 });
        Assert.Equal(HelperDiscoveryStatus.Ambiguous, d.Status);
        Assert.Contains(d.Candidates, c => c.Role == RuntimeHelperKind.TypeObject);
        Assert.Contains(d.Candidates, c => c.Role == RuntimeHelperKind.ClassFromType);
    }

    [Fact]
    public void RuntimeTypeArgWithAnchorIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 100, RcxFromIl2CppType = 90, RaxUsedAfter = 95 },
            new HelperBodyFacts(RuntimeHelperKind.TypeObject, "anchor-api"));
        Assert.Equal(RuntimeHelperKind.TypeObject, d.Role);
    }

    [Fact]
    public void StringInternShapeIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 100, RcxFromStringLiteral = 90, RaxUsedAfter = 95 });
        Assert.Equal(RuntimeHelperKind.StringIntern, d.Role);
    }

    [Fact]
    public void ObjectNewShapeIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 100, RcxFromTypeInfo = 95, RaxUsedAfter = 98 });
        Assert.Equal(RuntimeHelperKind.ObjectNew, d.Role);
    }

    [Fact]
    public void TrapFollowedIdentifiesThrowHelper()
    {
        var d = Score(new CallSiteStats { Sites = 100, FollowedByTrap = 95, FollowedByInt3 = 95, RaxUsedAfter = 0 });
        Assert.Equal(RuntimeHelperKind.ThrowHelper, d.Role);
    }

    [Fact]
    public void TrapFollowedWithArgIdentifiesRaise()
    {
        var d = Score(new CallSiteStats
        {
            Sites = 100, FollowedByTrap = 95, FollowedByInt3 = 95, RaxUsedAfter = 0, RcxSetJustBefore = 90,
        });
        Assert.Equal(RuntimeHelperKind.Raise, d.Role);
    }

    [Fact]
    public void ExceptionFactoryByNextCallIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 50, RaxUsedAfter = 50 },
            new HelperBodyFacts(NextCallRaiseRatio: 0.95));
        Assert.Equal(RuntimeHelperKind.ExceptionFactory, d.Role);
    }

    [Fact]
    public void InterfaceLookupByIndirectCallIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 50, FollowedByIndirectCallAtRax = 45, RaxUsedAfter = 50 });
        Assert.Equal(RuntimeHelperKind.InterfaceLookup, d.Role);
    }

    [Fact]
    public void MemZeroShapeIdentifies()
    {
        var d = Score(new CallSiteStats { Sites = 50, MemZeroShape = 48, RaxUsedAfter = 10 });
        Assert.Equal(RuntimeHelperKind.MemZero, d.Role);
    }

    [Fact]
    public void SingleSiteIsNotEvidence()
    {
        var d = Score(new CallSiteStats { Sites = 1, WriteBarrierShape = 1 });
        Assert.Equal(HelperDiscoveryStatus.InsufficientEvidence, d.Status);
    }

    [Fact]
    public void UnrelatedShapeDeclinesInsufficient()
    {
        var d = Score(new CallSiteStats { Sites = 500, RcxSetJustBefore = 480, RaxUsedAfter = 300 });
        Assert.Equal(HelperDiscoveryStatus.InsufficientEvidence, d.Status);
        Assert.Equal(RuntimeHelperKind.Unknown, d.Role);
    }

    [Fact]
    public void ClassInitGateShapeRequiresProvenTarget()
    {
        // cmp dword [rcx+0E4h],0 ; je +8 ; ret
        byte[] gate = [0x83, 0xB9, 0xE4, 0x00, 0x00, 0x00, 0x00, 0x74, 0x01, 0xC3, 0x90];
        var instructions = Decode(gate, 0x1000);
        Assert.True(RuntimeHelperMap.IsClassInitGate(instructions, _ => true));
        Assert.False(RuntimeHelperMap.IsClassInitGate(instructions, _ => false));
    }

    [Fact]
    public void ClassInitGateRejectsNonGateShapes()
    {
        // cmp dword [rcx+0E4h],1 ; je +8 ; ret — flag compared against non-zero is not the gate.
        byte[] notGate = [0x83, 0xB9, 0xE4, 0x00, 0x00, 0x00, 0x01, 0x74, 0x01, 0xC3, 0x90];
        Assert.False(RuntimeHelperMap.IsClassInitGate(Decode(notGate, 0x1000), _ => true));
        // test rcx,rcx ; je +8 ; ret — null check, not class init.
        byte[] nullCheck = [0x48, 0x85, 0xC9, 0x74, 0x01, 0xC3, 0x90];
        Assert.False(RuntimeHelperMap.IsClassInitGate(Decode(nullCheck, 0x1000), _ => true));
    }

    [Fact]
    public void MemoryBarrierBodyRequiresExactLockedOr()
    {
        // lock or dword [rsp],0 ; ret
        Assert.True(RuntimeHelperMap.IsMemoryBarrierInstructions(
            Decode([0xF0, 0x83, 0x0C, 0x24, 0x00, 0xC3, 0xCC], 0x1000)));
        // or dword [rsp],0 ; ret — no lock prefix is not a full barrier.
        Assert.False(RuntimeHelperMap.IsMemoryBarrierInstructions(
            Decode([0x83, 0x0C, 0x24, 0x00, 0xC3], 0x1000)));
        // lock or dword [rcx],0 ; ret — barrier on a caller address, not the stack slot.
        Assert.False(RuntimeHelperMap.IsMemoryBarrierInstructions(
            Decode([0xF0, 0x83, 0x09, 0x00, 0xC3], 0x1000)));
    }

    [Fact]
    public void NullWrapperRequiresProvenTailTarget()
    {
        // test rcx,rcx; jne +5; xor eax,eax; ret; jmp proven(0x2000)
        byte[] wrapper = [0x48, 0x85, 0xC9, 0x75, 0x03, 0x33, 0xC0, 0xC3,
            0xE9, 0xF3, 0x0F, 0x00, 0x00];
        var instructions = Decode(wrapper, 0x1000);
        Assert.True(RuntimeHelperMap.IsNullWrapperInstructions(instructions, va => va == 0x2000));
        Assert.False(RuntimeHelperMap.IsNullWrapperInstructions(instructions, _ => false));
        // test rdx,rdx variant: wrong argument register declines.
        byte[] wrongArg = [0x48, 0x85, 0xD2, 0x75, 0x03, 0x33, 0xC0, 0xC3,
            0xE9, 0xF3, 0x0F, 0x00, 0x00];
        Assert.False(RuntimeHelperMap.IsNullWrapperInstructions(
            Decode(wrongArg, 0x1000), va => va == 0x2000));
    }

    [Fact]
    public void MemsetBroadcastBodyVetoesHeaderReadingClear()
    {
        // mov r11,rcx; movzx edx,dl; cmp r8,10h; ret
        Assert.True(RuntimeHelperMap.IsMemsetBroadcastBody(Decode(
            [0x4C, 0x8B, 0xD9, 0x0F, 0xB6, 0xD2, 0x49, 0x83, 0xF8, 0x10, 0xC3], 0x1000)));
        // mov rax,[rcx+18h]; movzx edx,dl; ret — header read contradicts memset.
        Assert.False(RuntimeHelperMap.IsMemsetBroadcastBody(Decode(
            [0x48, 0x8B, 0x41, 0x18, 0x0F, 0xB6, 0xD2, 0xC3], 0x1000)));
        // No byte broadcast at all.
        Assert.False(RuntimeHelperMap.IsMemsetBroadcastBody(Decode(
            [0x48, 0x8B, 0xC1, 0xC3], 0x1000)));
    }

    [Fact]
    public void UsePatternSingletonRequiresScaleAndMargin()
    {
        // Clear winner at scale.
        Assert.Equal(0x1000UL, UsePatternRules.SingletonWinner(
            [(0x1000, 400), (0x2000, 50)], minEvidence: 50, margin: 4));
        // Below the evidence floor declines even with no runner-up.
        Assert.Null(UsePatternRules.SingletonWinner(
            [(0x1000, 49)], minEvidence: 50, margin: 4));
        // A runner-up inside the margin declines: two plausible carriers, no guess.
        Assert.Null(UsePatternRules.SingletonWinner(
            [(0x1000, 400), (0x2000, 150)], minEvidence: 50, margin: 4));
        // Exact tie declines.
        Assert.Null(UsePatternRules.SingletonWinner(
            [(0x1000, 100), (0x2000, 100)], minEvidence: 10, margin: 3));
        // No evidence at all declines.
        Assert.Null(UsePatternRules.SingletonWinner(
            [(0x1000, 0)], minEvidence: 10, margin: 3));
    }

    [Fact]
    public void MetadataInitializerRequiresPurityAtScale()
    {
        Assert.True(UsePatternRules.MetadataInitializerAccepted(95, 100));
        Assert.True(UsePatternRules.MetadataInitializerAccepted(10, 11));
        // Below the site floor.
        Assert.False(UsePatternRules.MetadataInitializerAccepted(9, 9));
        // Slot-address form is only part of its use: some other helper family.
        Assert.False(UsePatternRules.MetadataInitializerAccepted(80, 100));
    }

    [Fact]
    public void GuardTrapFallthroughForms()
    {
        // test rcx,rcx; jne +7 (over call+trap); call 0x2000; int3; ret
        var nullFallthrough = Decode(
            [0x48, 0x85, 0xC9, 0x75, 0x06, 0xE8, 0xF6, 0x0F, 0x00, 0x00, 0xCC, 0xC3], 0x1000);
        Assert.True(CallSiteScanner.IsGuardTrap(nullFallthrough, 2, null, nullGuard: true));
        Assert.False(CallSiteScanner.IsGuardTrap(nullFallthrough, 2, null, nullGuard: false));

        // cmp rdx,[rcx+18h]; jb +7 (over call+trap); call 0x2000; int3; ret
        var boundsFallthrough = Decode(
            [0x48, 0x3B, 0x51, 0x18, 0x72, 0x06, 0xE8, 0xF4, 0x0F, 0x00, 0x00, 0xCC, 0xC3], 0x1000);
        Assert.True(CallSiteScanner.IsGuardTrap(boundsFallthrough, 2, null, nullGuard: false));
        Assert.False(CallSiteScanner.IsGuardTrap(boundsFallthrough, 2, null, nullGuard: true));

        // cmp rdx,[rcx+20h] — a different field offset is not the array length.
        var wrongOffset = Decode(
            [0x48, 0x3B, 0x51, 0x20, 0x72, 0x06, 0xE8, 0xF4, 0x0F, 0x00, 0x00, 0xCC, 0xC3], 0x1000);
        Assert.False(CallSiteScanner.IsGuardTrap(wrongOffset, 2, null, nullGuard: false));

        // test rcx,rcx; je +7 — branching to the pass block while falling into the trap
        // inverts the guard: the trap runs when the check passes, not a guard thrower.
        var inverted = Decode(
            [0x48, 0x85, 0xC9, 0x74, 0x06, 0xE8, 0xF6, 0x0F, 0x00, 0x00, 0xCC, 0xC3], 0x1000);
        Assert.False(CallSiteScanner.IsGuardTrap(inverted, 2, null, nullGuard: true));

        // No trap byte behind the call: noreturn is unproven, decline.
        var noTrap = Decode(
            [0x48, 0x85, 0xC9, 0x75, 0x06, 0xE8, 0xF6, 0x0F, 0x00, 0x00, 0x90, 0xC3], 0x1000);
        Assert.False(CallSiteScanner.IsGuardTrap(noTrap, 2, null, nullGuard: true));
    }

    [Fact]
    public void GuardTrapOutOfLineForm()
    {
        // test rcx,rcx; je trap; ret; trap: call 0x2000; int3
        var ins = Decode(
            [0x48, 0x85, 0xC9, 0x74, 0x01, 0xC3, 0xE8, 0xF5, 0x0F, 0x00, 0x00, 0xCC], 0x1000);
        var origins = new Dictionary<ulong, List<int>> { [ins[3].IP] = [1] };
        Assert.True(CallSiteScanner.IsGuardTrap(ins, 3, origins, nullGuard: true));
        // Without the branch origin the out-of-line trap is unattributed.
        Assert.False(CallSiteScanner.IsGuardTrap(ins, 3, null, nullGuard: true));
        // A bounds branch into the same trap does not make it a null guard.
        Assert.False(CallSiteScanner.IsGuardTrap(ins, 3, origins, nullGuard: false));
    }

    private static List<Instruction> Decode(byte[] code, ulong va)
    {
        var decoder = Decoder.Create(64, new ByteArrayCodeReader(code), va);
        var list = new List<Instruction>();
        while (decoder.IP < va + (ulong)code.Length)
        {
            decoder.Decode(out var ins);
            if (ins.IsInvalid) break;
            list.Add(ins);
        }
        return list;
    }

    /// <summary>
    /// Labelled synthetic corpus: precision = correct identifications / identifications made,
    /// recall = correct identifications / labelled positives. Declines on positives count
    /// against recall, never against precision — declining is safe, guessing is not.
    /// </summary>
    [Fact]
    public void SyntheticCorpusPrecisionAndRecall()
    {
        (RuntimeHelperKind Expected, CallSiteStats Stats, HelperBodyFacts Facts)[] corpus =
        [
            (RuntimeHelperKind.WriteBarrier, new() { Sites = 200, WriteBarrierShape = 190, RaxUsedAfter = 4 }, new()),
            (RuntimeHelperKind.MetadataInit, new() { Sites = 2000, RcxLeaUsage = 1500, RaxUsedAfter = 10 }, new()),
            (RuntimeHelperKind.ClassInit, new() { Sites = 900, RcxLeaUsage = 650 }, new(ClassInitGate: true)),
            (RuntimeHelperKind.IsInst, new() { Sites = 1000, RdxFromTypeInfo = 420, RaxUsedAfter = 990 }, new(IsInstBody: true)),
            (RuntimeHelperKind.ObjectNew, new() { Sites = 100, RcxFromTypeInfo = 95, RaxUsedAfter = 98 }, new()),
            (RuntimeHelperKind.StringIntern, new() { Sites = 100, RcxFromStringLiteral = 90, RaxUsedAfter = 95 }, new()),
            (RuntimeHelperKind.ThrowHelper, new() { Sites = 100, FollowedByTrap = 96, FollowedByInt3 = 96 }, new()),
            (RuntimeHelperKind.Raise, new() { Sites = 100, FollowedByTrap = 96, FollowedByInt3 = 96, RcxSetJustBefore = 92 }, new()),
            (RuntimeHelperKind.ExceptionFactory, new() { Sites = 50, RaxUsedAfter = 50 }, new(NextCallRaiseRatio: 0.95)),
            (RuntimeHelperKind.InterfaceLookup, new() { Sites = 50, FollowedByIndirectCallAtRax = 46, RaxUsedAfter = 50 }, new()),
            (RuntimeHelperKind.MemZero, new() { Sites = 50, MemZeroShape = 49, RaxUsedAfter = 10 }, new()),
            (RuntimeHelperKind.StringNew, new() { Sites = 40, RaxUsedAfter = 40 }, new(RuntimeHelperKind.StringNew, "anchor-api")),
            (RuntimeHelperKind.TypeObject, new() { Sites = 40, RcxFromIl2CppType = 38, RaxUsedAfter = 40 }, new(RuntimeHelperKind.TypeObject, "anchor-api")),
            (RuntimeHelperKind.MonitorEnter, new() { Sites = 40, RaxUsedAfter = 0 }, new(RuntimeHelperKind.MonitorEnter, "anchor-api")),
            // Negatives: expected Unknown (decline), one obligation violated each.
            (RuntimeHelperKind.Unknown, new() { Sites = 100, WriteBarrierShape = 20, RaxUsedAfter = 2 }, new()),
            (RuntimeHelperKind.Unknown, new() { Sites = 1000, RcxLeaUsage = 920, RaxUsedAfter = 990 }, new()),
            (RuntimeHelperKind.Unknown, new() { Sites = 100, RcxFromIl2CppType = 90, RaxUsedAfter = 95 }, new()),
            (RuntimeHelperKind.Unknown, new() { Sites = 500, RcxSetJustBefore = 480, RaxUsedAfter = 300 }, new()),
            (RuntimeHelperKind.Unknown, new() { Sites = 1, WriteBarrierShape = 1 }, new()),
            (RuntimeHelperKind.Unknown, new() { Sites = 100, RdxFromTypeInfo = 92, RaxUsedAfter = 96 }, new()),
        ];
        var identified = 0;
        var correct = 0;
        var positives = corpus.Count(c => c.Expected != RuntimeHelperKind.Unknown);
        foreach (var (expected, stats, facts) in corpus)
        {
            var d = HelperDiscoveryScorer.Score(0x1000, stats, facts);
            if (d.Status == HelperDiscoveryStatus.Identified)
            {
                identified++;
                if (d.Role == expected) correct++;
            }
            else
            {
                Assert.Equal(RuntimeHelperKind.Unknown, d.Role);
                Assert.NotNull(d.ReasonCode);
            }
        }
        var precision = identified == 0 ? 0 : (double)correct / identified;
        var recall = (double)correct / positives;
        Assert.Equal(1.0, precision);
        Assert.Equal(1.0, recall);
    }

    [Fact]
    public void SignatureLibrary_GeneratesMatchesAndDeclinesAmbiguity()
    {
        static Instruction[] Decode(string hex, ulong ip)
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

        // test rcx,rcx; je +1; ret; int3  -- same body at two addresses, different je target byte.
        var own = Decode("4885C97401C3CC", 0x1000);
        var otherBuild = Decode("4885C97401C3CC", 0x9000);
        var entry = HelperSignatureLibrary.Generate(
            RuntimeHelperKind.NullCheck, own, "6000.0.58f2", "x64", "synthetic own build");
        var library = new HelperSignatureLibrary([entry]);

        var match = library.Match(otherBuild, "6000.0.58f2", "x64");
        Assert.Equal(HelperSignatureMatchStatus.Matched, match.Status);
        Assert.Equal(RuntimeHelperKind.NullCheck, match.Role);
        // Version filter excludes the entry.
        Assert.Equal(HelperSignatureMatchStatus.NoMatch,
            library.Match(otherBuild, "2022.3.62f3", "x64").Status);
        // A different body does not match.
        Assert.Equal(HelperSignatureMatchStatus.NoMatch,
            library.Match(Decode("4885D27401C3CC", 0x9000)).Status);
        // Two roles with the same pattern decline as ambiguous, never guess.
        var ambiguous = new HelperSignatureLibrary(
            [entry, entry with { Role = RuntimeHelperKind.WriteBarrier }]);
        var declined = ambiguous.Match(otherBuild);
        Assert.Equal(HelperSignatureMatchStatus.Ambiguous, declined.Status);
        Assert.Equal(2, declined.Candidates.Count);
        // Round-trip serialization; foreign format rejected.
        var parsed = HelperSignatureLibrary.Parse(library.Serialize());
        Assert.NotNull(parsed);
        Assert.Equal(entry, Assert.Single(parsed!.Entries));
        Assert.Null(HelperSignatureLibrary.Parse("{\"format\":\"other\",\"version\":1,\"entries\":[]}"));
        Assert.Null(HelperSignatureLibrary.Parse("not json"));
    }
}
