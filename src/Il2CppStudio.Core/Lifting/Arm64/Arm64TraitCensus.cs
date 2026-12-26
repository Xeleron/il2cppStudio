using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Lifting.Runtime;

namespace Il2CppStudio.Core.Lifting.Arm64;

/// <summary>
/// Per-target AAPCS64 call-site trait statistics. Every counter is a site
/// fact; no single trait names a helper. Census-only: extraction and
/// candidate classification never change emission. A candidate becomes an
/// identification only in a later slice, under the two-evidence rule
/// (trait conjunction plus body shape or anchor) with wrong-role budget 0.
/// </summary>
public sealed class Arm64CallSiteStats
{
    public int Sites;
    public readonly HashSet<int> Callers = [];
    // Argument provenance in the window before the call.
    public int X0SetBefore, X1SetBefore, X0FromGlobalLoad, X1FromGlobalLoad, X0FromLoad;
    public int X0GlobalAddress, X1GlobalAddress, FpArgBefore, X1Const, X2Const;
    // Guard adjacency: zero test / bounds compare branching near the call.
    public int GuardBefore, BoundsGuardBefore, FlagLoadBefore, GuardBranchToCall, GuardBranchOverCall, GuardBranch;
    // Reference store immediately before (write-barrier shape) and the
    // field-address argument computed from the store base.
    public int StoreBefore, StoreAddressArg;
    // Result use in the window after the call.
    public int ResultUsedAfter, ResultDerefAfter, ResultDiscarded, ResultGuardedAfter;
    public int FollowedByTrap;
}

/// <summary>One trait-census candidate: a kind whose trait conjunction a target clears.</summary>
public sealed record Arm64TraitCandidate(
    ulong Va, RuntimeHelperKind Kind, string Evidence, int Sites, bool Singleton, bool Ambiguous,
    bool AnchorConflict = false, bool BodyProven = false);

/// <summary>Trait-census outcome for one binary: candidates plus anchor cross-check.</summary>
public sealed record Arm64TraitCensusResult(
    IReadOnlyDictionary<ulong, Arm64CallSiteStats> Stats,
    IReadOnlyList<Arm64TraitCandidate> Candidates,
    int TotalSites, int CandidateSites, int AnchorChecked, int WrongRole)
{
    public int CandidateKinds => Candidates.Where(c => !c.Ambiguous).Select(c => c.Kind).Distinct().Count();
}

/// <summary>
/// AAPCS64 trait extraction and kind-first candidate classification,
/// mirroring the x64 trait-census rules (singleton + margin, vetoes,
/// decline on ambiguity) with call-site shapes in x0-x7/v0-v7 instead of
/// Win64 registers. Thresholds are the Windows starting point; they are
/// not tuned to any sample.
/// </summary>
public static class Arm64TraitCensus
{
    /// <summary>Rule-set version stamp for census output determinism.</summary>
    public const string RuleSetVersion = "arm64-trait-v1";

    private const int WindowBefore = 8;
    private const int WindowAfter = 8;
    // A trait conjunction must hold at this share of a target's sites.
    private const double Share = 0.8;
    private const int MinSites = 4;
    // Singleton margin: the winner needs at least this multiple of the
    // runner-up's sites among targets clearing the same conjunction.
    private const int SingletonMargin = 4;

    /// <summary>
    /// Scans every metadata method body, records traits for each direct
    /// call target that is not itself a metadata method, classifies
    /// candidates, and cross-checks them against body-shape/symbol anchors
    /// (the existing ARM64 classifier). WrongRole counts candidates that
    /// contradict a non-Unknown anchor; the budget is 0.
    /// </summary>
    public static Arm64TraitCensusResult Scan(
        NativeSymbolizer sym, IReadOnlyDictionary<ulong, string>? symbolNames = null)
    {
        var stats = new ConcurrentDictionary<ulong, Arm64CallSiteStats>();
        var callers = sym.Map.Symbols.Values.Where(s => s.MethodSpecIndex < 0)
            .GroupBy(s => s.Va).Select(g => g.OrderBy(s => s.MethodIndex).First())
            .OrderBy(s => s.Va).ToList();
        var reader = sym.Registration.Reader;
        Parallel.ForEach(callers, caller =>
        {
            var (start, end) = sym.Map.GetFunctionBounds(caller.Va, 0x10000);
            var code = reader.Slice(start, (int)Math.Min(end - start, 0x10000UL));
            var insns = Decode(code, start);
            for (var i = 0; i < insns.Count; i++)
            {
                if (insns[i].Ins.Mnemonic != Arm64Mnemonic.BL) continue;
                var target = Arm64Lifter.BranchTarget(insns[i].Address, insns[i].Ins, 0);
                if (target == 0 || sym.Map.SymbolAt(target) is not null) continue;
                var s = stats.GetOrAdd(target, _ => new Arm64CallSiteStats());
                lock (s)
                {
                    s.Sites++;
                    s.Callers.Add(caller.MethodIndex);
                    ExtractTraits(insns, i, s);
                }
            }
        });

        var ordered = stats.OrderBy(kv => kv.Key)
            .ToDictionary(kv => kv.Key, kv => kv.Value);
        var helperCache = new ConcurrentDictionary<ulong, Arm64HelperKind>();
        RuntimeHelperKind Anchor(ulong va) => MapAnchor(
            Arm64BlockTranslator.ClassifyNativeHelper(reader, helperCache, va, symbolNames));
        // Raw trait classification first; anchors then cross-check it.
        // A candidate contradicting a body-shape/symbol anchor is a
        // wrong-role hit (budget 0) and is excluded from coverage, never
        // silently vetoed before measurement.
        var raw = ClassifyAll(ordered);
        var anchorChecked = 0;
        var wrongRole = 0;
        var candidates = new List<Arm64TraitCandidate>(raw.Count);
        foreach (var c in raw)
        {
            var anchor = Anchor(c.Va);
            // Second evidence: an ambiguous/family trait candidate is
            // identified only when its body shape independently proves the
            // same kind (allocation, noreturn, cast). Trait evidence alone
            // never seeds; a body that returns or lacks the shape declines,
            // however strong the call-site conjunction.
            var proven = (c.Ambiguous || !c.Singleton)
                && BodyProves(reader, c.Va, c.Kind, symbolNames);
            var identified = proven
                ? c with { Ambiguous = false, BodyProven = true, Evidence = c.Evidence + " + body-shape" }
                : c;
            var conflict = !identified.Ambiguous && anchor != RuntimeHelperKind.Unknown && anchor != c.Kind;
            if (!identified.Ambiguous && anchor != RuntimeHelperKind.Unknown)
            {
                anchorChecked++;
                if (conflict) wrongRole++;
            }
            candidates.Add(conflict ? identified with { AnchorConflict = true } : identified);
        }
        return new Arm64TraitCensusResult(
            ordered, candidates,
            ordered.Values.Sum(s => s.Sites),
            candidates.Where(c => !c.Ambiguous && !c.AnchorConflict)
                .GroupBy(c => c.Va).Sum(g => g.First().Sites),
            anchorChecked, wrongRole);
    }

    internal static RuntimeHelperKind MapAnchor(Arm64HelperKind kind) => kind switch
    {
        Arm64HelperKind.WriteBarrier => RuntimeHelperKind.WriteBarrier,
        Arm64HelperKind.ClassInit => RuntimeHelperKind.ClassInit,
        Arm64HelperKind.ObjectNew => RuntimeHelperKind.ObjectNew,
        Arm64HelperKind.Unbox => RuntimeHelperKind.Unbox,
        Arm64HelperKind.NoReturn => RuntimeHelperKind.ThrowHelper,
        Arm64HelperKind.ArrayCheck => RuntimeHelperKind.ArrayElementAddress,
        _ => RuntimeHelperKind.Unknown,
    };

    internal static List<Arm64Insn> Decode(ReadOnlySpan<byte> code, ulong startVa)
    {
        var list = new List<Arm64Insn>(code.Length / 4);
        for (var off = 0; off + 4 <= code.Length; off += 4)
        {
            var raw = BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(off, 4));
            if (raw == 0) break;
            var ins = Arm64Instruction.Decode(raw);
            if (ins.Id == Arm64InstructionId.Invalid) break;
            list.Add(new Arm64Insn(startVa + (ulong)off, ins));
        }
        return list;
    }

    /// <summary>Records the trait facts of one call site (insns[callIndex] is the bl).</summary>
    internal static void ExtractTraits(IReadOnlyList<Arm64Insn> insns, int callIndex, Arm64CallSiteStats s)
    {
        var defs = new List<int>();
        var reads = new List<int>();
        var adrpRegs = new HashSet<int>();
        var storeBase = -1;
        var storeSeen = false;
        bool x0GlobalLoad = false, x1GlobalLoad = false, x0GlobalAddr = false, x1GlobalAddr = false;
        bool flagLoad = false, storeAddrArg = false, guard = false, boundsGuard = false, guardToCall = false, guardOverCall = false;
        bool x0Set = false, x1Set = false, fpArg = false, x1Const = false, x2Const = false, x0Load = false;
        for (var k = Math.Max(0, callIndex - WindowBefore); k < callIndex; k++)
        {
            var ins = insns[k].Ins;
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (ins.Mnemonic == Arm64Mnemonic.ADRP && defs.Count > 0)
                adrpRegs.Add(defs[0]);
            // Global load: ldr xN, [xM, #lo12] where xM came from adrp, or a
            // literal load. Global address: add xN, xM(adrp), #lo12.
            if (ins.Mnemonic == Arm64Mnemonic.LDR && defs.Contains(0)
                && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory)
                x0Load = true;
            if (ins.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB
                && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.BaseRegister.Kind == Arm64RegisterKind.X
                && adrpRegs.Contains(((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.BaseRegister.Index)
                && defs.Count > 0)
            {
                if (defs[0] == 0) x0GlobalLoad = true;
                else if (defs[0] == 1) x1GlobalLoad = true;
                if (ins.Mnemonic == Arm64Mnemonic.LDRB) flagLoad = true;
            }
            if (ins.Mnemonic == Arm64Mnemonic.ADD && ins.OperandCount >= 3
                && ins.GetOperand(2).Kind == Arm64OperandKind.Immediate
                && reads.Count > 0 && adrpRegs.Contains(reads[0]) && defs.Count > 0)
            {
                if (defs[0] == 0) x0GlobalAddr = true;
                else if (defs[0] == 1) x1GlobalAddr = true;
                if (storeSeen && defs[0] == 0 && reads[0] == storeBase) storeAddrArg = true;
            }
            if (ins.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STP
                && ins.OperandCount >= 2
                && ins.GetOperand(ins.OperandCount - 1).Kind == Arm64OperandKind.Memory)
            {
                var acc = ((Arm64MemoryOperand)ins.GetOperand(ins.OperandCount - 1)).Accessor;
                if (acc.BaseRegister.Kind == Arm64RegisterKind.X)
                {
                    storeSeen = true;
                    storeBase = acc.BaseRegister.Index;
                }
            }
            if (ins.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ
                or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ
                || (ins.Mnemonic == Arm64Mnemonic.B && ins.OperandCount == 2))
            {
                guard = true;
                for (var oi = 0; oi < ins.OperandCount; oi++)
                {
                    if (ins.GetOperand(oi).Kind != Arm64OperandKind.Label) continue;
                    var target = Arm64Lifter.BranchTarget(insns[k].Address, ins, oi);
                    var callAddr = insns[callIndex].Address;
                    if (target <= callAddr && target + 64 >= callAddr) guardToCall = true;
                    if (target > callAddr && target <= callAddr + 64) guardOverCall = true;
                }
            }
            if (ins.Mnemonic == Arm64Mnemonic.CMP)
                boundsGuard = true;
            if (defs.Contains(0)) x0Set = true;
            if (defs.Contains(1)) x1Set = true;
            if (defs.Any(d => d is >= 32 and <= 35)) fpArg = true;
            if ((ins.Mnemonic is Arm64Mnemonic.MOV or Arm64Mnemonic.MOVZ)
                && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Immediate
                && defs.Count > 0)
            {
                if (defs[0] == 1) x1Const = true;
                else if (defs[0] == 2) x2Const = true;
            }
        }
        if (storeSeen) s.StoreBefore++;
        if (x0GlobalLoad) s.X0FromGlobalLoad++;
        if (x0Load) s.X0FromLoad++;
        if (x1GlobalLoad) s.X1FromGlobalLoad++;
        if (x0GlobalAddr) s.X0GlobalAddress++;
        if (x1GlobalAddr) s.X1GlobalAddress++;
        if (flagLoad) s.FlagLoadBefore++;
        if (storeAddrArg) s.StoreAddressArg++;
        if (guard) s.GuardBefore++;
        if (guardToCall) s.GuardBranchToCall++;
        if (guardOverCall) s.GuardBranchOverCall++;
        if (guardToCall || guardOverCall) s.GuardBranch++;
        if (boundsGuard) s.BoundsGuardBefore++;
        if (x0Set) s.X0SetBefore++;
        if (x1Set) s.X1SetBefore++;
        if (fpArg) s.FpArgBefore++;
        if (x1Const) s.X1Const++;
        if (x2Const) s.X2Const++;

        var resultUsed = false;
        var resultDiscarded = false;
        bool resultDeref = false, resultGuarded = false;
        for (var k = callIndex + 1; k < Math.Min(insns.Count, callIndex + 1 + WindowAfter); k++)
        {
            var ins = insns[k].Ins;
            if (ins.Mnemonic is Arm64Mnemonic.BRK or Arm64Mnemonic.UDF)
            {
                s.FollowedByTrap++;
                if (!resultUsed) resultDiscarded = true;
                break;
            }
            defs.Clear(); reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (ins.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRH
                && ins.OperandCount >= 2 && ins.GetOperand(1).Kind == Arm64OperandKind.Memory
                && ((Arm64MemoryOperand)ins.GetOperand(1)).Accessor.BaseRegister is { Kind: Arm64RegisterKind.X, Index: 0 })
                resultDeref = true;
            if (ins.Mnemonic is Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ && reads.Contains(0))
                resultGuarded = true;
            if (!resultUsed && !resultDiscarded)
            {
                if (reads.Contains(0)) resultUsed = true;
                else if (defs.Contains(0)) resultDiscarded = true;
            }
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                if (!resultDiscarded) resultUsed = true;
                break;
            }
            if (ins.Mnemonic is Arm64Mnemonic.RET or Arm64Mnemonic.B or Arm64Mnemonic.BR)
            {
                if (!resultUsed) resultDiscarded = true;
                break;
            }
        }
        if (resultUsed) s.ResultUsedAfter++;
        if (resultDiscarded) s.ResultDiscarded++;
        if (resultDeref) s.ResultDerefAfter++;
        if (resultGuarded) s.ResultGuardedAfter++;
    }

    /// <summary>
    /// Kind-first candidate classification over aggregated stats. Each kind
    /// needs its full trait conjunction at <see cref="Share"/> of sites;
    /// singleton kinds additionally need the frequency margin over the
    /// runner-up clearing the same conjunction, else every contender is
    /// reported ambiguous (declined), never first-claim-wins. FP-argument
    /// presence vetoes kinds that take no FP argument.
    /// </summary>
    internal static List<Arm64TraitCandidate> ClassifyAll(
        IReadOnlyDictionary<ulong, Arm64CallSiteStats> stats,
        Func<ulong, RuntimeHelperKind>? anchor = null)
    {
        var rules = new (RuntimeHelperKind Kind, bool Singleton, Func<Arm64CallSiteStats, string?> Match)[]
        {
            (RuntimeHelperKind.WriteBarrier, true, s =>
                At(s.StoreBefore, s) && !At(s.ResultDerefAfter, s) && !At(s.ResultGuardedAfter, s) && NoFp(s)
                    ? $"store-before {s.StoreBefore}/{s.Sites}, result deref {s.ResultDerefAfter}/{s.Sites}"
                    : null),
            (RuntimeHelperKind.ClassInit, true, s =>
                At(s.X0FromGlobalLoad, s) && At(s.ResultDiscarded, s) && NoFp(s)
                    ? $"x0 global load {s.X0FromGlobalLoad}/{s.Sites}, result discarded {s.ResultDiscarded}/{s.Sites}"
                    : null),
            (RuntimeHelperKind.MetadataInit, true, s =>
                At(s.X0GlobalAddress, s) && At(s.ResultDiscarded, s) && NoFp(s)
                    ? $"x0 global address {s.X0GlobalAddress}/{s.Sites}, result discarded {s.ResultDiscarded}/{s.Sites}"
                    : null),
            (RuntimeHelperKind.ObjectNew, true, s =>
                At(s.X0FromLoad, s) && At(s.ResultUsedAfter, s) && NoFp(s)
                    && !At(s.X1SetBefore, s)
                    ? $"x0 load {s.X0FromLoad}/{s.Sites} (global {s.X0FromGlobalLoad}), result used {s.ResultUsedAfter}/{s.Sites}"
                    : null),
            (RuntimeHelperKind.ArrayNew, true, s =>
                At(s.X0FromGlobalLoad, s) && At(s.X1SetBefore, s) && At(s.ResultUsedAfter, s) && NoFp(s)
                    && !At(s.X1FromGlobalLoad, s)
                    ? $"x0 global load {s.X0FromGlobalLoad}/{s.Sites}, x1 set {s.X1SetBefore}/{s.Sites}, result used {s.ResultUsedAfter}/{s.Sites}"
                    : null),
            // Cast and IsInst share this shape; the conjunction names the
            // family only, so it is never a singleton identification.
            (RuntimeHelperKind.Cast, false, s =>
                At(s.X1FromGlobalLoad, s) && At(s.ResultUsedAfter, s) && NoFp(s)
                    && !At(s.X0FromGlobalLoad, s)
                    ? $"x1 global load {s.X1FromGlobalLoad}/{s.Sites}, result used {s.ResultUsedAfter}/{s.Sites} (cast/isinst family)"
                    : null),
            (RuntimeHelperKind.ThrowHelper, false, s =>
                At(s.GuardBranch, s) && At(s.ResultDiscarded, s) && NoFp(s)
                    ? $"guard-branch {s.GuardBranch}/{s.Sites}, result discarded {s.ResultDiscarded}/{s.Sites}"
                    : null),
        };

        var candidates = new List<Arm64TraitCandidate>();
        foreach (var (kind, singleton, match) in rules)
        {
            var hits = stats
                .Where(kv => kv.Value.Sites >= MinSites && kv.Value.Callers.Count >= 2)
                .Select(kv => (kv.Key, kv.Value, Evidence: match(kv.Value)))
                .Where(h => h.Evidence is not null)
                .OrderByDescending(h => h.Value.Sites).ThenBy(h => h.Key)
                .ToList();
            if (hits.Count == 0) continue;
            var ambiguous = singleton && hits.Count > 1
                && hits[0].Value.Sites < SingletonMargin * hits[1].Value.Sites;
            // A clear singleton winner is the only candidate; runner-ups
            // clearing the same conjunction are declined, not co-named.
            foreach (var (va, s, evidence) in singleton && !ambiguous ? hits.Take(1) : hits)
            {
                // An anchor naming a different kind vetoes the candidate
                // outright: trait evidence never overrides body proof.
                if (anchor is not null && anchor(va) is var a
                    && a != RuntimeHelperKind.Unknown && a != kind)
                    continue;
                candidates.Add(new Arm64TraitCandidate(
                    va, kind, evidence!, s.Sites, singleton && !ambiguous, ambiguous));
            }
        }
        return candidates.OrderBy(c => c.Kind).ThenByDescending(c => c.Sites).ThenBy(c => c.Va).ToList();
    }

    /// <summary>
    /// Elision seeds for the lifter: singleton trait candidates for kinds
    /// whose elision is already implemented (write barrier, class init),
    /// with no anchor conflict. Two-evidence rule: the trait conjunction
    /// plus the singleton frequency margin; family/ambiguous candidates
    /// never seed elision.
    /// </summary>
    internal static IReadOnlyDictionary<ulong, Arm64HelperKind> ElisionSeeds(Arm64TraitCensusResult result)
    {
        var seeds = new Dictionary<ulong, Arm64HelperKind>();
        foreach (var c in result.Candidates)
        {
            // Singleton margin, or trait conjunction plus independent
            // body-shape proof. Ambiguous/family trait-only candidates and
            // anchor conflicts never seed.
            if ((!c.Singleton && !c.BodyProven) || c.Ambiguous || c.AnchorConflict) continue;
            var kind = c.Kind switch
            {
                RuntimeHelperKind.WriteBarrier => Arm64HelperKind.WriteBarrier,
                RuntimeHelperKind.ClassInit => Arm64HelperKind.ClassInit,
                RuntimeHelperKind.ObjectNew => Arm64HelperKind.ObjectNew,
                RuntimeHelperKind.ThrowHelper => Arm64HelperKind.NoReturn,
                // Cast vs isinst: a result the caller guards against null
                // at most sites is the null-returning form; an unguarded
                // dereferenced result is the throwing form.
                RuntimeHelperKind.Cast => result.Stats.TryGetValue(c.Va, out var s)
                    && s.ResultGuardedAfter * 2 >= s.Sites
                    ? Arm64HelperKind.IsInst
                    : Arm64HelperKind.Cast,
                _ => Arm64HelperKind.Unknown,
            };
            if (kind != Arm64HelperKind.Unknown) seeds[c.Va] = kind;
        }
        return seeds;
    }

    /// <summary>
    /// Body-shape second evidence for a trait candidate, following plain
    /// branch thunks. Each proof is a conjunction of body facts; a single
    /// fact never identifies. Declines on any missing element.
    /// </summary>
    internal static bool BodyProves(
        Binary.VirtualReader reader, ulong va, RuntimeHelperKind kind,
        IReadOnlyDictionary<ulong, string>? symbolNames = null)
    {
        var insns = DecodeBody(reader, va);
        return kind switch
        {
            RuntimeHelperKind.ObjectNew => AllocationShape(insns),
            RuntimeHelperKind.ThrowHelper => NoreturnShape(insns, symbolNames),
            RuntimeHelperKind.Cast => CastShape(insns),
            _ => false,
        };
    }

    private static List<Arm64Insn> DecodeBody(Binary.VirtualReader reader, ulong va)
    {
        for (var hop = 0; hop < 3; hop++)
        {
            var insns = Decode(reader.Slice(va, 512), va);
            var first = insns.FirstOrDefault(x =>
                x.Ins.Mnemonic is not (Arm64Mnemonic.BTI or Arm64Mnemonic.PACIASP
                    or Arm64Mnemonic.HINT or Arm64Mnemonic.NOP));
            if (first.Ins.Mnemonic == Arm64Mnemonic.B && first.Ins.OperandCount == 1
                && Arm64Lifter.BranchTarget(first.Address, first.Ins, 0) is var target && target != 0 && target != va)
            {
                va = target;
                continue;
            }
            return insns;
        }
        return Decode(reader.Slice(va, 512), va);
    }

    /// <summary>
    /// Allocation: instance-size load from the descriptor, a call (the
    /// allocator), and the descriptor stored at offset 0 of the fresh
    /// object (pair with zero, plain store, or post-increment store past
    /// the header), then a return or tail branch.
    /// </summary>
    internal static bool AllocationShape(IReadOnlyList<Arm64Insn> insns)
    {
        bool sizeLoad = false, call = false, klassStore = false, zeroStore = false, returns = false;
        foreach (var (_, ins) in insns)
        {
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.BL or Arm64Mnemonic.BLR: call = true; break;
                case Arm64Mnemonic.RET: returns = true; break;
                case Arm64Mnemonic.B when ins.OperandCount == 1: returns = true; break;
                case Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDR when Mem(ins, 1) is { } la
                    && la.BaseRegister.Kind == Arm64RegisterKind.X
                    && la.Immediate is >= 0x80 and <= 0x140:
                    sizeLoad = true; break;
                case Arm64Mnemonic.STP when Mem(ins, 2) is { } pa
                    && pa.BaseRegister.Kind == Arm64RegisterKind.X && pa.Immediate == 0
                    && Reg(ins, 0) is { IsZeroRegister: false }:
                    klassStore = true;
                    if (Reg(ins, 1) is { IsZeroRegister: true }) zeroStore = true;
                    break;
                case Arm64Mnemonic.STR when Mem(ins, 1) is { } sa
                    && sa.BaseRegister.Kind == Arm64RegisterKind.X:
                    if (Reg(ins, 0) is { IsZeroRegister: true } && sa.Immediate == 8)
                        zeroStore = true;
                    else if (Reg(ins, 0) is { IsZeroRegister: false }
                        && (sa.Immediate == 0 || ins.OperandCount >= 3))
                        klassStore = true;
                    break;
            }
        }
        return call && klassStore && returns && (sizeLoad || zeroStore);
    }

    /// <summary>
    /// Noreturn: no return in the scanned body and a trap, or a call/tail
    /// branch to a symbol whose name proves it never returns. A body with
    /// a reachable return (guard helpers that return on the fast path)
    /// declines however throw-like its call sites look.
    /// </summary>
    internal static bool NoreturnShape(
        IReadOnlyList<Arm64Insn> insns, IReadOnlyDictionary<ulong, string>? symbolNames = null)
    {
        var trap = false;
        foreach (var (addr, ins) in insns)
        {
            if (ins.Mnemonic == Arm64Mnemonic.RET) return false;
            if (ins.Mnemonic is Arm64Mnemonic.BRK or Arm64Mnemonic.UDF) trap = true;
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.B && ins.OperandCount == 1
                && symbolNames is not null
                && symbolNames.TryGetValue(Arm64Lifter.BranchTarget(addr, ins, 0), out var name)
                && (name is "__cxa_throw" or "__cxa_rethrow" or "abort" or "__stack_chk_fail"
                    || name.Contains("raise_exception", StringComparison.Ordinal)
                    || name.Contains("il2cpp_codegen_raise_", StringComparison.Ordinal)))
                trap = true;
        }
        return trap && insns.Count > 0;
    }

    /// <summary>
    /// Cast/isinst: descriptor load from the object header, hierarchy
    /// array load or descriptor compare against the target argument, a
    /// conditional branch on the test, and a return.
    /// </summary>
    internal static bool CastShape(IReadOnlyList<Arm64Insn> insns)
    {
        bool klassLoad = false, hierarchy = false, compare = false, cond = false, returns = false;
        var klassRegs = new HashSet<int>();
        foreach (var (_, ins) in insns)
        {
            switch (ins.Mnemonic)
            {
                case Arm64Mnemonic.RET: returns = true; break;
                case Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ or Arm64Mnemonic.TBZ or Arm64Mnemonic.TBNZ:
                    cond = true; break;
                case Arm64Mnemonic.B when ins.OperandCount == 2: cond = true; break;
                case Arm64Mnemonic.LDR when Mem(ins, 1) is { } la
                    && la.BaseRegister.Kind == Arm64RegisterKind.X:
                    if (la.BaseRegister.Index == 0 && la.Immediate == 0
                        && Reg(ins, 0) is { } dst && !dst.IsZeroRegister)
                    {
                        klassLoad = true;
                        klassRegs.Add(dst.Value.Index);
                    }
                    else if (klassRegs.Contains(la.BaseRegister.Index) && la.Immediate == 0xC8)
                        hierarchy = true;
                    break;
                case Arm64Mnemonic.CMP or Arm64Mnemonic.SUBS:
                    compare = true; break;
            }
        }
        return klassLoad && (hierarchy || compare) && cond && returns;
    }

    private static Arm64MemoryAccessorAny? Mem(in Arm64Instruction ins, int operand) =>
        ins.OperandCount > operand && ins.GetOperand(operand).Kind == Arm64OperandKind.Memory
            ? ((Arm64MemoryOperand)ins.GetOperand(operand)).Accessor
            : null;

    private static Arm64RegisterOperand? Reg(in Arm64Instruction ins, int operand) =>
        ins.OperandCount > operand && ins.GetOperand(operand).Kind == Arm64OperandKind.Register
            ? (Arm64RegisterOperand)ins.GetOperand(operand)
            : null;

    private static bool At(int count, Arm64CallSiteStats s) =>
        s.Sites > 0 && count >= Share * s.Sites;

    private static bool NoFp(Arm64CallSiteStats s) => s.FpArgBefore < Share * s.Sites;
}
