using Iced.Intel;

namespace Il2CppStudio.Core.Lifting.Runtime;

/// <summary>Why a proven inlined P/Invoke site's cache probe was not elided. One reason per failed proof
/// obligation in docs/reconstruction-rules.md; the residue stays visible either way.</summary>
internal enum PInvokeProbeDeclineReason
{
    DeclarationNotRecovered,
    AmbiguousDeclaration,
    ResolverIdentityNotProven,
    ProbeShapeNotProven,
    AmbiguousProbeShape,
    ControlFlowNotExact,
    CachedCellUsedElsewhere,
    CachedPointerUsedElsewhere,
    ExtraCallInProbeBlock,
    ExtraSideEffectInProbeBlock,
    ArmValueLiveAfterProbe,
    FrameSlotReadAfterProbe,
    CallTargetNotCachedPointer,
    RecoveredCallNotEmittable,
    TailReturnNotForwardable,
    OverlappingProbeSites,
}

/// <summary>A site whose probe stays as residue: the declaration it names, its cache cell and call
/// addresses, and the obligation that could not be proven.</summary>
internal sealed record PInvokeProbeDecline(PInvokeImport Import, ulong Cell, ulong CallVa,
    PInvokeProbeDeclineReason Reason, ulong AtVa);

/// <summary>The elision plan for one method body: instruction indices to pre-elide, how many probe
/// sites that covers, and a decline record for every site not elided.</summary>
internal sealed record PInvokeProbePlan(HashSet<int> Elided, int SitesElided, List<PInvokeProbeDecline> Declines);

/// <summary>
/// Plans elision of the inlined P/Invoke lazy-resolve cache probe (see the reconstruction rule in
/// docs/reconstruction-rules.md). <see cref="PInvokeStubReader.FindInlined"/> has already proven the
/// site itself: a complete frame-built <c>PInvokeArguments</c> naming module and entry point, the
/// resolve call, the cache store into the cell, and the native call through the cached pointer.
/// What remains to prove before deleting the probe block is that the recovered <c>extern</c> call
/// is exactly the call this probe serves and that nothing else observes the plumbing: the cell and
/// the cached-pointer register are used only by probe and call, the resolve arm only builds the
/// struct, and no value written in the arm is live past the join. Anything unproven declines with
/// a reason and the probe stays as visible residue.
/// </summary>
internal static class PInvokeProbeElision
{
    /// <summary>How far before the resolve call the probe branch may sit (the struct build's length).</summary>
    private const int MaxArmInstructions = 64;
    /// <summary>How far before the probe branch its cache load/compare may sit.</summary>
    private const int MaxProbeHeadGap = 12;

    private static readonly Register[] ArgumentRegisters =
        [Register.RCX, Register.RDX, Register.R8, Register.R9,
         Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3];
    private static readonly Register[] VolatileRegisters =
        [Register.RAX, Register.RCX, Register.RDX, Register.R8, Register.R9, Register.R10, Register.R11,
         Register.XMM0, Register.XMM1, Register.XMM2, Register.XMM3, Register.XMM4, Register.XMM5];

    /// <param name="declarationOf">
    /// Resolves a site to its recovered declaration: the method index and the registers its
    /// arguments arrive in, or a negative code when the replacement cannot be proven emittable:
    /// -1 no declaration recovered for the pair, -2 the pair names more than one declaration,
    /// -3 the declaration reference cannot be emitted here, -4 a tail jump whose return type
    /// does not forward to the wrapper's.
    /// </param>
    public static PInvokeProbePlan Plan(IReadOnlyList<Instruction> insns,
        IReadOnlyList<PInvokeStubReader.InlinedSite> sites, ulong resolverVa,
        Func<PInvokeStubReader.InlinedSite, (int Method, Register[] ArgumentRegisters)> declarationOf)
    {
        var plan = new PInvokeProbePlan([], 0, []);
        if (sites.Count == 0) return plan;
        var indexOfVa = new Dictionary<ulong, int>();
        for (var i = 0; i < insns.Count; i++) indexOfVa[insns[i].IP] = i;
        // First pass per site, without the cell-exclusivity scan: that scan must allow the cell
        // accesses that are themselves part of a proven probe for the same declaration, which is
        // only known once every site has a provisional elision set.
        var provisional = new List<SiteResult>();
        foreach (var site in sites)
        {
            var result = PlanSite(insns, indexOfVa, sites, site, resolverVa, declarationOf);
            if (result.Decline is { } decline) plan.Declines.Add(decline);
            else provisional.Add(result);
        }
        // Cross-site obligations, scanned once every provisional elision set is known: exclusivity
        // of the cell across the whole method (accesses that are part of a proven probe for the
        // same declaration are the same plumbing), and nothing the arm wrote being observed after
        // the join (another site's arm is skipped, not mistaken for an outside use). Declining one
        // site can expose another's, so repeat until the surviving set is stable.
        var changed = true;
        while (changed)
        {
            changed = false;
            foreach (var entry in provisional.ToList())
            {
                var cellAllowed = new HashSet<int>();
                foreach (var other in provisional)
                {
                    if (other.Site.Import != entry.Site.Import || other.Site.Cell != entry.Site.Cell) continue;
                    cellAllowed.UnionWith(other.Elided);
                    if (indexOfVa.TryGetValue(other.Site.CallVa, out var otherCall)) cellAllowed.Add(otherCall);
                }
                PInvokeProbeDecline? decline = null;
                for (var n = 0; n < insns.Count && decline is null; n++)
                    if (!cellAllowed.Contains(n) && AccessesCell(insns[n], entry.Site.Cell))
                        decline = new(entry.Site.Import, entry.Site.Cell, entry.Site.CallVa,
                            PInvokeProbeDeclineReason.CachedCellUsedElsewhere, insns[n].IP);
                if (decline is null)
                {
                    var skip = new HashSet<int>();
                    foreach (var other in provisional) skip.UnionWith(other.Elided);
                    decline = ScanAfterJoin(insns, entry, skip);
                }
                if (decline is null) continue;
                provisional.Remove(entry);
                plan.Declines.Add(decline);
                changed = true;
            }
        }
        var elided = plan.Elided;
        var sitesElided = 0;
        foreach (var entry in provisional)
        {
            var (site, siteElided) = (entry.Site, entry.Elided!);
            if (siteElided.Overlaps(elided))
            {
                plan.Declines.Add(new(site.Import, site.Cell, site.CallVa,
                    PInvokeProbeDeclineReason.OverlappingProbeSites, site.CallVa));
                continue;
            }
            elided.UnionWith(siteElided);
            sitesElided++;
        }
        return plan with { SitesElided = sitesElided };
    }

    private sealed record SiteResult(PInvokeStubReader.InlinedSite Site, HashSet<int>? Elided,
        PInvokeProbeDecline? Decline, List<(Register Base, long Offset, int Size)>? FrameSlots = null,
        HashSet<Register>? WatchedSaved = null, Dictionary<Register, long>? FrameBaseAdjust = null,
        int Join = -1, int Call = -1);

    private static SiteResult Decline(PInvokeStubReader.InlinedSite site, PInvokeProbeDeclineReason reason, ulong atVa) =>
        new(site, null, new(site.Import, site.Cell, site.CallVa, reason, atVa));

    private static SiteResult PlanSite(IReadOnlyList<Instruction> insns, Dictionary<ulong, int> indexOfVa,
        IReadOnlyList<PInvokeStubReader.InlinedSite> sites, PInvokeStubReader.InlinedSite site, ulong resolverVa,
        Func<PInvokeStubReader.InlinedSite, (int Method, Register[] ArgumentRegisters)> declarationOf)
    {
        // Identity: the resolver is the identified runtime helper, and the module+entry-point pair
        // read from the struct names exactly one recovered declaration.
        if (resolverVa == 0 || site.ResolverVa != resolverVa)
            return Decline(site, PInvokeProbeDeclineReason.ResolverIdentityNotProven, site.ResolverSite);
        var (method, argumentRegisters) = declarationOf(site);
        if (method < 0) return Decline(site, method switch
        {
            -1 => PInvokeProbeDeclineReason.DeclarationNotRecovered,
            -3 => PInvokeProbeDeclineReason.RecoveredCallNotEmittable,
            -4 => PInvokeProbeDeclineReason.TailReturnNotForwardable,
            _ => PInvokeProbeDeclineReason.AmbiguousDeclaration,
        }, site.CallVa);
        if (!indexOfVa.TryGetValue(site.ResolverSite, out var resolver)
            || !indexOfVa.TryGetValue(site.CallVa, out var call) || call <= resolver)
            return Decline(site, PInvokeProbeDeclineReason.ProbeShapeNotProven, site.CallVa);
        var store = -1;
        for (var n = resolver + 1; n < Math.Min(insns.Count, resolver + 4); n++)
        {
            var ins = insns[n];
            if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Memory && IsCellAccess(ins, site.Cell)
                && ins.Op1Kind == OpKind.Register && Normalize(ins.Op1Register) == Register.RAX)
            {
                store = n;
                break;
            }
            if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Register || ins.Op1Kind != OpKind.Register
                || Normalize(ins.Op1Register) != Register.RAX)
                break;
        }
        if (store < 0) return Decline(site, PInvokeProbeDeclineReason.ProbeShapeNotProven, site.ResolverSite);

        // Structural: exactly one probe branch+head whose successor shape joins between the cache
        // store and the call, with the resolve arm containing the resolver and the store. The
        // cached path skips the arm (jne to the join); an out-of-line resolve arm is not a site
        // FindInlined identifies, so it never reaches this planner.
        var candidates = new List<ProbeShape>();
        for (var b = Math.Max(0, resolver - MaxArmInstructions); b < resolver; b++)
        {
            var branch = insns[b];
            if (branch.FlowControl != FlowControl.ConditionalBranch
                || branch.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                || branch.Mnemonic != Mnemonic.Jne
                || !indexOfVa.TryGetValue(branch.NearBranchTarget, out var join)
                || join <= store || join > call)
                continue;
            if (ProbeHead(insns, b, site.Cell) is { } head)
                candidates.Add(new(b, head, b + 1, join, join));
        }
        if (candidates.Count == 0) return Decline(site, PInvokeProbeDeclineReason.ProbeShapeNotProven, site.ResolverSite);
        if (candidates.Count > 1) return Decline(site, PInvokeProbeDeclineReason.AmbiguousProbeShape, site.ResolverSite);
        var shape = candidates[0];
        var probeRegister = shape.Head.Register;
        var frameBaseAdjust = FrameBaseRegisters(insns, shape);

        // The resolve arm only builds the struct: constant loads, frame stores, zeroing, the
        // resolve call, the cache store. Track what it writes so liveness past the join is provable.
        var armWritten = new HashSet<Register>();
        var resolvedRegisters = new HashSet<Register> { Register.RAX };
        var zeroRegisters = new HashSet<Register>();
        if (probeRegister != Register.None) zeroRegisters.Add(probeRegister);
        var frameSlots = new List<(Register Base, long Offset, int Size)>();
        var elided = new HashSet<int> { shape.Branch, shape.Head.Index };
        if (shape.Head.Test >= 0) elided.Add(shape.Head.Test);
        for (var n = shape.ArmStart; n < shape.ArmEnd; n++)
        {
            elided.Add(n);
            if (n == resolver || n == store) continue;
            var ins = insns[n];
            if (ins.FlowControl == FlowControl.Call || ins.FlowControl == FlowControl.IndirectCall)
                return Decline(site, PInvokeProbeDeclineReason.ExtraCallInProbeBlock, ins.IP);
            if (ins.FlowControl != FlowControl.Next)
                return Decline(site, PInvokeProbeDeclineReason.ControlFlowNotExact, ins.IP);
            if (AccessesCell(ins, site.Cell))
                return Decline(site, PInvokeProbeDeclineReason.CachedCellUsedElsewhere, ins.IP);
            switch (ins.Mnemonic)
            {
                case Mnemonic.Nop:
                    continue;
                case Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movss or Mnemonic.Movsd
                    when ins.Op0Kind == OpKind.Memory:
                    // A store: only into the frame (the struct) is plumbing.
                    if (!IsFrameAccess(ins, frameBaseAdjust))
                        return Decline(site, PInvokeProbeDeclineReason.ExtraSideEffectInProbeBlock, ins.IP);
                    if (ins.Op1Kind == OpKind.Register && ReadsRegister(ins, 1) is var storedFrom
                        && storedFrom != Register.None && !zeroRegisters.Contains(storedFrom)
                        && n > resolver && resolvedRegisters.Contains(storedFrom))
                        return Decline(site, PInvokeProbeDeclineReason.CachedPointerUsedElsewhere, ins.IP);
                    var (slotBase, slotOffset) = CanonicalSlot(ins, frameBaseAdjust, 0);
                    frameSlots.Add((slotBase, slotOffset, Math.Max(1, ins.MemorySize.GetSize())));
                    continue;
                case Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd
                    or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Lea
                    when ins.Op0Kind == OpKind.Register:
                {
                    var dst = Normalize(ins.Op0Register);
                    if (ins.Op1Kind == OpKind.Memory && !IsConstantOrFrameAccess(ins, frameBaseAdjust))
                        return Decline(site, PInvokeProbeDeclineReason.ExtraSideEffectInProbeBlock, ins.IP);
                    var src = ins.Op1Kind == OpKind.Register ? Normalize(ins.Op1Register) : Register.None;
                    if (IsCalleeSaved(dst) && !(n > resolver && src != Register.None && resolvedRegisters.Contains(src)))
                        return Decline(site, PInvokeProbeDeclineReason.ExtraSideEffectInProbeBlock, ins.IP);
                    armWritten.Add(dst);
                    if (src != Register.None && zeroRegisters.Contains(src) && ins.Mnemonic == Mnemonic.Mov)
                        zeroRegisters.Add(dst);
                    else zeroRegisters.Remove(dst);
                    if (n > resolver && src != Register.None && resolvedRegisters.Contains(src)
                        && ins.Mnemonic == Mnemonic.Mov)
                        resolvedRegisters.Add(dst);
                    else if (n > resolver) resolvedRegisters.Remove(dst);
                    continue;
                }
                case Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor or Mnemonic.Xorpd
                    when ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                         && Normalize(ins.Op0Register) == Normalize(ins.Op1Register):
                {
                    var dst = Normalize(ins.Op0Register);
                    if (IsCalleeSaved(dst))
                        return Decline(site, PInvokeProbeDeclineReason.ExtraSideEffectInProbeBlock, ins.IP);
                    armWritten.Add(dst);
                    zeroRegisters.Add(dst);
                    if (n > resolver) resolvedRegisters.Remove(dst);
                    continue;
                }
                default:
                    return Decline(site, PInvokeProbeDeclineReason.ExtraSideEffectInProbeBlock, ins.IP);
            }
        }

        // Join to call: argument marshalling is kept code. The cached pointer may be copied or
        // reloaded on its way to the call target; any other read of it, or of a value only the
        // resolve arm wrote, is observable and declines.
        var pointerRegisters = new HashSet<Register>(resolvedRegisters);
        if (probeRegister != Register.None) pointerRegisters.Add(probeRegister);
        var pendingArmWrites = new HashSet<Register>(armWritten);
        pendingArmWrites.ExceptWith(pointerRegisters);
        for (var n = shape.Join; n < call; n++)
        {
            var ins = insns[n];
            if (ins.FlowControl is FlowControl.ConditionalBranch or FlowControl.UnconditionalBranch)
            {
                // A forward branch over marshalling is kept code, but it must not skip the only
                // rewrite that clears a pending arm value or defines the pointer copy.
                if (ins.Op0Kind is not (OpKind.NearBranch64 or OpKind.NearBranch32)
                    || !indexOfVa.TryGetValue(ins.NearBranchTarget, out var t) || t <= n || t > call)
                    return Decline(site, PInvokeProbeDeclineReason.ControlFlowNotExact, ins.IP);
                for (var m = n + 1; m < t; m++)
                    if (WrittenRegisters(insns[m]).Any(r => pendingArmWrites.Contains(r) || pointerRegisters.Contains(r)))
                        return Decline(site, PInvokeProbeDeclineReason.ControlFlowNotExact, ins.IP);
                continue;
            }
            if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
            {
                // A marshalling helper call: it reads the argument registers and clobbers the
                // volatile ones, so pending arm values and a pointer in an argument register
                // would be observed by it.
                if (pendingArmWrites.Count > 0 || pointerRegisters.Overlaps(ArgumentRegisters))
                    return Decline(site, PInvokeProbeDeclineReason.ArmValueLiveAfterProbe, ins.IP);
                pointerRegisters.RemoveWhere(r => VolatileRegisters.Contains(r));
                continue;
            }
            if (ins.FlowControl != FlowControl.Next)
                return Decline(site, PInvokeProbeDeclineReason.ControlFlowNotExact, ins.IP);
            var isPointerCopy = ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                && (ins.Op1Kind == OpKind.Register && pointerRegisters.Contains(Normalize(ins.Op1Register))
                    || ins.Op1Kind == OpKind.Memory && IsCellAccess(ins, site.Cell));
            if (isPointerCopy)
            {
                var dst = Normalize(ins.Op0Register);
                if (ArgumentRegisters.Contains(dst))
                    return Decline(site, PInvokeProbeDeclineReason.CachedPointerUsedElsewhere, ins.IP);
                elided.Add(n);
                pointerRegisters.Add(dst);
                pendingArmWrites.Remove(dst);
                continue;
            }
            if (AccessesCell(ins, site.Cell))
                return Decline(site, PInvokeProbeDeclineReason.CachedCellUsedElsewhere, ins.IP);
            foreach (var read in ReadRegisters(ins))
            {
                if (pointerRegisters.Contains(read))
                    return Decline(site, PInvokeProbeDeclineReason.CachedPointerUsedElsewhere, ins.IP);
                if (pendingArmWrites.Contains(read))
                    return Decline(site, PInvokeProbeDeclineReason.ArmValueLiveAfterProbe, ins.IP);
            }
            foreach (var written in WrittenRegisters(ins))
            {
                pointerRegisters.Remove(written);
                pendingArmWrites.Remove(written);
            }
        }

        // The call itself must go through the cached pointer, and no argument register may hold it:
        // the recovered call would otherwise receive the function pointer as an argument.
        var callIns = insns[call];
        var targetIsPointer = callIns.Op0Kind == OpKind.Register
                && pointerRegisters.Contains(Normalize(callIns.Op0Register))
            || callIns.Op0Kind == OpKind.Memory && IsCellAccess(callIns, site.Cell);
        if (!targetIsPointer)
            return Decline(site, PInvokeProbeDeclineReason.CallTargetNotCachedPointer, callIns.IP);
        if (argumentRegisters.Any(pointerRegisters.Contains))
            return Decline(site, PInvokeProbeDeclineReason.CachedPointerUsedElsewhere, callIns.IP);
        if (argumentRegisters.Any(pendingArmWrites.Contains))
            return Decline(site, PInvokeProbeDeclineReason.ArmValueLiveAfterProbe, callIns.IP);

        // The same cell serving a different declaration is ambiguous plumbing. (Cell exclusivity
        // across the method is scanned by the caller, once every site's elision set is known.)
        if (sites.Any(other => other.Cell == site.Cell && other.Import != site.Import))
            return Decline(site, PInvokeProbeDeclineReason.AmbiguousDeclaration, site.CallVa);

        // Nothing written by the arm may be observed after the join; that scan runs in the
        // caller's second phase, where other sites' arms can be skipped.
        var watchedSaved = new HashSet<Register>(pointerRegisters.Concat(armWritten).Where(IsCalleeSaved));
        return new(site, elided, null, frameSlots, watchedSaved, frameBaseAdjust, shape.Join, call);
    }

    /// <summary>Registers proven to hold a frame address at the probe: <c>mov reg,rsp</c> in the
    /// prologue (the struct is then addressed as <c>[reg-disp]</c>), not written again before the
    /// arm ends, with no call or branch in between that could clobber or bypass it. The value is
    /// the adjustment from a displacement through the register to a canonical rsp-relative slot
    /// offset at the join.</summary>
    private static Dictionary<Register, long> FrameBaseRegisters(IReadOnlyList<Instruction> insns, ProbeShape shape)
    {
        var result = new Dictionary<Register, long>();
        for (var n = Math.Max(0, shape.Head.Index - 32); n < shape.Head.Index; n++)
        {
            var ins = insns[n];
            if (ins.Mnemonic != Mnemonic.Mov || ins.Op0Kind != OpKind.Register
                || ins.Op1Kind != OpKind.Register || Normalize(ins.Op1Register) != Register.RSP)
                continue;
            var reg = Normalize(ins.Op0Register);
            if (reg is Register.RSP or Register.RBP) continue;
            var delta = 0L;   // rsp at the join minus rsp at the copy
            var clean = true;
            for (var m = n + 1; m < shape.ArmEnd && clean; m++)
            {
                var between = insns[m];
                if (m < shape.Head.Index && between.FlowControl != FlowControl.Next) clean = false;
                else if (WrittenRegisters(between).Contains(reg)) clean = false;
                else if (between.Mnemonic == Mnemonic.Push) delta -= 8;
                else if (between.Mnemonic == Mnemonic.Pop) delta += 8;
                else if (between.Mnemonic is Mnemonic.Add or Mnemonic.Sub && between.Op0Kind == OpKind.Register
                         && Normalize(between.Op0Register) == Register.RSP && TryImmediate(between, 1, out var step))
                    delta += between.Mnemonic == Mnemonic.Add ? step : -step;
            }
            if (clean) result[reg] = -delta;
        }
        return result;
    }

    /// <summary>After-join obligations for one provisional site: struct frame slots must not be
    /// read back, and callee-saved registers holding the pointer or an arm value must be restored
    /// before any read. Instructions in <paramref name="skip"/> (proven probe arms) are plumbing,
    /// not outside uses.</summary>
    private static PInvokeProbeDecline? ScanAfterJoin(IReadOnlyList<Instruction> insns, SiteResult entry,
        HashSet<int> skip)
    {
        var watchedSaved = new HashSet<Register>(entry.WatchedSaved!);
        var frameBaseAdjust = new Dictionary<Register, long>(entry.FrameBaseAdjust!);
        var tainted = entry.FrameSlots!.ToList();
        var rspDelta = 0L;
        for (var n = entry.Join; n < insns.Count; n++)
        {
            if (skip.Contains(n)) continue;
            var ins = insns[n];
            if (ins.Mnemonic == Mnemonic.Pop && ins.Op0Kind == OpKind.Register)
            {
                if (tainted.Any(s => s.Base == Register.RSP
                        && rspDelta < s.Offset + s.Size && s.Offset < rspDelta + 8))
                    return new(entry.Site.Import, entry.Site.Cell, entry.Site.CallVa,
                        PInvokeProbeDeclineReason.FrameSlotReadAfterProbe, ins.IP);
                rspDelta += 8;
                watchedSaved.Remove(Normalize(ins.Op0Register));
                frameBaseAdjust.Remove(Normalize(ins.Op0Register));
                continue;
            }
            if (ins.Mnemonic == Mnemonic.Push) { rspDelta -= 8; continue; }
            if (ins.Mnemonic is Mnemonic.Add or Mnemonic.Sub && ins.Op0Kind == OpKind.Register
                && Normalize(ins.Op0Register) == Register.RSP && TryImmediate(ins, 1, out var delta))
            {
                rspDelta += ins.Mnemonic == Mnemonic.Add ? delta : -delta;
                continue;
            }
            if (n > entry.Call)
            {
                foreach (var read in ReadRegisters(ins))
                    if (watchedSaved.Contains(read))
                        return new(entry.Site.Import, entry.Site.Cell, entry.Site.CallVa,
                            PInvokeProbeDeclineReason.CachedPointerUsedElsewhere, ins.IP);
                foreach (var written in WrittenRegisters(ins))
                {
                    watchedSaved.Remove(written);
                    frameBaseAdjust.Remove(written);
                }
            }
            var isFrameStore = ins.Op0Kind == OpKind.Memory && IsFrameAccess(ins, frameBaseAdjust)
                && ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movaps or Mnemonic.Movups
                    or Mnemonic.Movss or Mnemonic.Movsd;
            if (!isFrameStore && (ins.Op0Kind == OpKind.Memory || ins.Op1Kind == OpKind.Memory)
                && IsFrameAccess(ins, frameBaseAdjust))
            {
                // Any other frame access reads the slot (or takes its address, for lea).
                var (slotBase, offset) = CanonicalSlot(ins, frameBaseAdjust, rspDelta);
                if (tainted.Any(s => s.Base == slotBase
                        && offset < s.Offset + s.Size && s.Offset < offset + Math.Max(1, ins.MemorySize.GetSize())))
                    return new(entry.Site.Import, entry.Site.Cell, entry.Site.CallVa,
                        PInvokeProbeDeclineReason.FrameSlotReadAfterProbe, ins.IP);
            }
            if (isFrameStore)
            {
                var (slotBase, offset) = CanonicalSlot(ins, frameBaseAdjust, rspDelta);
                var size = Math.Max(1, ins.MemorySize.GetSize());
                tainted.RemoveAll(s => s.Base == slotBase
                    && offset <= s.Offset && s.Offset + s.Size <= offset + size);
            }
        }
        return null;
    }

    private readonly record struct Head(int Index, int Test, Register Register);
    private readonly record struct ProbeShape(int Branch, Head Head, int ArmStart, int ArmEnd, int Join);

    /// <summary>The cache load/compare feeding the branch at <paramref name="branch"/>: either
    /// <c>mov reg,[cell]; test reg,reg</c> or <c>cmp qword [cell],0</c>, with only kept,
    /// flag-preserving instructions that do not touch the probe register in between. Exactly one
    /// such head may exist in the window.</summary>
    private static Head? ProbeHead(IReadOnlyList<Instruction> insns, int branch, ulong cell)
    {
        Head? found = null;
        for (var n = Math.Max(0, branch - MaxProbeHeadGap); n < branch; n++)
        {
            var ins = insns[n];
            Head? head = null;
            if (ins.Mnemonic == Mnemonic.Cmp && ins.Op0Kind == OpKind.Memory && IsCellAccess(ins, cell)
                && TryImmediate(ins, 1, out var expected) && expected == 0)
            {
                head = new(n, -1, Register.None);
            }
            else if (ins.Mnemonic == Mnemonic.Mov && ins.Op0Kind == OpKind.Register
                     && ins.Op1Kind == OpKind.Memory && IsCellAccess(ins, cell))
            {
                var reg = Normalize(ins.Op0Register);
                var test = -1;
                for (var m = n + 1; m < branch; m++)
                    if (insns[m].Mnemonic == Mnemonic.Test && insns[m].Op0Kind == OpKind.Register
                        && insns[m].Op1Kind == OpKind.Register
                        && Normalize(insns[m].Op0Register) == reg && Normalize(insns[m].Op1Register) == reg)
                        test = m;
                if (test < 0) continue;
                head = new(n, test, reg);
            }
            if (head is not { } candidate) continue;
            // Kept instructions between the head and the branch must not observe the probe: no
            // read or write of the probe register, no cell access, no call or branch, and after
            // the compare/test only flag-preserving moves.
            var flagsLiveFrom = candidate.Test >= 0 ? candidate.Test : candidate.Index;
            var clean = true;
            for (var m = candidate.Index + 1; m < branch && clean; m++)
            {
                if (m == candidate.Test) continue;
                var between = insns[m];
                if (between.FlowControl != FlowControl.Next || AccessesCell(between, cell)) clean = false;
                else if (candidate.Register != Register.None
                         && (ReadRegisters(between).Contains(candidate.Register)
                             || WrittenRegisters(between).Contains(candidate.Register)))
                    clean = false;
                else if (m > flagsLiveFrom && !IsFlagPreserving(between)) clean = false;
            }
            if (!clean) continue;
            if (found is not null) return null;   // two heads for one branch: ambiguous
            found = candidate;
        }
        return found;
    }

    private static bool IsFlagPreserving(in Instruction ins) =>
        ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd
            or Mnemonic.Lea or Mnemonic.Nop or Mnemonic.Push
            or Mnemonic.Movaps or Mnemonic.Movups or Mnemonic.Movss or Mnemonic.Movsd;

    /// <summary>An 8-byte RIP-relative access to exactly this cell.</summary>
    private static bool IsCellAccess(in Instruction ins, ulong cell) =>
        ins.IsIPRelativeMemoryOperand && ins.IPRelativeMemoryAddress == cell && ins.MemorySize.GetSize() == 8;

    /// <summary>Any access naming the cell: RIP-relative at any width, an address-take, or an
    /// absolute-displacement operand for the same address.</summary>
    private static bool AccessesCell(in Instruction ins, ulong cell)
    {
        if (ins.Op0Kind != OpKind.Memory && ins.Op1Kind != OpKind.Memory) return false;
        if (ins.IsIPRelativeMemoryOperand) return ins.IPRelativeMemoryAddress == cell;
        return ins.MemoryBase == Register.None && ins.MemoryIndex == Register.None
            && ins.MemoryDisplacement64 == cell;
    }

    private static bool IsFrameAccess(in Instruction ins, Dictionary<Register, long> frameBaseAdjust) =>
        ins.MemoryIndex == Register.None && ins.SegmentPrefix == Register.None
        && (Normalize(ins.MemoryBase) is Register.RSP or Register.RBP
            || frameBaseAdjust.ContainsKey(Normalize(ins.MemoryBase)));

    /// <summary>The canonical slot a frame access names: rsp-relative at the join (frame-base
    /// registers adjusted), or rbp-relative as written.</summary>
    private static (Register Base, long Offset) CanonicalSlot(in Instruction ins,
        Dictionary<Register, long> frameBaseAdjust, long rspDelta)
    {
        var baseReg = Normalize(ins.MemoryBase);
        var disp = (long)ins.MemoryDisplacement64;
        if (baseReg == Register.RSP) return (Register.RSP, disp + rspDelta);
        if (baseReg == Register.RBP) return (Register.RBP, disp);
        return (Register.RSP, disp + frameBaseAdjust.GetValueOrDefault(baseReg));
    }

    /// <summary>A load the struct build may do: a constant (RIP-relative, not the cell — checked by
    /// the caller) or a frame slot (an argument home or a field read back).</summary>
    private static bool IsConstantOrFrameAccess(in Instruction ins, Dictionary<Register, long> frameBaseAdjust) =>
        ins.IsIPRelativeMemoryOperand || IsFrameAccess(ins, frameBaseAdjust);

    private static bool IsCalleeSaved(Register reg) =>
        reg is Register.RBX or Register.RBP or Register.RSI or Register.RDI
            or (>= Register.R12 and <= Register.R15);

    private static Register Normalize(Register reg) => BlockGraph.Normalize(reg);

    private static Register ReadsRegister(in Instruction ins, int operand) =>
        ins.GetOpKind(operand) == OpKind.Register ? Normalize(ins.GetOpRegister(operand)) : Register.None;

    /// <summary>Registers an instruction reads, including a memory operand's base and index. A
    /// move-like destination is write-only; an arithmetic destination is read as well.</summary>
    private static IEnumerable<Register> ReadRegisters(Instruction ins)
    {
        for (var op = 0; op < ins.OpCount; op++)
        {
            if (ins.GetOpKind(op) == OpKind.Register)
            {
                if (op == 0 && IsWriteOnlyDestination(ins)) continue;
                var reg = Normalize(ins.GetOpRegister(op));
                if (reg != Register.None && !IsZeroIdiom(ins)) yield return reg;
            }
            else if (ins.GetOpKind(op) == OpKind.Memory)
            {
                if (Normalize(ins.MemoryBase) is { } b && b != Register.None && b != Register.RIP) yield return b;
                if (Normalize(ins.MemoryIndex) is { } i && i != Register.None) yield return i;
            }
        }
    }

    private static bool IsWriteOnlyDestination(in Instruction ins) =>
        ins.Mnemonic is Mnemonic.Mov or Mnemonic.Movzx or Mnemonic.Movsx or Mnemonic.Movsxd
            or Mnemonic.Lea or Mnemonic.Pop or Mnemonic.Movaps or Mnemonic.Movups
            or Mnemonic.Movss or Mnemonic.Movsd or Mnemonic.Cmove or Mnemonic.Cmovne
            || ins.Mnemonic.ToString().StartsWith("Set", StringComparison.Ordinal)
            || ins.Mnemonic.ToString().StartsWith("Cvt", StringComparison.Ordinal);

    private static IEnumerable<Register> WrittenRegisters(Instruction ins)
    {
        if (ins.Op0Kind == OpKind.Register && ins.Mnemonic is not (Mnemonic.Cmp or Mnemonic.Test or Mnemonic.Push))
            yield return Normalize(ins.Op0Register);
        if (ins.Mnemonic == Mnemonic.Pop && ins.Op0Kind == OpKind.Register)
            yield return Normalize(ins.Op0Register);
    }

    private static bool IsZeroIdiom(in Instruction ins) =>
        ins.Mnemonic is Mnemonic.Xor or Mnemonic.Xorps or Mnemonic.Pxor or Mnemonic.Xorpd
        && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
        && Normalize(ins.Op0Register) == Normalize(ins.Op1Register);

    private static bool TryImmediate(in Instruction ins, int op, out long value)
    {
        value = ins.GetOpKind(op) switch
        {
            OpKind.Immediate8 or OpKind.Immediate8to16 or OpKind.Immediate8to32 or OpKind.Immediate8to64 =>
                unchecked((sbyte)ins.GetImmediate(op)),
            OpKind.Immediate16 => unchecked((short)ins.GetImmediate(op)),
            OpKind.Immediate32 or OpKind.Immediate32to64 => unchecked((int)ins.GetImmediate(op)),
            OpKind.Immediate64 => unchecked((long)ins.GetImmediate(op)),
            _ => long.MinValue,
        };
        return value != long.MinValue;
    }
}
