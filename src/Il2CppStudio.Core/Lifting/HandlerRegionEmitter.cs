using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Iced.Intel;
using Il2CppStudio.Core.Binary;
using Il2CppStudio.Core.Diagnostics;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Register/slot state snapshot at one native block's entry, taken during lifting.</summary>
public sealed record BlockEntrySnapshot(
    long RspDelta,
    IReadOnlyDictionary<long, Expr> Slots,
    IReadOnlyDictionary<Register, Expr?> Registers);

/// <summary>One proven catch clause offered for region emission.</summary>
public sealed record HandlerRegionInput(
    HandlerEmissionPlan Plan,
    X64CatchClause Clause,
    TypeSignature CatchType);

/// <summary>
/// Emits proven catch regions into an already-lifted x64 body: the
/// protected blocks become the try region (permuted together when cold
/// protected code sits behind the continuation in layout order), the
/// funclet handler body becomes the catch handler over parent-frame
/// locals, and every exit from the region becomes a leave to its native
/// successor. Several disjoint proven clauses in one method emit
/// sequentially in a single rebuild; a clause that declines (for example
/// on buffer identity) does not block its siblings, and a rebuild that
/// fails its stack proof falls back to smaller clause sets before
/// declining, leaving the lifted body exactly as it was. A restored try
/// is never rewritten into a catch over a gap, and no handler operation
/// is dropped. Parent-frame slot identity is proven, not assumed: the
/// slot must be the same CIL local at the continuation and at every
/// protected entry, with no native store to it inside the region that
/// could bypass that local. Handler-written registers must either be
/// dead at the continuation or land in the local the continuation reads.
/// A predecessor that branches to the region anchor from outside enters
/// through a nop trampoline placed immediately before the anchor, so the
/// try is still entered only by fallthrough and the predecessor's own
/// work stays outside the catch exactly as the native state map proves;
/// branching into the middle of a region still declines unless the
/// predecessor is proven non-throwing and included in the try.
/// </summary>
public static class HandlerRegionEmitter
{
    private sealed class PreparedRegion
    {
        public required HandlerRegionInput Input { get; init; }
        public required NativeBlock Continuation { get; init; }
        public required List<NativeBlock> ProtectedBlocks { get; init; }
        public required List<NativeBlock> IncludedBlocks { get; init; }
        public required HashSet<NativeBlock> IncludedSet { get; init; }
        public required HashSet<CilInstruction> ProtectedInstructions { get; init; }
        public required List<CilInstruction> Handler { get; init; }
        public required List<Expr> HandlerLiveValues { get; init; }
        public NativeBlock Anchor => IncludedBlocks[0];
        public bool NeedsTrampoline { get; set; }
        public int RangesCount { get; init; }
        public CilInstruction Trampoline { get; } = new(CilOpCodes.Nop);
        public CilInstructionLabel TrampolineLabel { get; } = new();
        public CilInstruction? HandlerLeave { get; set; }
        public CilLocalVariable? PendingException { get; init; }
    }

    public static bool TryEmit(
        EmitContext ctx,
        CilMethodBody body,
        BlockGraph graph,
        HandlerEmissionPlan plan,
        X64CatchClause clause,
        TypeSignature catchType,
        ulong imageBase,
        IReadOnlyList<NativeBlock> emittedOrder,
        IReadOnlyDictionary<NativeBlock, (int Start, int End)> cilRanges,
        IReadOnlyDictionary<NativeBlock, BlockEntrySnapshot> snapshots,
        IReadOnlySet<NativeBlock> inlineJoinBlocks,
        Func<TypeSignature, CilLocalVariable> newLocal,
        TypeSignature? returnType = null) =>
        TryEmitRegions(ctx, body, graph, [new HandlerRegionInput(plan, clause, catchType)],
            imageBase, emittedOrder, cilRanges, snapshots, inlineJoinBlocks, newLocal, returnType);

    /// <summary>Pre-lift viability of one proven clause on the natural graph.</summary>
    public sealed record ClauseViability(bool Viable, bool NeedsLeaders, string Reason);

    /// <summary>
    /// Pre-lift viability check for multi-clause methods, run on the
    /// natural (unsplit) block graph before any leader is added. Splitting
    /// blocks at every clause boundary and disabling inline joins changes
    /// lifting residue even when every clause then declines on its own
    /// obligation, so leaders are added only for clauses that can
    /// plausibly emit: catch/frame form, supported handler operations
    /// (an indexed parent-slot store declines here, on buffer identity,
    /// before it can perturb lifting), instruction-aligned ranges and
    /// continuation, no overlap with a sibling clause, no return or jump
    /// table inside the ranges, no native store to a handler slot inside
    /// the ranges, and an entry shape the emitter can absorb (fallthrough
    /// or branch to the first range start, branch to a later range start
    /// for the suffix retry, or entry through a natively non-throwing
    /// predecessor block the extension can include). Entry into the
    /// middle of a range from a predecessor with a call or division, or
    /// from the continuation itself, is not viable. Slot-local identity
    /// and handler-register routing still depend on lifted snapshots and
    /// remain emitter obligations; viability is necessary, not sufficient,
    /// and a viable clause that declines later leaves the body as lifted
    /// with its leaders, which is why the check stays conservative.
    /// </summary>
    public static IReadOnlyList<ClauseViability> AssessViability(
        BlockGraph graph,
        IReadOnlyList<HandlerRegionInput> inputs,
        ulong imageBase)
    {
        var instructions = graph.Instructions;
        var indexOfVa = new Dictionary<ulong, int>();
        for (var i = 0; i < instructions.Count; i++) indexOfVa[instructions[i].IP] = i;
        // Branch sources per target instruction index.
        var branchSources = new Dictionary<int, List<int>>();
        for (var i = 0; i < instructions.Count; i++)
        {
            var ins = instructions[i];
            if (ins.FlowControl is not (FlowControl.ConditionalBranch
                    or FlowControl.UnconditionalBranch)
                || !indexOfVa.TryGetValue(ins.NearBranchTarget, out var target))
                continue;
            if (!branchSources.TryGetValue(target, out var list))
                branchSources[target] = list = [];
            list.Add(i);
        }
        NativeBlock? BlockContaining(int index) =>
            graph.Blocks.FirstOrDefault(b => index >= b.Start && index < b.End);
        bool InRanges(HandlerEmissionPlan plan, ulong va)
        {
            var rva = va - imageBase;
            return plan.ProtectedRanges.Any(r => rva >= r.StartRva && rva < r.EndRva);
        }

        var results = new ClauseViability[inputs.Count];
        for (var i = 0; i < inputs.Count; i++)
        {
            var input = inputs[i];
            var plan = input.Plan;
            ClauseViability Decline(string reason)
            {
                ShapeCounters.Hit($"eh-viability:decline:{reason}");
                return new ClauseViability(false, false, reason);
            }

            if (input.CatchType.IsValueType
                || input.CatchType is GenericParameterSignature
                || Expr.KindOf(input.CatchType) != ValueKind.Ref)
            { results[i] = Decline("catch-type-form"); continue; }
            if (plan.FrameForm is not ("mov-rdx" or "direct-rdx" or "lea-rdx"))
            { results[i] = Decline($"frame-form:{plan.FrameForm}"); continue; }
            if (plan.ProtectedRanges.Count == 0)
            { results[i] = Decline("no-protected-blocks"); continue; }
            var indexed = plan.Ops.FirstOrDefault(o => o.Kind == "store-indexed-slot-reg");
            if (indexed is not null)
            { results[i] = Decline("indexed-slot-buffer-identity"); continue; }
            var unsupported = plan.Ops.FirstOrDefault(o => o.Kind is not (
                "inc-slot" or "dec-slot" or "add-slot-imm" or "store-slot-imm"
                or "store-slot-reg" or "load-slot" or "load-slot-extend"
                or "mov-reg-imm" or "mov-reg-reg" or "lea-continuation"));
            if (unsupported is not null)
            { results[i] = Decline($"handler-op:{unsupported.Kind}"); continue; }
            // Overlapping protected sets decline per clause in the emitter;
            // leaders for either side would only perturb lifting.
            var overlaps = false;
            for (var j = 0; j < inputs.Count && !overlaps; j++)
            {
                if (j == i) continue;
                overlaps = plan.ProtectedRanges.Any(a =>
                    inputs[j].Plan.ProtectedRanges.Any(b =>
                        a.StartRva < b.EndRva && b.StartRva < a.EndRva));
            }
            if (overlaps) { results[i] = Decline("protected-overlap"); continue; }
            // Ranges and continuation must land on instruction boundaries.
            var methodEndVa = instructions.Count > 0 ? instructions[^1].NextIP : imageBase;
            var aligned = plan.ProtectedRanges.All(r =>
                    indexOfVa.ContainsKey(imageBase + r.StartRva)
                    && (indexOfVa.ContainsKey(imageBase + r.EndRva)
                        || imageBase + r.EndRva == methodEndVa))
                && indexOfVa.ContainsKey(imageBase + plan.ContinuationRva);
            if (!aligned) { results[i] = Decline("range-unaligned"); continue; }
            var continuationIndex = indexOfVa[imageBase + plan.ContinuationRva];
            var continuationBlock = BlockContaining(continuationIndex);
            if (continuationBlock is null || continuationBlock.IsTrap
                || continuationBlock.IsPadding)
            { results[i] = Decline("continuation-block-form"); continue; }
            if (InRanges(plan, imageBase + plan.ContinuationRva))
            { results[i] = Decline("continuation-protected"); continue; }

            var protectedIndices = new HashSet<int>();
            for (var n = 0; n < instructions.Count; n++)
                if (InRanges(plan, instructions[n].IP)) protectedIndices.Add(n);
            if (protectedIndices.Count == 0)
            { results[i] = Decline("no-protected-blocks"); continue; }
            if (protectedIndices.Any(n =>
                    instructions[n].FlowControl == FlowControl.Return))
            { results[i] = Decline("ret-in-try"); continue; }
            if (graph.JumpTables.Keys.Any(protectedIndices.Contains))
            { results[i] = Decline("switch-in-try"); continue; }
            // A native store to a handler slot inside the ranges would
            // bypass the local the emitter binds; predictable pre-lift.
            var catchSlotDisp = input.Clause.CatchObjectDisplacement
                + plan.FrameDisplacement;
            var slotDisps = plan.Ops.Where(o => o.Kind.Contains("slot"))
                .Select(o => o.Displacement)
                .Where(d => d != catchSlotDisp).ToHashSet();
            if (slotDisps.Count > 0 && protectedIndices.Any(n =>
                    instructions[n].Op0Kind == OpKind.Memory
                    && instructions[n].MemoryBase is Register.RSP or Register.RBP
                    && instructions[n].MemoryIndex == Register.None
                    && slotDisps.Contains((long)instructions[n].MemoryDisplacement64)))
            { results[i] = Decline("slot-stored-in-try"); continue; }

            // Entry shape on the virtually split graph: every edge from
            // outside the protected set into it must land on a range start
            // (anchor or suffix) or come through a predecessor block that
            // is natively non-throwing and could be included whole.
            var rangeStarts = plan.ProtectedRanges
                .Select(r => indexOfVa[imageBase + r.StartRva]).ToHashSet();
            string? entryDecline = null;
            foreach (var target in protectedIndices)
            {
                var sources = new List<int>();
                if (target > 0 && !protectedIndices.Contains(target - 1)
                    && instructions[target - 1].FlowControl
                        is not (FlowControl.UnconditionalBranch or FlowControl.Return)
                    && instructions[target - 1].NextIP == instructions[target].IP)
                    sources.Add(target - 1);
                if (branchSources.TryGetValue(target, out var branches))
                    sources.AddRange(branches.Where(s => !protectedIndices.Contains(s)));
                foreach (var source in sources)
                {
                    if (rangeStarts.Contains(target)) continue;
                    var predBlock = BlockContaining(source);
                    if (predBlock is null || predBlock == continuationBlock
                        || predBlock.IsTrap || predBlock.IsPadding)
                    {
                        entryDecline = predBlock == continuationBlock
                            ? "entry-from-continuation" : "entry-mid-range";
                        break;
                    }
                    var nativeThrowing = false;
                    for (var n = predBlock.Start; n < predBlock.End; n++)
                    {
                        var native = instructions[n];
                        if (native.FlowControl == FlowControl.Call
                            || native.Mnemonic is Mnemonic.Div or Mnemonic.Idiv
                                or Mnemonic.Int3 or Mnemonic.Ud2)
                            nativeThrowing = true;
                    }
                    // The predecessor block must not itself straddle the
                    // protected set or a sibling clause: including it
                    // whole must stay inside this clause's proof.
                    var predStraddles = Enumerable
                        .Range(predBlock.Start, predBlock.End - predBlock.Start)
                        .Any(n => protectedIndices.Contains(n)
                            || inputs.Where((_, j) => j != i)
                                .Any(other => InRanges(other.Plan, instructions[n].IP)));
                    if (nativeThrowing || predStraddles)
                    {
                        entryDecline = nativeThrowing
                            ? "entry-mid-range-throwing" : "entry-mid-range";
                        break;
                    }
                }
                if (entryDecline is not null) break;
            }
            if (entryDecline is not null)
            { results[i] = Decline(entryDecline); continue; }

            // Leaders are needed only when the natural graph does not
            // already align: a block straddling a range boundary, or the
            // continuation not starting a block.
            var needsLeaders = continuationBlock.Va != imageBase + plan.ContinuationRva
                || graph.Blocks.Any(block =>
                {
                    var blockStart = block.Va - imageBase;
                    var blockEnd = instructions[block.End - 1].NextIP - imageBase;
                    return plan.ProtectedRanges.Any(r =>
                        blockStart < r.EndRva && blockEnd > r.StartRva)
                        && !plan.ProtectedRanges.Any(r =>
                            blockStart >= r.StartRva && blockEnd <= r.EndRva);
                });
            ShapeCounters.Hit(
                $"eh-viability:viable:leaders{(needsLeaders ? "yes" : "no")}"
                + $":ranges{Math.Min(plan.ProtectedRanges.Count, 4)}");
            results[i] = new ClauseViability(true, needsLeaders, "viable");
        }
        return results;
    }

    public static bool TryEmitRegions(
        EmitContext ctx,
        CilMethodBody body,
        BlockGraph graph,
        IReadOnlyList<HandlerRegionInput> inputs,
        ulong imageBase,
        IReadOnlyList<NativeBlock> emittedOrder,
        IReadOnlyDictionary<NativeBlock, (int Start, int End)> cilRanges,
        IReadOnlyDictionary<NativeBlock, BlockEntrySnapshot> snapshots,
        IReadOnlySet<NativeBlock> inlineJoinBlocks,
        Func<TypeSignature, CilLocalVariable> newLocal,
        TypeSignature? returnType = null)
    {
        bool Decline(string reason)
        {
            ShapeCounters.Hit($"eh-emit-decline:{reason}");
            if (ShapeCounters.Enabled && inputs.Any(input => input.Plan.Async is not null))
                ShapeCounters.Hit("async:eh:declined:emit:" + reason.Split(':')[0]);
            return false;
        }

        if (inputs.Count == 0) return false;

        // CIL segments must cover the whole body contiguously.
        var segments = new Dictionary<NativeBlock, List<CilInstruction>>();
        var covered = 0;
        foreach (var block in emittedOrder)
        {
            var (start, end) = cilRanges[block];
            if (start != covered) return Decline("cil-range-gap");
            segments[block] = body.Instructions.Skip(start).Take(end - start).ToList();
            covered = end;
        }
        if (covered != body.Instructions.Count) return Decline("cil-range-tail");
        var emittedIndex = emittedOrder
            .Select((block, index) => (block, index))
            .ToDictionary(pair => pair.block, pair => pair.index);

        // Protected blocks per clause first, so region extension for one
        // clause can never absorb another clause's protected code or
        // continuation. Overlapping protected sets (nested regions) decline
        // per clause rather than guessing a nesting the proof did not name.
        var protectedByInput = new List<NativeBlock>?[inputs.Count];
        var continuationByInput = new NativeBlock?[inputs.Count];
        var reserved = new HashSet<NativeBlock>();
        for (var i = 0; i < inputs.Count; i++)
        {
            var plan = inputs[i].Plan;
            var blocks = new List<NativeBlock>();
            var straddles = false;
            foreach (var block in emittedOrder)
            {
                var blockStart = block.Va - imageBase;
                var blockEnd = graph.Instructions[block.End - 1].NextIP - imageBase;
                if (!plan.ProtectedRanges.Any(r => blockStart < r.EndRva && blockEnd > r.StartRva))
                    continue;
                if (!plan.ProtectedRanges.Any(r => blockStart >= r.StartRva && blockEnd <= r.EndRva))
                    straddles = true;
                else
                    blocks.Add(block);
            }
            if (straddles) { Decline("block-straddles-range"); continue; }
            protectedByInput[i] = blocks;
            foreach (var block in blocks) reserved.Add(block);
            continuationByInput[i] = graph.BlockAt(imageBase + plan.ContinuationRva);
            if (continuationByInput[i] is { } cont) reserved.Add(cont);
        }

        var prepared = new List<PreparedRegion>();
        for (var i = 0; i < inputs.Count; i++)
        {
            if (protectedByInput[i] is not { } protectedBlocks) continue;
            var region = PrepareRegion(i);
            if (region is not null) prepared.Add(region);

            PreparedRegion? PrepareRegion(int index)
            {
                // Range-suffix retry: when a predecessor branches into the
                // start of a later protected range, emit the suffix ranges
                // as the try and leave the earlier ranges unemitted exactly
                // as they are today, rather than declining the whole clause
                // or widening the catch over the predecessor.
                var allRanges = inputs[index].Plan.ProtectedRanges;
                var suffixStart = 0;
                while (true)
                {
                    var ranges = allRanges.Skip(suffixStart).ToList();
                    var blocks = new List<NativeBlock>();
                    var straddles = false;
                    foreach (var block in emittedOrder)
                    {
                        var blockStart = block.Va - imageBase;
                        var blockEnd = graph.Instructions[block.End - 1].NextIP - imageBase;
                        if (!ranges.Any(r => blockStart < r.EndRva && blockEnd > r.StartRva))
                            continue;
                        if (!ranges.Any(r => blockStart >= r.StartRva && blockEnd <= r.EndRva))
                            straddles = true;
                        else
                            blocks.Add(block);
                    }
                    if (straddles)
                    {
                        Decline("block-straddles-range");
                        return null;
                    }
                    var (region, failReason, entryTarget) =
                        PrepareCore(index, blocks, ranges);
                    if (region is not null) return region;
                    var retryFrom = -1;
                    if (failReason is not null
                        && failReason.StartsWith("entry-branch-into-try", StringComparison.Ordinal)
                        && entryTarget is not null)
                    {
                        for (var k = suffixStart + 1; k < allRanges.Count; k++)
                            if (entryTarget.Va - imageBase == allRanges[k].StartRva)
                            {
                                retryFrom = k;
                                break;
                            }
                    }
                    if (retryFrom < 0)
                    {
                        if (failReason is not null) Decline(failReason);
                        return null;
                    }
                    ShapeCounters.Hit(
                        $"eh-emit-range-suffix:ranges{allRanges.Count}:from{retryFrom}");
                    suffixStart = retryFrom;
                }
            }

            (PreparedRegion?, string?, NativeBlock?) PrepareCore(
                int index,
                List<NativeBlock> protectedBlocks,
                IReadOnlyList<(uint StartRva, uint EndRva)> ranges)
            {
                string? failReason = null;
                NativeBlock? entryTarget = null;
                var input = inputs[index];
                var plan = input.Plan;
                var clause = input.Clause;
                var catchType = input.CatchType;
                (PreparedRegion?, string?, NativeBlock?) Fail(string reason)
                {
                    failReason = reason;
                    return (null, failReason, entryTarget);
                }

                if (catchType.IsValueType || catchType is GenericParameterSignature
                    || Expr.KindOf(catchType) != ValueKind.Ref)
                    return Fail("catch-type-form");
                if (plan.FrameForm is not ("mov-rdx" or "direct-rdx" or "lea-rdx"))
                    return Fail($"frame-form:{plan.FrameForm}");
                var continuation = continuationByInput[index];
                if (continuation is null) return Fail("continuation-block-missing");
                if (continuation.IsTrap || continuation.IsPadding
                    || inlineJoinBlocks.Contains(continuation)
                    || !cilRanges.ContainsKey(continuation))
                    return Fail("continuation-block-form");
                if (protectedBlocks.Count == 0) return Fail("no-protected-blocks");
                if (protectedBlocks.Contains(continuation)) return Fail("continuation-protected");
                for (var j = 0; j < inputs.Count; j++)
                {
                    if (j == index || protectedByInput[j] is not { } other) continue;
                    if (protectedBlocks.Any(other.Contains))
                        return Fail("protected-overlap");
                }
                foreach (var block in graph.Blocks)
                {
                    var blockStart = block.Va - imageBase;
                    var blockEnd = graph.Instructions[block.End - 1].NextIP - imageBase;
                    if (!ranges.Any(r => blockStart < r.EndRva && blockEnd > r.StartRva))
                        continue;
                    if (inlineJoinBlocks.Contains(block)) return Fail("inline-join-in-try");
                    if (!protectedBlocks.Contains(block) && !block.IsPadding && !block.IsTrap)
                        return Fail("unemitted-block-in-try");
                }

                var firstProtected = protectedBlocks[0];
                var includedSet = protectedBlocks.ToHashSet();

                // Native successors of a predecessor that land inside the
                // region: a branch target and/or the fallthrough block.
                HashSet<NativeBlock> EntryTargets(NativeBlock pred)
                {
                    var targets = new HashSet<NativeBlock>();
                    var last = graph.Instructions[pred.End - 1];
                    if (last.FlowControl is FlowControl.ConditionalBranch
                        or FlowControl.UnconditionalBranch
                        && graph.BlockAt(last.NearBranchTarget) is { } branchTarget
                        && includedSet.Contains(branchTarget))
                        targets.Add(branchTarget);
                    if (last.FlowControl != FlowControl.UnconditionalBranch
                        && last.FlowControl != FlowControl.Return
                        && graph.BlockAt(last.NextIP) is { } fallthrough
                        && includedSet.Contains(fallthrough))
                        targets.Add(fallthrough);
                    return targets;
                }
                bool IsTrampolineCandidate(NativeBlock pred)
                {
                    if (includedSet.Contains(pred)) return false;
                    var targets = EntryTargets(pred);
                    return targets.Count == 1 && targets.Contains(firstProtected);
                }
                var hasTrampolineCandidate = includedSet
                    .SelectMany(b => b.Predecessors).Any(IsTrampolineCandidate);

                // Region extension: a predecessor branching into the middle
                // of the region can be included in the try only when proven
                // non-throwing. Including a throwing block would widen the
                // catch beyond the proven protected ranges. A predecessor
                // entering only at the anchor needs no inclusion: it enters
                // through the trampoline instead, keeping its own work
                // outside the catch. Extension never absorbs another
                // clause's protected blocks or continuation, and never moves
                // the anchor when a trampoline entry targets it.
                bool CanInclude(NativeBlock pred)
                {
                    if (pred == continuation || pred.IsTrap || pred.IsPadding
                        || inlineJoinBlocks.Contains(pred)
                        || reserved.Contains(pred) && !protectedBlocks.Contains(pred)
                        || !segments.TryGetValue(pred, out var segment))
                        return false;
                    foreach (var ins in segment)
                        if (!NonThrowingSegmentOp(ins.OpCode.Code)) return false;
                    for (var n = pred.Start; n < pred.End; n++)
                    {
                        var native = graph.Instructions[n];
                        if (native.FlowControl == FlowControl.Call
                            || native.Mnemonic is Mnemonic.Div or Mnemonic.Idiv
                                or Mnemonic.Int3 or Mnemonic.Ud2)
                            return false;
                    }
                    return true;
                }
                var extended = true;
                while (extended && includedSet.Count - protectedBlocks.Count <= 8)
                {
                    extended = false;
                    var currentAnchor = emittedOrder.First(includedSet.Contains);
                    var anchorIndex = emittedIndex[currentAnchor];
                    foreach (var block in includedSet.ToList())
                        foreach (var pred in block.Predecessors)
                        {
                            if (includedSet.Contains(pred) || IsTrampolineCandidate(pred))
                                continue;
                            var isFallthroughEntry = block == currentAnchor
                                && anchorIndex > 0 && emittedOrder[anchorIndex - 1] == pred
                                && graph.Instructions[pred.End - 1].NextIP == block.Va;
                            if (isFallthroughEntry || !CanInclude(pred)) continue;
                            if (hasTrampolineCandidate
                                && emittedIndex.TryGetValue(pred, out var predPos)
                                && predPos < anchorIndex)
                                continue;
                            includedSet.Add(pred);
                            extended = true;
                        }
                }
                if (includedSet.Count - protectedBlocks.Count > 8)
                    return Fail("entry-extension-too-large");
                var includedBlocks = emittedOrder.Where(includedSet.Contains).ToList();
                var anchor = includedBlocks[0];
                var firstIndex = emittedIndex[anchor];
                var needsTrampoline = false;

                // Entry only by fallthrough into the anchor, or by branch to
                // the anchor redirected through the trampoline. Any other
                // entry into the region declines with the predecessor shape
                // counted generically.
                foreach (var block in includedBlocks)
                    foreach (var pred in block.Predecessors)
                    {
                        if (includedSet.Contains(pred)) continue;
                        var isFallthroughEntry = block == anchor
                            && firstIndex > 0 && emittedOrder[firstIndex - 1] == pred
                            && graph.Instructions[pred.End - 1].NextIP == block.Va
                            && graph.Instructions[pred.End - 1].FlowControl
                                != FlowControl.UnconditionalBranch;
                        if (isFallthroughEntry) continue;
                        var targets = EntryTargets(pred);
                        if (anchor == firstProtected && targets.Count == 1
                            && targets.Contains(anchor))
                        {
                            needsTrampoline = true;
                            continue;
                        }
                        var predIndex = emittedIndex.TryGetValue(pred, out var pi) ? pi : -1;
                        var predLast = graph.Instructions[pred.End - 1];
                        var predSegOps = segments.TryGetValue(pred, out var predSegment)
                            ? predSegment.Select(x => x.OpCode.Code).ToList()
                            : [];
                        string SegSummary()
                        {
                            if (predSegOps.Count == 0) return "unemitted";
                            var kinds = new List<string>();
                            if (predSegOps.Any(c => c is CilCode.Call or CilCode.Callvirt
                                or CilCode.Calli or CilCode.Newobj or CilCode.Newarr))
                                kinds.Add("call");
                            if (predSegOps.Any(c => c is CilCode.Ldfld or CilCode.Ldsfld
                                or CilCode.Stfld or CilCode.Stsfld or CilCode.Ldflda
                                or CilCode.Ldsflda))
                                kinds.Add("field");
                            if (predSegOps.Any(c => c is CilCode.Ldelem or CilCode.Stelem
                                or CilCode.Ldelema or CilCode.Ldlen
                                or CilCode.Ldelem_I or CilCode.Ldelem_I1 or CilCode.Ldelem_I2
                                or CilCode.Ldelem_I4 or CilCode.Ldelem_I8 or CilCode.Ldelem_R4
                                or CilCode.Ldelem_R8 or CilCode.Ldelem_Ref
                                or CilCode.Ldelem_U1 or CilCode.Ldelem_U2 or CilCode.Ldelem_U4
                                or CilCode.Stelem_I or CilCode.Stelem_I1 or CilCode.Stelem_I2
                                or CilCode.Stelem_I4 or CilCode.Stelem_I8 or CilCode.Stelem_R4
                                or CilCode.Stelem_R8 or CilCode.Stelem_Ref))
                                kinds.Add("array");
                            if (predSegOps.Any(c => c is CilCode.Div or CilCode.Div_Un
                                or CilCode.Rem or CilCode.Rem_Un))
                                kinds.Add("div");
                            if (predSegOps.Any(c => c is CilCode.Castclass or CilCode.Unbox
                                or CilCode.Unbox_Any or CilCode.Box))
                                kinds.Add("cast");
                            if (predSegOps.Any(c => c.ToString().StartsWith(
                                "Conv_Ovf", StringComparison.Ordinal)))
                                kinds.Add("ovf");
                            return kinds.Count == 0 ? "plain" : string.Join("-", kinds);
                        }
                        var nativeCall = false;
                        var nativeDiv = false;
                        for (var n = pred.Start; n < pred.End; n++)
                        {
                            nativeCall |= graph.Instructions[n].FlowControl == FlowControl.Call;
                            nativeDiv |= graph.Instructions[n].Mnemonic
                                is Mnemonic.Div or Mnemonic.Idiv;
                        }
                        entryTarget = block;
                        return Fail(
                            $"entry-branch-into-try:targetfirst{(block == firstProtected ? "yes" : "no")}"
                            + $":targetpos{Math.Min(includedBlocks.IndexOf(block), 8)}"
                            + $":predpos{(predIndex < 0 ? "unemitted" : predIndex < firstIndex ? "before" : "after")}"
                            + $":predlast{predLast.Mnemonic}:predseg{SegSummary()}"
                            + $":nativecall{(nativeCall ? "yes" : "no")}"
                            + $":nativediv{(nativeDiv ? "yes" : "no")}"
                            + $":targets{targets.Count}"
                            + $":predpreds{Math.Min(pred.Predecessors.Count, 4)}"
                            + $":predcont{(pred == continuation ? "yes" : "no")}"
                            + $":protected{Math.Min(protectedBlocks.Count, 8)}"
                            + $":ranges{Math.Min(ranges.Count, 4)}"
                            + $":targetprotected{(protectedBlocks.Contains(block) ? "yes" : "no")}"
                            + $":extended{includedBlocks.Count - protectedBlocks.Count}");
                    }

                var protectedSet = includedSet;
                var protectedInstructions = includedBlocks
                    .SelectMany(b => segments[b])
                    .ToHashSet(EqualityComparer<CilInstruction>.Create(
                        (a, b) => ReferenceEquals(a, b),
                        x => System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode(x)));
                var anchorFirst = segments[anchor][0];

                // No return or switch exit from inside the region in this
                // slice, and no branch from outside into it except to the
                // anchor, which the trampoline absorbs.
                foreach (var block in emittedOrder)
                    foreach (var ins in segments[block])
                    {
                        if (protectedSet.Contains(block))
                        {
                            if (ins.OpCode.Code == CilCode.Ret) return Fail("ret-in-try");
                            if (ins.OpCode.Code == CilCode.Switch) return Fail("switch-in-try");
                            continue;
                        }
                        var targets = new List<CilInstruction>();
                        if (ins.Operand is CilInstructionLabel label
                            && label.Instruction is { } branchTarget)
                            targets.Add(branchTarget);
                        else if (ins.Operand is CilInstructionLabel[] labels)
                            targets.AddRange(labels
                                .Select(l => l.Instruction)
                                .OfType<CilInstruction>());
                        foreach (var target in targets)
                        {
                            if (!protectedInstructions.Contains(target)) continue;
                            if (ReferenceEquals(target, anchorFirst)
                                && anchor == firstProtected)
                            {
                                needsTrampoline = true;
                                continue;
                            }
                            var owner = includedBlocks.First(
                                b => segments[b].Any(x => ReferenceEquals(x, target)));
                            var atStart = segments[owner][0] == target;
                            return Fail(
                                $"branch-into-try:{ins.OpCode.Code}:{(atStart ? "block-start" : "mid-block")}"
                                + $":ownerfirst{(owner == firstProtected ? "yes" : "no")}"
                                + $":targetop{target.OpCode.Code}");
                        }
                    }

                if (!snapshots.TryGetValue(firstProtected, out var tryEntry)
                    || !snapshots.TryGetValue(continuation, out var contEntry))
                    return Fail("snapshot-missing");
                var frameDelta = tryEntry.RspDelta;

                // Indexed parent-slot handler bodies (buffer element store
                // plus counter increment) decline until the buffer's identity
                // is proven: a stack buffer has no local in the lifted body
                // unless a snapshot slot names an array/span local at the
                // buffer base, the index register is proven to hold the
                // counter local, and the stored register is proven to hold
                // the exception object. The counter names each missing piece
                // generically, including whether any snapshot names the
                // buffer or counter slot at all.
                foreach (var op in plan.Ops.Where(o => o.Kind == "store-indexed-slot-reg"))
                {
                    string SlotForm(BlockEntrySnapshot snap, long displacement)
                    {
                        var key = displacement - frameDelta;
                        return snap.Slots.TryGetValue(key, out var value)
                            ? value is LocalExpr local
                                ? $"local:{Expr.KindOf(local.Local.VariableType)}"
                                    + $":{(local.Local.VariableType is SzArrayTypeSignature ? "array" : "nonarray")}"
                                : value.GetType().Name
                            : "absent";
                    }
                    string AnySnapshotForm(long displacement)
                    {
                        var forms = snapshots.Values
                            .Select(snap => SlotForm(snap, displacement))
                            .Where(form => form != "absent")
                            .Distinct().Take(3).ToList();
                        return forms.Count == 0 ? "absent" : string.Join("-", forms);
                    }
                    var counterOp = plan.Ops.FirstOrDefault(o =>
                        o.Kind.StartsWith("load-slot", StringComparison.Ordinal)
                        && o.Register.GetFullRegister() == op.Register.GetFullRegister());
                    var srcFromCatch = plan.Ops.Any(o =>
                        o.Kind.StartsWith("load-slot", StringComparison.Ordinal)
                        && o.Register.GetFullRegister() == op.SourceRegister.GetFullRegister()
                        && o.Displacement == clause.CatchObjectDisplacement + plan.FrameDisplacement);
                    var contOps = string.Join("-", segments[continuation]
                        .Select(x => x.OpCode.Code.ToString()).Take(6));
                    return Fail(
                        $"indexed-slot-buffer-identity:index{op.Register}:scale{op.Immediate}"
                        + $":size{op.Size}:src{op.SourceRegister}"
                        + $":srcfromcatch{(srcFromCatch ? "yes" : "no")}"
                        + $":buffer{SlotForm(contEntry, op.Displacement)}"
                        + $":bufferany{AnySnapshotForm(op.Displacement)}"
                        + $":counter{(counterOp is null ? "unloaded" : SlotForm(contEntry, counterOp.Displacement))}"
                        + $":counterany{(counterOp is null ? "unloaded" : AnySnapshotForm(counterOp.Displacement))}"
                        + $":contseg{contOps}"
                        + $":ops{string.Join("-", plan.Ops.Select(o => o.Kind).Take(5))}");
                }

                // Parent-frame slot identity.
                var catchSlotDisp = clause.CatchObjectDisplacement + plan.FrameDisplacement;
                var slotLocals = new Dictionary<long, CilLocalVariable>();
                foreach (var op in plan.Ops.Where(o => o.Kind.Contains("slot")))
                {
                    if (op.Displacement == catchSlotDisp) continue;
                    if (slotLocals.ContainsKey(op.Displacement)) continue;
                    var key = op.Displacement - frameDelta;
                    if (!contEntry.Slots.TryGetValue(key, out var contValue)
                        || contValue is not LocalExpr localExpr)
                    {
                        var nearKeys = string.Join("+", contEntry.Slots
                            .Where(pair => Math.Abs(pair.Key - key) <= 0x80)
                            .OrderBy(pair => pair.Key)
                            .Select(pair => $"{pair.Key - key}:{pair.Value.GetType().Name}"));
                        return Fail(
                            $"slot-not-local-at-continuation:{(contValue is null ? "absent" : contValue.GetType().Name)}"
                            + $":framedelta{frameDelta}:nearkeys{(nearKeys.Length == 0 ? "none" : nearKeys)}");
                    }
                    foreach (var block in includedBlocks)
                    {
                        if (!snapshots.TryGetValue(block, out var snap)) continue;
                        if (snap.Slots.TryGetValue(key, out var value)
                            && value is not LocalExpr { Local: var seenLocal }
                            || snap.Slots.TryGetValue(key, out value)
                            && value is LocalExpr other && other.Local != localExpr.Local)
                            return Fail(
                                $"slot-value-in-try:{(value is null ? "absent" : value.GetType().Name)}");
                    }
                    var includedNative = includedBlocks
                        .SelectMany(b => Enumerable.Range(b.Start, b.End - b.Start)).ToHashSet();
                    for (var n = 0; n < graph.Instructions.Count; n++)
                    {
                        var ins = graph.Instructions[n];
                        var rva = ins.IP - imageBase;
                        if (!includedNative.Contains(n)
                            && !ranges.Any(r => rva >= r.StartRva && rva < r.EndRva))
                            continue;
                        if (ins.Op0Kind == OpKind.Memory
                            && ins.MemoryBase is Register.RSP or Register.RBP
                            && ins.MemoryIndex == Register.None
                            && (long)ins.MemoryDisplacement64 == op.Displacement)
                            return Fail("slot-stored-in-try");
                    }
                    slotLocals[op.Displacement] = localExpr.Local;
                }

                // Build the handler body. The exception object is popped
                // unless a handler operation loads the catch slot, which
                // binds it to a typed local first.
                var handler = new List<CilInstruction>();
                var usesException = plan.Ops.Any(o =>
                    o.Kind.StartsWith("load-slot", StringComparison.Ordinal)
                    && o.Displacement == catchSlotDisp);
                CilLocalVariable? exceptionLocal = null;
                if (plan.Async is { } completion)
                {
                    // The native continuation restores only the parent frame.
                    // No value, branch or additional work may be inferred here.
                    if (plan.Ops.Count != 0 || includedBlocks.Count != protectedBlocks.Count
                        || segments[continuation].Where(i => i.OpCode.Code != CilCode.Nop).ToArray()
                            is not [{ OpCode.Code: CilCode.Ret }]) return Fail("async-exit");
                    exceptionLocal = new CilLocalVariable(catchType);
                    handler.Add(new CilInstruction(CilOpCodes.Stloc, exceptionLocal));
                    handler.Add(new CilInstruction(CilOpCodes.Ldarg_0));
                    handler.Add(new CilInstruction(CilOpCodes.Ldc_I4, -2));
                    handler.Add(new CilInstruction(CilOpCodes.Stfld, completion.State));
                    handler.Add(new CilInstruction(CilOpCodes.Ldarg_0));
                    handler.Add(new CilInstruction(CilOpCodes.Ldflda, completion.Builder));
                    handler.Add(new CilInstruction(CilOpCodes.Ldloc, exceptionLocal));
                    handler.Add(new CilInstruction(CilOpCodes.Call, completion.SetException));
                    // The continuation proof requires EAX to be overwritten.
                    if (completion.SetException.Name == "TrySetException")
                        handler.Add(new CilInstruction(CilOpCodes.Pop));
                }
                else if (usesException)
                {
                    exceptionLocal = newLocal(catchType);
                    handler.Add(new CilInstruction(CilOpCodes.Stloc, exceptionLocal));
                }
                else
                {
                    handler.Add(new CilInstruction(CilOpCodes.Pop));
                }

                var regValues = new Dictionary<Register, Expr>();
                var corlib = ctx.Module.CorLibTypeFactory;
                foreach (var op in plan.Ops)
                {
                    switch (op.Kind)
                    {
                        case "inc-slot" or "dec-slot" or "add-slot-imm":
                        {
                            if (!slotLocals.TryGetValue(op.Displacement, out var local))
                                return Fail("slot-op-unbound");
                            var kind = Expr.KindOf(local.VariableType);
                            if (op.Size == 4 && kind != ValueKind.I4
                                || op.Size == 8 && kind != ValueKind.I8
                                || op.Size is not (4 or 8))
                                return Fail($"slot-arith-kind:size{op.Size}:{kind}");
                            handler.Add(new CilInstruction(CilOpCodes.Ldloc, local));
                            handler.Add(op.Size == 8
                                ? new CilInstruction(CilOpCodes.Ldc_I8, op.Immediate)
                                : new CilInstruction(CilOpCodes.Ldc_I4, (int)op.Immediate));
                            handler.Add(new CilInstruction(CilOpCodes.Add));
                            handler.Add(new CilInstruction(CilOpCodes.Stloc, local));
                            break;
                        }
                        case "store-slot-imm":
                        {
                            if (!slotLocals.TryGetValue(op.Displacement, out var local))
                                return Fail("slot-op-unbound");
                            var kind = Expr.KindOf(local.VariableType);
                            if (kind is not (ValueKind.I4 or ValueKind.I8))
                                return Fail($"slot-store-imm-kind:{kind}");
                            handler.Add(kind == ValueKind.I8
                                ? new CilInstruction(CilOpCodes.Ldc_I8, op.Immediate)
                                : new CilInstruction(CilOpCodes.Ldc_I4, (int)op.Immediate));
                            handler.Add(new CilInstruction(CilOpCodes.Stloc, local));
                            break;
                        }
                        case "store-slot-reg":
                        {
                            if (!slotLocals.TryGetValue(op.Displacement, out var local))
                                return Fail("slot-op-unbound");
                            if (!regValues.TryGetValue(op.SourceRegister.GetFullRegister(), out var value))
                                return Fail("store-slot-reg-unbound");
                            if (!EmitStoreValue(handler, value, local))
                                return Fail("store-slot-reg-value-form");
                            break;
                        }
                        case "load-slot" or "load-slot-extend":
                        {
                            Expr value;
                            if (op.Displacement == catchSlotDisp)
                            {
                                if (exceptionLocal is null || op.Size != 8)
                                    return Fail("catch-slot-load-form");
                                value = new LocalExpr(exceptionLocal);
                            }
                            else
                            {
                                if (!slotLocals.TryGetValue(op.Displacement, out var local))
                                    return Fail("slot-op-unbound");
                                value = new LocalExpr(local);
                                if (op.Kind == "load-slot-extend" && op.Size == 4
                                    && Expr.KindOf(local.VariableType) == ValueKind.I4)
                                    value = new ConvExpr(value, corlib.Int64);
                            }
                            regValues[op.Register.GetFullRegister()] = value;
                            break;
                        }
                        case "mov-reg-imm":
                            regValues[op.Register.GetFullRegister()] =
                                new ConstExpr(op.Immediate, op.Size == 8 ? ValueKind.I8 : ValueKind.I4);
                            break;
                        case "mov-reg-reg":
                            if (!regValues.TryGetValue(op.SourceRegister.GetFullRegister(), out var copy))
                                return Fail("mov-reg-reg-unbound");
                            regValues[op.Register.GetFullRegister()] = copy;
                            break;
                        case "lea-continuation":
                            regValues[op.Register.GetFullRegister()] =
                                new ConstExpr(0, ValueKind.Native);
                            break;
                        default:
                            return Fail($"handler-op:{op.Kind}");
                    }
                }

                var handlerLiveValues = new List<Expr>();
                foreach (var (reg, value) in regValues)
                {
                    if (!continuation.LiveIn.Contains(reg)) continue;
                    if (!contEntry.Registers.TryGetValue(reg, out var contValue)
                        || contValue is not LocalExpr localExpr)
                        return Fail(
                            $"handler-reg-livein:{(contValue is null ? "absent" : contValue.GetType().Name)}");
                    if (!EmitStoreValue(handler, value, localExpr.Local))
                        return Fail("handler-reg-value-form");
                    handlerLiveValues.Add(value);
                }
                handler.Add(new CilInstruction(CilOpCodes.Leave, continuation.Label));

                var region = new PreparedRegion
                {
                    Input = input,
                    Continuation = continuation,
                    ProtectedBlocks = protectedBlocks,
                    IncludedBlocks = includedBlocks,
                    IncludedSet = includedSet,
                    ProtectedInstructions = protectedInstructions,
                    Handler = handler,
                    HandlerLiveValues = handlerLiveValues,
                    PendingException = plan.Async is null ? null : exceptionLocal,
                    NeedsTrampoline = needsTrampoline,
                    RangesCount = ranges.Count,
                };
                region.TrampolineLabel.Instruction = region.Trampoline;
                return (region, null, null);
            }
        }

        if (prepared.Count == 0) return false;
        prepared.Sort((a, b) => emittedIndex[a.Anchor].CompareTo(emittedIndex[b.Anchor]));

        // Attempt the full clause set first, then smaller sets: sequential
        // emission means one clause failing its rebuild proof does not
        // block siblings that prove cleanly on their own.
        var attempts = new List<List<PreparedRegion>>();
        for (var size = prepared.Count; size >= 1; size--)
            foreach (var subset in Combinations(prepared, size))
                attempts.Add(subset);
        string? lastReason = null;
        foreach (var attempt in attempts)
        {
            if (TryRebuild(attempt, out var reason)) return true;
            lastReason = reason;
        }
        return Decline($"stack-imbalance:{lastReason ?? "unknown"}");

        static IEnumerable<List<PreparedRegion>> Combinations(
            List<PreparedRegion> items, int size)
        {
            if (size == items.Count) { yield return [.. items]; yield break; }
            if (size == 1)
            {
                foreach (var item in items) yield return [item];
                yield break;
            }
            for (var i = 0; i <= items.Count - size; i++)
                foreach (var rest in Combinations(items.Skip(i + 1).ToList(), size - 1))
                    yield return [items[i], .. rest];
        }

        bool TryRebuild(List<PreparedRegion> regions, out string? reason)
        {
            reason = null;
            // Snapshot label targets and instruction operands so a failed
            // attempt (trampoline redirects, continuation routing) leaves
            // the lifted body exactly as it was for the next attempt.
            var labelSnapshot = new Dictionary<CilInstructionLabel, CilInstruction?>();
            var operandSnapshot = new Dictionary<CilInstruction, object?>(
                ReferenceEqualityComparer.Instance);
            void SnapshotLabel(CilInstructionLabel? label)
            {
                if (label is not null && !labelSnapshot.ContainsKey(label))
                    labelSnapshot[label] = label.Instruction;
            }
            foreach (var block in emittedOrder)
            {
                SnapshotLabel(block.Label);
                foreach (var ins in segments[block])
                {
                    operandSnapshot[ins] = ins.Operand;
                    if (ins.Operand is CilInstructionLabel label) SnapshotLabel(label);
                    else if (ins.Operand is CilInstructionLabel[] labels)
                        foreach (var l in labels) SnapshotLabel(l);
                }
            }
            foreach (var region in regions)
                foreach (var ins in region.Handler)
                {
                    operandSnapshot[ins] = ins.Operand;
                    if (ins.Operand is CilInstructionLabel label) SnapshotLabel(label);
                }
            void Restore()
            {
                foreach (var (label, target) in labelSnapshot) label.Instruction = target;
                foreach (var (ins, operand) in operandSnapshot) ins.Operand = operand;
            }

            PreparedRegion? RegionOf(NativeBlock block) =>
                regions.FirstOrDefault(r => r.IncludedSet.Contains(block));
            PreparedRegion? AnchorRegionOf(CilInstruction target) =>
                regions.FirstOrDefault(r =>
                    ReferenceEquals(segments[r.Anchor][0], target));

            var newOrder = new List<NativeBlock>();
            foreach (var block in emittedOrder)
            {
                var anchorRegion = regions.FirstOrDefault(r => r.Anchor == block);
                if (anchorRegion is not null) newOrder.AddRange(anchorRegion.IncludedBlocks);
                if (RegionOf(block) is null) newOrder.Add(block);
            }
            var originalNext = new Dictionary<NativeBlock, NativeBlock?>();
            for (var i = 0; i < emittedOrder.Count; i++)
                originalNext[emittedOrder[i]] =
                    i + 1 < emittedOrder.Count ? emittedOrder[i + 1] : null;

            var rebuilt = new List<CilInstruction>();
            for (var i = 0; i < newOrder.Count; i++)
            {
                var block = newOrder[i];
                var region = RegionOf(block);
                var segment = segments[block];
                if (region is not null && block == region.Anchor && region.NeedsTrampoline)
                    rebuilt.Add(region.Trampoline);
                var rewritten = new List<CilInstruction>();
                foreach (var ins in segment)
                {
                    if (region is not null
                        && ins.Operand is CilInstructionLabel exitLabel
                        && exitLabel.Instruction is { } exitTarget
                        && !region.ProtectedInstructions.Contains(exitTarget))
                    {
                        var label = AnchorRegionOf(exitTarget) is { NeedsTrampoline: true } other
                            ? other.TrampolineLabel
                            : exitLabel;
                        if (ins.OpCode.Code == CilCode.Br)
                        {
                            rewritten.Add(new CilInstruction(CilOpCodes.Leave, label));
                            continue;
                        }
                        if (ins.OpCode.Code is CilCode.Brtrue or CilCode.Brfalse)
                        {
                            var skip = new CilInstructionLabel();
                            rewritten.Add(new CilInstruction(
                                ins.OpCode.Code == CilCode.Brtrue
                                    ? CilOpCodes.Brfalse : CilOpCodes.Brtrue, skip));
                            rewritten.Add(new CilInstruction(CilOpCodes.Leave, label));
                            var nop = new CilInstruction(CilOpCodes.Nop);
                            skip.Instruction = nop;
                            rewritten.Add(nop);
                            continue;
                        }
                        reason = $"conditional-exit-form:{ins.OpCode.Code}";
                        Restore();
                        return false;
                    }
                    if (region is null)
                    {
                        // Branches from outside a region to its anchor enter
                        // through the trampoline; the try itself is entered
                        // only by fallthrough.
                        if (ins.Operand is CilInstructionLabel label
                            && label.Instruction is { } target
                            && AnchorRegionOf(target) is { NeedsTrampoline: true } anchorRegion)
                            ins.Operand = anchorRegion.TrampolineLabel;
                        else if (ins.Operand is CilInstructionLabel[] labels)
                            for (var n = 0; n < labels.Length; n++)
                                if (labels[n].Instruction is { } switchTarget
                                    && AnchorRegionOf(switchTarget)
                                        is { NeedsTrampoline: true } switchRegion)
                                    labels[n] = switchRegion.TrampolineLabel;
                    }
                    rewritten.Add(ins);
                }
                rebuilt.AddRange(rewritten);

                var endsWithTransfer = rewritten.Count > 0 && rewritten[^1].OpCode.Code
                    is CilCode.Br or CilCode.Leave or CilCode.Ret or CilCode.Throw
                    or CilCode.Switch or CilCode.Rethrow;
                var fallthrough = originalNext[block];
                var nextInNewOrder = i + 1 < newOrder.Count ? newOrder[i + 1] : null;
                var handlerRegion = regions.FirstOrDefault(
                    r => block == r.IncludedBlocks[^1]);
                if (!endsWithTransfer && fallthrough is not null
                    && (handlerRegion is not null || nextInNewOrder != fallthrough))
                {
                    var fallthroughRegion = RegionOf(fallthrough);
                    if (fallthroughRegion is not null && fallthroughRegion != region
                        && fallthrough != fallthroughRegion.Anchor)
                    {
                        reason = "fallthrough-into-try";
                        Restore();
                        return false;
                    }
                    var label = fallthroughRegion is { NeedsTrampoline: true }
                        && fallthrough == fallthroughRegion.Anchor
                        && fallthroughRegion != region
                        ? fallthroughRegion.TrampolineLabel
                        : fallthrough.Label;
                    rebuilt.Add(region is not null && fallthroughRegion != region
                        ? new CilInstruction(CilOpCodes.Leave, label)
                        : new CilInstruction(CilOpCodes.Br, label));
                }
                else if (!endsWithTransfer && fallthrough is null && region is not null)
                {
                    var label = AnchorRegionOf(
                            segments[region.Continuation][0]) is { NeedsTrampoline: true } other
                        ? other.TrampolineLabel
                        : region.Continuation.Label;
                    rebuilt.Add(new CilInstruction(CilOpCodes.Leave, label));
                }

                if (handlerRegion is not null)
                {
                    var handler = handlerRegion.Handler;
                    for (var n = 0; n < handler.Count; n++)
                    {
                        var ins = handler[n];
                        if (n == handler.Count - 1
                            && ins.Operand is CilInstructionLabel leaveLabel
                            && leaveLabel.Instruction is { } leaveTarget
                            && AnchorRegionOf(leaveTarget)
                                is { NeedsTrampoline: true } leaveRegion
                            && leaveRegion != handlerRegion)
                        {
                            ins = new CilInstruction(
                                CilOpCodes.Leave, leaveRegion.TrampolineLabel);
                        }
                        if (n == handler.Count - 1) handlerRegion.HandlerLeave = ins;
                        rebuilt.Add(ins);
                    }
                }
            }

            var handlerFirsts = regions.Select(r => r.Handler[0]).ToList();
            var tryFirsts = regions.Select(r => segments[r.Anchor][0]).ToList();
            var analysis = AnalyzeStack(rebuilt, handlerFirsts, tryFirsts, returnType);
            if (!analysis.Ok)
            {
                // Continuation value-slot routing per region, re-analysing
                // after each routed region.
                foreach (var region in regions)
                {
                    if (analysis.Ok) break;
                    var (routed, routeReason) = TryRouteContinuationValue(
                        ctx, rebuilt, analysis, segments[region.Continuation][0],
                        region.HandlerLeave!, region.HandlerLiveValues,
                        newLocal, returnType);
                    if (!routed) { reason = routeReason; continue; }
                    ShapeCounters.Hit($"eh-emit-routed:{routeReason}");
                    analysis = AnalyzeStack(rebuilt, handlerFirsts, tryFirsts, returnType);
                    if (!analysis.Ok) reason = $"routed-recheck:{analysis.Detail}";
                }
                if (!analysis.Ok)
                {
                    reason ??= analysis.Detail;
                    Restore();
                    return false;
                }
            }

            var handlerEnds = new Dictionary<PreparedRegion, CilInstruction>();
            foreach (var region in regions)
            {
                var leaveAt = rebuilt.FindIndex(
                    x => ReferenceEquals(x, region.HandlerLeave));
                var after = leaveAt >= 0 && leaveAt + 1 < rebuilt.Count
                    ? rebuilt[leaveAt + 1] : null;
                if (after is null)
                {
                    // The handler ends the body: branch to the continuation
                    // instead of a nop, so the body still ends in a transfer
                    // and no default-return gap is appended after it.
                    var label = AnchorRegionOf(segments[region.Continuation][0])
                            is { NeedsTrampoline: true } other
                        ? other.TrampolineLabel
                        : region.Continuation.Label;
                    after = new CilInstruction(CilOpCodes.Br, label);
                    rebuilt.Add(after);
                }
                handlerEnds[region] = after;
            }
            body.Instructions.Clear();
            foreach (var ins in rebuilt) body.Instructions.Add(ins);
            foreach (var region in regions)
            {
                if (region.PendingException is { } exception)
                {
                    body.LocalVariables.Add(exception);
                    ShapeCounters.Hit("async:eh:emitted:setexception");
                }
                var handlerStart = new CilInstructionLabel
                    { Instruction = region.Handler[0] };
                body.ExceptionHandlers.Add(new CilExceptionHandler
                {
                    HandlerType = CilExceptionHandlerType.Exception,
                    TryStart = new CilInstructionLabel
                        { Instruction = segments[region.Anchor][0] },
                    TryEnd = handlerStart,
                    HandlerStart = handlerStart,
                    HandlerEnd = new CilInstructionLabel
                        { Instruction = handlerEnds[region] },
                    ExceptionType = region.Input.CatchType.ToTypeDefOrRef(),
                });
                ShapeCounters.Hit(
                    $"eh-emit:ops{Math.Min(region.Input.Plan.Ops.Count, 8)}"
                    + $":ranges{Math.Min(region.RangesCount, 4)}"
                    + $":protected{Math.Min(region.ProtectedBlocks.Count, 8)}"
                    + $":extended{region.IncludedBlocks.Count - region.ProtectedBlocks.Count}"
                    + $":trampoline{(region.NeedsTrampoline ? "yes" : "no")}");
            }
            if (inputs.Count > 1)
                ShapeCounters.Hit(
                    $"eh-emit-multi:clauses{inputs.Count}:emitted{regions.Count}");
            return true;
        }
    }

    /// <summary>
    /// Segment operations that cannot raise a managed exception: local,
    /// argument, constant and branch work plus non-overflow arithmetic.
    /// Calls, field/array/indirect access, division, allocation, casts
    /// and overflow conversions are excluded — including such a block in
    /// a try would widen the catch beyond its proven protected ranges.
    /// </summary>
    private static bool NonThrowingSegmentOp(CilCode code) => code is
        CilCode.Nop or CilCode.Pop or CilCode.Dup
        or CilCode.Ldloc or CilCode.Ldloc_S or CilCode.Ldloc_0 or CilCode.Ldloc_1
        or CilCode.Ldloc_2 or CilCode.Ldloc_3 or CilCode.Ldloca or CilCode.Ldloca_S
        or CilCode.Stloc or CilCode.Stloc_S or CilCode.Stloc_0 or CilCode.Stloc_1
        or CilCode.Stloc_2 or CilCode.Stloc_3
        or CilCode.Ldarg or CilCode.Ldarg_S or CilCode.Ldarg_0 or CilCode.Ldarg_1
        or CilCode.Ldarg_2 or CilCode.Ldarg_3 or CilCode.Ldarga or CilCode.Ldarga_S
        or CilCode.Starg or CilCode.Starg_S
        or CilCode.Ldc_I4 or CilCode.Ldc_I4_S or CilCode.Ldc_I4_M1
        or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2
        or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4 or CilCode.Ldc_I4_5
        or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8
        or CilCode.Ldc_I8 or CilCode.Ldc_R4 or CilCode.Ldc_R8
        or CilCode.Ldstr or CilCode.Ldnull
        or CilCode.Br or CilCode.Br_S or CilCode.Brtrue or CilCode.Brtrue_S
        or CilCode.Brfalse or CilCode.Brfalse_S
        or CilCode.Beq or CilCode.Beq_S or CilCode.Bne_Un or CilCode.Bne_Un_S
        or CilCode.Bge or CilCode.Bge_S or CilCode.Bge_Un or CilCode.Bge_Un_S
        or CilCode.Bgt or CilCode.Bgt_S or CilCode.Bgt_Un or CilCode.Bgt_Un_S
        or CilCode.Ble or CilCode.Ble_S or CilCode.Ble_Un or CilCode.Ble_Un_S
        or CilCode.Blt or CilCode.Blt_S or CilCode.Blt_Un or CilCode.Blt_Un_S
        or CilCode.Add or CilCode.Sub or CilCode.Mul or CilCode.And or CilCode.Or
        or CilCode.Xor or CilCode.Shl or CilCode.Shr or CilCode.Shr_Un
        or CilCode.Neg or CilCode.Not
        or CilCode.Ceq or CilCode.Cgt or CilCode.Cgt_Un or CilCode.Clt or CilCode.Clt_Un
        or CilCode.Conv_I or CilCode.Conv_I1 or CilCode.Conv_I2 or CilCode.Conv_I4
        or CilCode.Conv_I8 or CilCode.Conv_U or CilCode.Conv_U1 or CilCode.Conv_U2
        or CilCode.Conv_U4 or CilCode.Conv_U8 or CilCode.Conv_R4 or CilCode.Conv_R8
        or CilCode.Conv_R_Un;

    /// <summary>
    /// Stack-depth simulation over the rebuilt body: every join must agree
    /// on depth, leaves must execute on an empty stack, and the handler
    /// entry starts with the exception object. The analysis records edges,
    /// joins and leave depths so a value-carrying continuation can be
    /// routed through a local (below) instead of declining outright; any
    /// other imbalance declines rather than emitting an invalid body.
    /// </summary>
    private sealed record StackEdge(int Source, int Target, int Depth, string Kind);

    private sealed record StackAnalysis(
        string? Fatal,
        int[] Depth,
        List<StackEdge> Edges,
        List<(int Target, int Existing, int Incoming)> Mismatches,
        List<(int Index, int Depth, int Target)> Leaves)
    {
        public bool Ok => Fatal is null && Mismatches.Count == 0
            && Leaves.All(l => l.Depth == 0);
        public string Detail => Fatal
            ?? (Mismatches.Count > 0
                ? $"mismatch{Mismatches[0].Existing}vs{Mismatches[0].Incoming}"
                : Leaves.Count > 0 ? $"leave-depth{Leaves.Max(l => l.Depth)}" : "unknown");
    }

    private static StackAnalysis AnalyzeStack(
        List<CilInstruction> rebuilt, IReadOnlyList<CilInstruction> handlerFirsts,
        IReadOnlyList<CilInstruction>? tryFirsts = null, TypeSignature? returnType = null)
    {
        var indexOf = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
        for (var i = 0; i < rebuilt.Count; i++) indexOf[rebuilt[i]] = i;
        var depth = new int[rebuilt.Count];
        Array.Fill(depth, -1);
        var edges = new List<StackEdge>();
        var mismatches = new List<(int, int, int)>();
        var leaves = new List<(int, int, int)>();
        StackAnalysis Done(string? fatal) => new(fatal, depth, edges, mismatches, leaves);
        var work = new Queue<(int Index, int Depth)>();
        work.Enqueue((0, 0));
        foreach (var handlerFirst in handlerFirsts)
            if (indexOf.TryGetValue(handlerFirst, out var handlerIndex))
                work.Enqueue((handlerIndex, 1));
        var tryFirstSet = tryFirsts is null
            ? null
            : tryFirsts.ToHashSet(ReferenceEqualityComparer.Instance);
        void Edge(int source, int target, int arriving, string kind)
        {
            edges.Add(new StackEdge(source, target, arriving, kind));
            work.Enqueue((target, arriving));
        }
        while (work.Count > 0)
        {
            var (i, d) = work.Dequeue();
            if (i < 0 || i >= rebuilt.Count) return Done("index-out-of-range");
            if (depth[i] >= 0)
            {
                if (depth[i] != d) mismatches.Add((i, depth[i], d));
                continue;
            }
            depth[i] = d;
            var ins = rebuilt[i];
            // A try region must be entered on an empty stack, a return
            // must carry exactly the return value, and no edge may fall
            // or branch into the handler entry.
            if (tryFirstSet is not null && tryFirstSet.Contains(ins) && d != 0)
                return Done($"try-entry-depth{d}");
            if (ins.OpCode.Code == CilCode.Ret && returnType is not null
                && d != (Expr.KindOf(returnType) == ValueKind.Void ? 0 : 1))
                return Done($"ret-depth{d}");
            if (ins.OpCode.Code == CilCode.Throw && d != 1)
                return Done($"throw-depth{d}");
            if (ins.OpCode.Code == CilCode.Rethrow && d != 0)
                return Done($"rethrow-depth{d}");
            var pops = PopCount(ins);
            var pushes = PushCount(ins);
            if (pops < 0 || pushes < 0)
                return Done($"unknown-stack-effect:{ins.OpCode.Code}:{ins.Operand?.GetType().Name ?? "null"}");
            if (d < pops) return Done($"underflow:{ins.OpCode.Code}:depth{d}");
            var next = d - pops + pushes;
            switch (ins.OpCode.Code)
            {
                case CilCode.Ret or CilCode.Throw or CilCode.Rethrow:
                    break;
                case CilCode.Br or CilCode.Leave:
                    if (ins.Operand is CilInstructionLabel label
                        && label.Instruction is { } target
                        && indexOf.TryGetValue(target, out var ti))
                    {
                        if (ins.OpCode.Code == CilCode.Leave) leaves.Add((i, d, ti));
                        Edge(i, ti, next, ins.OpCode.Code == CilCode.Leave ? "leave" : "br");
                    }
                    else return Done($"bad-target:{ins.OpCode.Code}");
                    break;
                case CilCode.Switch:
                    if (ins.Operand is not CilInstructionLabel[] labels)
                        return Done("switch-operand");
                    foreach (var l in labels)
                    {
                        if (l.Instruction is not { } t
                            || !indexOf.TryGetValue(t, out var si))
                            return Done("bad-target:Switch");
                        Edge(i, si, next, "switch");
                    }
                    Edge(i, i + 1, next, "fallthrough");
                    break;
                default:
                    if (ins.Operand is CilInstructionLabel branchLabel
                        && ins.OpCode.FlowControl == CilFlowControl.ConditionalBranch)
                    {
                        if (branchLabel.Instruction is not { } bt
                            || !indexOf.TryGetValue(bt, out var bi))
                            return Done($"bad-target:{ins.OpCode.Code}");
                        Edge(i, bi, next, "cond");
                    }
                    Edge(i, i + 1, next, "fallthrough");
                    break;
            }
        }
        return Done(null);
    }

    /// <summary>
    /// Routes the single stack value the try path leaves at the
    /// continuation through a fresh local: every value-carrying
    /// predecessor stores it before its leave/branch (or fallthrough),
    /// the handler stores its one proven live-in register value, and the
    /// continuation entry loads it. The routing type must be proven by
    /// every predecessor's producing instruction, agreeing exactly;
    /// conditional value edges, multiple handler values, unknown
    /// producers and any other join mismatch decline untouched.
    /// </summary>
    private static (bool Routed, string Reason) TryRouteContinuationValue(
        EmitContext ctx,
        List<CilInstruction> rebuilt,
        StackAnalysis analysis,
        CilInstruction continuationFirst,
        CilInstruction handlerLeave,
        List<Expr> handlerLiveValues,
        Func<TypeSignature, CilLocalVariable> newLocal,
        TypeSignature? returnType)
    {
        (bool, string) No(string reason) => (false, reason);
        if (analysis.Fatal is { } fatal) return No(fatal);
        var continuationIndex = rebuilt.FindIndex(x => ReferenceEquals(x, continuationFirst));
        if (continuationIndex < 0) return No("continuation-missing");
        // The routed join is the single mismatch target: usually the
        // continuation, sometimes another exit block the try leaves to
        // with a value while the handler leaves elsewhere.
        var mismatchTargets = analysis.Mismatches.Select(m => m.Target).Distinct().ToList();
        if (mismatchTargets.Count != 1)
            return No($"mismatch-targets{mismatchTargets.Count}");
        var contIndex = mismatchTargets[0];
        var handlerLeaveIndex0 = rebuilt.FindIndex(x => ReferenceEquals(x, handlerLeave));
        foreach (var leaf in analysis.Leaves)
        {
            if (leaf.Depth > 1) return No($"leave-depth{leaf.Depth}");
            if (leaf.Depth == 1 && leaf.Target != contIndex) return No("leave-other-target");
        }
        var contEdges = analysis.Edges.Where(e => e.Target == contIndex).ToList();
        if (!contEdges.Any(e => e.Kind == "leave" && e.Depth == 1))
            return No("no-value-leave");
        var handlerEnters = contEdges.Any(
            e => e.Kind == "leave" && e.Depth == 0 && e.Source == handlerLeaveIndex0);
        foreach (var edge in contEdges)
        {
            switch (edge.Kind)
            {
                case "leave" when edge.Depth == 1:
                case "leave" when edge.Depth == 0 && edge.Source == handlerLeaveIndex0:
                case "br" when edge.Depth == 1:
                case "fallthrough" when edge.Depth == 1:
                    break;
                default:
                    return No($"continuation-edge:{edge.Kind}:depth{edge.Depth}");
            }
        }
        if (handlerEnters && handlerLiveValues.Count != 1)
            return No($"handler-values{handlerLiveValues.Count}");

        // Routing type from every value-carrying predecessor's producer.
        TypeSignature? routingType = null;
        var producerOps = new List<string>();
        foreach (var edge in contEdges.Where(e => e.Depth == 1))
        {
            var producerIndex = edge.Kind == "fallthrough" ? edge.Source : edge.Source - 1;
            if (producerIndex < 0) return No("producer-missing");
            var producer = rebuilt[producerIndex];
            producerOps.Add(producer.OpCode.Code.ToString());
            var type = ProducerType(ctx, producer);
            if (type is null) return No($"producer:{producer.OpCode.Code}");
            var pops = PopCount(producer);
            var pushes = PushCount(producer);
            if (analysis.Depth[producerIndex] < 0
                || analysis.Depth[producerIndex] - pops + pushes != 1)
                return No($"producer-depth:{producer.OpCode.Code}");
            if (routingType is null) routingType = type;
            else if (routingType.FullName != type.FullName)
                return No($"producer-types:{Expr.KindOf(routingType)}vs{Expr.KindOf(type)}");
        }
        if (routingType is null) return No("producer-missing");
        var routingKind = Expr.KindOf(routingType);
        if (routingKind == ValueKind.Void || routingType is ByReferenceTypeSignature)
            return No($"routing-kind:{routingKind}");
        if (returnType is not null
            && rebuilt.Skip(contIndex).FirstOrDefault(x => x.OpCode.Code != CilCode.Nop)
                is { OpCode.Code: CilCode.Ret }
            && Expr.KindOf(returnType) != routingKind
            && !(Expr.KindOf(returnType) == ValueKind.Ref && routingKind == ValueKind.Ref))
            return No($"routing-return-kind:{routingKind}vs{Expr.KindOf(returnType)}");

        // Insertions must not be skippable by a branch targeting the
        // instruction they precede.
        var targeted = new HashSet<CilInstruction>(ReferenceEqualityComparer.Instance);
        foreach (var ins in rebuilt)
        {
            if (ins.Operand is CilInstructionLabel label && label.Instruction is { } t)
                targeted.Add(t);
            else if (ins.Operand is CilInstructionLabel[] labels)
                foreach (var l in labels)
                    if (l.Instruction is { } lt) targeted.Add(lt);
        }
        var storeSources = contEdges
            .Where(e => e.Depth == 1 && e.Kind is "leave" or "br")
            .Select(e => e.Source).Distinct().ToList();
        foreach (var source in storeSources)
            if (targeted.Contains(rebuilt[source]))
                return No($"insertion-targeted:{rebuilt[source].OpCode.Code}");
        var handlerLeaveIndex = rebuilt.FindIndex(x => ReferenceEquals(x, handlerLeave));
        if (handlerLeaveIndex < 0) return No("handler-leave-missing");
        if (targeted.Contains(handlerLeave)) return No("insertion-targeted:handler-leave");
        if (handlerEnters && !CanStoreValue(handlerLiveValues[0], routingType))
            return No($"handler-value-form:{handlerLiveValues[0].GetType().Name}:{routingKind}");

        var routingLocal = newLocal(routingType);
        var hasFallthrough = contEdges.Any(e => e.Kind == "fallthrough");
        var entryLoad = new CilInstruction(CilOpCodes.Ldloc, routingLocal);
        var insertions = new List<(int Index, List<CilInstruction> Instructions)>();
        foreach (var source in storeSources)
            insertions.Add((source, [new CilInstruction(CilOpCodes.Stloc, routingLocal)]));
        if (handlerEnters)
        {
            var handlerStore = new List<CilInstruction>();
            if (!EmitStoreValue(handlerStore, handlerLiveValues[0], routingLocal))
                return No("handler-value-emit");
            insertions.Add((handlerLeaveIndex, handlerStore));
        }
        insertions.Add((contIndex, hasFallthrough
            ? [new CilInstruction(CilOpCodes.Stloc, routingLocal), entryLoad]
            : [entryLoad]));
        foreach (var (index, instructions) in insertions.OrderByDescending(x => x.Index))
            rebuilt.InsertRange(index, instructions);
        // Every branch/leave that entered the continuation now enters at
        // the routing load; fallthrough reaches it through its store.
        foreach (var ins in rebuilt)
        {
            if (ins.Operand is CilInstructionLabel label
                && ReferenceEquals(label.Instruction, continuationFirst))
                label.Instruction = entryLoad;
            else if (ins.Operand is CilInstructionLabel[] labels)
                foreach (var l in labels)
                    if (ReferenceEquals(l.Instruction, continuationFirst))
                        l.Instruction = entryLoad;
        }
        return (true,
            $"producer{string.Join("-", producerOps.Distinct().Take(3))}"
            + $":kind{routingKind}:sources{contEdges.Count(e => e.Depth == 1)}"
            + $":fallthrough{(hasFallthrough ? "yes" : "no")}"
            + $":target{(contIndex == continuationIndex ? "continuation" : "exit")}");
    }

    private static TypeSignature? TokenType(EmitContext ctx, object? operand) => operand switch
    {
        TypeSignature sig => sig,
        AsmResolver.DotNet.TypeSpecification spec => spec.Signature,
        AsmResolver.DotNet.ITypeDefOrRef tdr => tdr.ToTypeSignature(
            ((AsmResolver.DotNet.ITypeDescriptor)tdr).Resolve(
                ctx.Module.RuntimeContext, out var resolved)
                == AsmResolver.DotNet.ResolutionStatus.Success
            && resolved?.IsValueType == true),
        _ => null,
    };

    /// <summary>Type of the value an instruction leaves on top of the stack, when named exactly.</summary>
    private static TypeSignature? ProducerType(EmitContext ctx, CilInstruction ins)
    {
        var corlib = ctx.Module.CorLibTypeFactory;
        return ins.OpCode.Code switch
        {
            CilCode.Ldloc or CilCode.Ldloc_S =>
                (ins.Operand as CilLocalVariable)?.VariableType,
            CilCode.Ldarg or CilCode.Ldarg_S =>
                (ins.Operand as AsmResolver.DotNet.Collections.Parameter)?.ParameterType,
            CilCode.Ldfld or CilCode.Ldsfld => ins.Operand switch
            {
                AsmResolver.DotNet.MemberReference { Signature: FieldSignature fs } => fs.FieldType,
                AsmResolver.DotNet.FieldDefinition { Signature: { } fs } => fs.FieldType,
                _ => null,
            },
            CilCode.Call or CilCode.Callvirt or CilCode.Calli =>
                MethodSigOf(ins) is { } sig && sig.ReturnType.FullName != "System.Void"
                    ? sig.ReturnType : null,
            CilCode.Newobj => ins.Operand switch
            {
                AsmResolver.DotNet.MethodDefinition md => TokenType(ctx, md.DeclaringType),
                AsmResolver.DotNet.MemberReference mr => TokenType(ctx, mr.DeclaringType),
                AsmResolver.DotNet.MethodSpecification spec => TokenType(ctx, spec.Method?.DeclaringType),
                _ => null,
            },
            CilCode.Ldstr => corlib.String,
            CilCode.Ldnull => corlib.Object,
            CilCode.Ldc_I4 or CilCode.Ldc_I4_S or CilCode.Ldc_I4_M1
                or CilCode.Ldc_I4_0 or CilCode.Ldc_I4_1 or CilCode.Ldc_I4_2
                or CilCode.Ldc_I4_3 or CilCode.Ldc_I4_4 or CilCode.Ldc_I4_5
                or CilCode.Ldc_I4_6 or CilCode.Ldc_I4_7 or CilCode.Ldc_I4_8 => corlib.Int32,
            CilCode.Ldc_I8 => corlib.Int64,
            CilCode.Ldc_R4 => corlib.Single,
            CilCode.Ldc_R8 => corlib.Double,
            CilCode.Conv_I1 or CilCode.Conv_I2 or CilCode.Conv_I4
                or CilCode.Conv_U1 or CilCode.Conv_U2 or CilCode.Conv_U4 => corlib.Int32,
            CilCode.Conv_I8 or CilCode.Conv_U8 => corlib.Int64,
            CilCode.Conv_R4 => corlib.Single,
            CilCode.Conv_R8 or CilCode.Conv_R_Un => corlib.Double,
            CilCode.Conv_I => corlib.IntPtr,
            CilCode.Conv_U => corlib.UIntPtr,
            CilCode.Box => corlib.Object,
            CilCode.Castclass or CilCode.Isinst or CilCode.Unbox_Any
                or CilCode.Ldobj or CilCode.Ldelem => TokenType(ctx, ins.Operand),
            CilCode.Ldlen or CilCode.Ldelem_I or CilCode.Ldind_I => corlib.IntPtr,
            CilCode.Ldelem_I1 or CilCode.Ldelem_I2 or CilCode.Ldelem_I4
                or CilCode.Ldelem_U1 or CilCode.Ldelem_U2 or CilCode.Ldelem_U4
                or CilCode.Ldind_I1 or CilCode.Ldind_I2 or CilCode.Ldind_I4
                or CilCode.Ldind_U1 or CilCode.Ldind_U2 or CilCode.Ldind_U4 => corlib.Int32,
            CilCode.Ldelem_I8 or CilCode.Ldind_I8 => corlib.Int64,
            CilCode.Ldelem_R4 or CilCode.Ldind_R4 => corlib.Single,
            CilCode.Ldelem_R8 or CilCode.Ldind_R8 => corlib.Double,
            CilCode.Ldelem_Ref or CilCode.Ldind_Ref => corlib.Object,
            CilCode.Newarr => TokenType(ctx, ins.Operand) is { } element
                ? new SzArrayTypeSignature(element) : null,
            _ => null,
        };
    }

    private static AsmResolver.DotNet.Signatures.MethodSignature? MethodSigOf(CilInstruction ins) =>
        ins.Operand switch
        {
            AsmResolver.DotNet.MethodSpecification spec =>
                spec.Method?.Signature as AsmResolver.DotNet.Signatures.MethodSignature,
            AsmResolver.DotNet.MemberReference member =>
                member.Signature as AsmResolver.DotNet.Signatures.MethodSignature,
            AsmResolver.DotNet.MethodDefinition definition => definition.Signature,
            AsmResolver.DotNet.Signatures.MethodSignature direct => direct,
            _ => null,
        };

    private static int PopCount(CilInstruction ins)
    {
        if (ins.OpCode.Code == CilCode.Ret) return 0;
        if (ins.OpCode.StackBehaviourPop == CilStackBehaviour.VarPop)
        {
            var sig = MethodSigOf(ins);
            return sig is null ? -1
                : sig.ParameterTypes.Count + (sig.HasThis ? 1 : 0)
                    - (ins.OpCode.Code == CilCode.Newobj && sig.HasThis ? 1 : 0);
        }
        // PopAll (leave) executes on an empty stack, checked by the caller.
        if (ins.OpCode.StackBehaviourPop == CilStackBehaviour.PopAll) return 0;
        return ins.OpCode.StackBehaviourPop.ToString()
            .Split('_').Count(part => part.StartsWith("Pop", StringComparison.Ordinal)
                && part != "Pop0");
    }

    private static int PushCount(CilInstruction ins)
    {
        if (ins.OpCode.StackBehaviourPush == CilStackBehaviour.VarPush)
        {
            var sig = MethodSigOf(ins);
            return sig is null ? -1
                : ins.OpCode.Code == CilCode.Newobj
                    || sig.ReturnType.FullName != "System.Void" ? 1 : 0;
        }
        return ins.OpCode.StackBehaviourPush.ToString()
            .Split('_').Count(part => part.StartsWith("Push", StringComparison.Ordinal)
                && part != "Push0");
    }

    private static bool KindsCompatible(ValueKind value, ValueKind target) =>
        value == target
        || value is ValueKind.I4 or ValueKind.I8 or ValueKind.Native
            && target is ValueKind.I4 or ValueKind.I8 or ValueKind.Native;

    /// <summary>Whether a handler value can be stored into a local of the given type exactly.</summary>
    private static bool CanStoreValue(Expr value, TypeSignature target)
    {
        var kind = Expr.KindOf(target);
        return value switch
        {
            ConstExpr constant => kind switch
            {
                ValueKind.I4 or ValueKind.I8 or ValueKind.Native => true,
                ValueKind.Ref or ValueKind.Struct or ValueKind.R4 or ValueKind.R8 =>
                    constant.Value == 0,
                _ => false,
            },
            LocalExpr local => KindsCompatible(local.Kind, kind)
                && (kind != ValueKind.Struct
                    || local.Local.VariableType.FullName == target.FullName),
            ConvExpr { Operand: LocalExpr convLocal } conv =>
                KindsCompatible(convLocal.Kind, kind)
                && KindsCompatible(conv.Kind, kind),
            _ => false,
        };
    }

    /// <summary>
    /// Stores a handler value into a local: constants take the target
    /// kind's zero form (null / default struct / float zero, never an
    /// integer constant into a reference or struct slot), locals convert
    /// only between integer widths. False emits nothing usable and the
    /// caller declines.
    /// </summary>
    private static bool EmitStoreValue(
        List<CilInstruction> handler, Expr value, CilLocalVariable local)
    {
        if (!CanStoreValue(value, local.VariableType)) return false;
        var kind = Expr.KindOf(local.VariableType);
        switch (value)
        {
            case ConstExpr constant when kind == ValueKind.Struct:
                handler.Add(new CilInstruction(CilOpCodes.Ldloca, local));
                handler.Add(new CilInstruction(
                    CilOpCodes.Initobj, Expr.TypeToken(local.VariableType)));
                return true;
            case ConstExpr constant:
                handler.Add(kind switch
                {
                    ValueKind.Ref => new CilInstruction(CilOpCodes.Ldnull),
                    ValueKind.R4 => new CilInstruction(CilOpCodes.Ldc_R4, 0f),
                    ValueKind.R8 => new CilInstruction(CilOpCodes.Ldc_R8, 0d),
                    ValueKind.I8 or ValueKind.Native =>
                        new CilInstruction(CilOpCodes.Ldc_I8, constant.Value),
                    _ => new CilInstruction(CilOpCodes.Ldc_I4, (int)constant.Value),
                });
                if (kind == ValueKind.Native)
                    handler.Add(new CilInstruction(CilOpCodes.Conv_I));
                break;
            case LocalExpr source:
                handler.Add(new CilInstruction(CilOpCodes.Ldloc, source.Local));
                AddWidthConversion(handler, source.Kind, kind);
                break;
            case ConvExpr { Operand: LocalExpr convLocal }:
                handler.Add(new CilInstruction(CilOpCodes.Ldloc, convLocal.Local));
                AddWidthConversion(handler, convLocal.Kind, kind);
                break;
            default:
                return false;
        }
        handler.Add(new CilInstruction(CilOpCodes.Stloc, local));
        return true;
    }

    private static void AddWidthConversion(
        List<CilInstruction> handler, ValueKind from, ValueKind to)
    {
        if (from == to) return;
        handler.Add(new CilInstruction(to switch
        {
            ValueKind.I8 => CilOpCodes.Conv_I8,
            ValueKind.Native => CilOpCodes.Conv_I,
            _ => CilOpCodes.Conv_I4,
        }));
    }
}
