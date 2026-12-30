using Il2CppStudio.Core.Config;
using Iced.Intel;

namespace Il2CppStudio.Core.Lifting;

/// <summary>
/// Architecture-neutral stack frame access descriptor for reaching-definition lifetime-web splitting.
/// </summary>
internal readonly record struct SlotAccess(int BlockId, int AccessId, long Offset, int Size, bool IsWrite, bool IsAddressTaken, MemAccess Access = MemAccess.None)
{
    public bool IsRead => Access != MemAccess.None ? Access.HasFlag(MemAccess.Read) : !IsWrite;
}

/// <summary>
/// Clean-room reaching-definition lifetime-web partitioner for reused native stack slots.
/// When a local frame slot (<c>key &lt; 0</c>) is reused across strictly disjoint reaching-definition
/// webs with no address-taken aliasing, each web after the first receives its own synthetic slot key
/// so conflicting types (e.g., <c>int</c> then <c>Vector3</c>, or <c>Vector3</c> then <c>Quaternion</c>)
/// never fight over a single local slot.
/// </summary>
internal sealed class StackSlotWebMap
{
    internal const long SplitSlotKeyThreshold = -(1L << 38);
    private const long WebStride = 0x10000L;
    private const int MaxTrackedAccesses = 256;

    public static StackSlotWebMap Empty { get; } = new(null);

    private readonly Dictionary<(int InstIndex, long RawKey), long>? _remap;

    private StackSlotWebMap(Dictionary<(int InstIndex, long RawKey), long>? remap, int splitWebCount = 0)
    {
        _remap = remap;
        SplitWebCount = splitWebCount;
    }

    public bool HasSplits => _remap is { Count: > 0 };
    public int SplitWebCount { get; }

    public static bool IsSplitSlotKey(long key) => key <= SplitSlotKeyThreshold;

    /// <summary>Remaps a canonical local frame slot key for the active native instruction, if split.</summary>
    public long RemapKey(int instructionIndex, long canonicalKey)
    {
        if (_remap is null || canonicalKey >= 0) return canonicalKey;
        return _remap.TryGetValue((instructionIndex, canonicalKey), out var mapped) ? mapped : canonicalKey;
    }

    /// <summary>
    /// Computes disjoint lifetime webs for an x86/x64 <see cref="BlockGraph"/>.
    /// Returns <see cref="Empty"/> when no slot has multiple disjoint webs or aliasing is ambiguous.
    /// </summary>
    public static StackSlotWebMap Analyze(BlockGraph graph, int pointerSize)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoStackSplitting)) return Empty;
        var blocks = graph.Blocks;
        if (blocks.Count == 0 || graph.Instructions.Count == 0) return Empty;

        var blockIdOf = new Dictionary<NativeBlock, int>(blocks.Count);
        for (var i = 0; i < blocks.Count; i++) blockIdOf[blocks[i]] = i;

        var edges = new List<(int From, int To)>();
        var accesses = new List<SlotAccess>();
        var dynamicBlocks = new HashSet<int>();
        var blockRspDelta = new Dictionary<int, long> { [0] = 0 };
        var framePtrDelta = new Dictionary<int, long?>();
        var visited = new HashSet<int>();
        var factory = new InstructionInfoFactory();

        // Lightweight linear propagation of RSP delta across reachable blocks.
        var queue = new Queue<int>();
        queue.Enqueue(0);
        while (queue.Count > 0)
        {
            var bi = queue.Dequeue();
            if (!visited.Add(bi)) continue;
            var block = blocks[bi];
            var rspDelta = blockRspDelta[bi];
            long? fpDelta = framePtrDelta.GetValueOrDefault(bi);
            var dynamic = false;

            for (var idx = block.Start; idx < block.End; idx++)
            {
                if (graph.Elided.Contains(idx)) continue;
                var ins = graph.Instructions[idx];
                var m = ins.Mnemonic;

                // Track simple prologue/frame adjustments conservatively.
                if (m == Mnemonic.Push)
                {
                    rspDelta += pointerSize;
                    if (accesses.Count >= MaxTrackedAccesses) return Empty;
                    accesses.Add(new SlotAccess(bi, idx, -rspDelta, pointerSize, IsWrite: true, IsAddressTaken: true));
                    continue;
                }
                if (m == Mnemonic.Pop)
                {
                    // Pop reads the stack slot before adjusting.
                    if (accesses.Count >= MaxTrackedAccesses) return Empty;
                    accesses.Add(new SlotAccess(bi, idx, -rspDelta, pointerSize,
                        IsWrite: false, IsAddressTaken: false, MemAccess.Read));
                    rspDelta -= pointerSize;
                    continue;
                }
                if (m is Mnemonic.Movsb or Mnemonic.Movsw or Mnemonic.Movsd or Mnemonic.Movsq
                    or Mnemonic.Stosb or Mnemonic.Stosw or Mnemonic.Stosd or Mnemonic.Stosq
                    or Mnemonic.Lodsb or Mnemonic.Lodsw or Mnemonic.Lodsd or Mnemonic.Lodsq
                    or Mnemonic.Scasb or Mnemonic.Scasw or Mnemonic.Scasd or Mnemonic.Scasq
                    or Mnemonic.Cmpsb or Mnemonic.Cmpsw or Mnemonic.Cmpsd or Mnemonic.Cmpsq)
                {
                    // Implicit RSI/RDI accesses may alias the frame without
                    // a lea; decline rather than split across them.
                    return Empty;
                }
                if (m is Mnemonic.Sub or Mnemonic.Add && ins.Op0Kind == OpKind.Register
                    && ins.Op0Register is Register.RSP or Register.ESP)
                {
                    if (ins.Op1Kind is OpKind.Immediate8 or OpKind.Immediate8to32 or OpKind.Immediate8to64
                        or OpKind.Immediate32 or OpKind.Immediate32to64)
                    {
                        var imm = unchecked((long)ins.GetImmediate(1));
                        rspDelta += m == Mnemonic.Sub ? imm : -imm;
                        continue;
                    }
                    dynamic = true;
                    break;
                }
                if (m == Mnemonic.Mov && ins.Op0Kind == OpKind.Register && ins.Op1Kind == OpKind.Register
                    && ins.Op0Register is Register.RBP or Register.EBP
                    && ins.Op1Register is Register.RSP or Register.ESP)
                {
                    fpDelta = rspDelta;
                    continue;
                }
                if (m == Mnemonic.Lea && ins.Op0Kind == OpKind.Register
                    && ins.Op0Register is Register.RBP or Register.EBP
                    && ins.MemoryBase is Register.RSP or Register.ESP
                    && ins.MemoryIndex == Register.None)
                {
                    var d = SignExtendDisp(ins, pointerSize);
                    fpDelta = rspDelta - d;
                    continue;
                }

                if (ins.FlowControl is FlowControl.Call or FlowControl.IndirectCall)
                {
                    var winSize = pointerSize == 4 ? 0x30 : 0x60;
                    var winStart = -rspDelta;
                    if (winStart < 0)
                    {
                        var clampedSize = (int)Math.Min(winSize, -winStart);
                        if (accesses.Count >= MaxTrackedAccesses) return Empty;
                        accesses.Add(new SlotAccess(bi, idx, winStart, clampedSize, IsWrite: false, IsAddressTaken: true));
                    }
                    continue;
                }

                // Collect direct stack/frame accesses.
                if (!TryGetFrameAccess(factory, ins, pointerSize, rspDelta, fpDelta, out var key, out var size, out var isWrite, out var isAddrTaken, out var access))
                {
                    // Bail out only if an indexed RSP/ESP/frame-pointer access could alias local slots.
                    if (ins.MemoryIndex != Register.None
                        && (ins.MemoryBase is Register.RSP or Register.ESP
                            || (fpDelta.HasValue && ins.MemoryBase is Register.RBP or Register.EBP)))
                    {
                        return Empty;
                    }
                    continue;
                }

                if (key < 0)
                {
                    if (accesses.Count >= MaxTrackedAccesses) return Empty;
                    accesses.Add(new SlotAccess(bi, idx, key, size, isWrite, isAddrTaken, access));
                }
            }

            if (dynamic)
            {
                dynamicBlocks.Add(bi);
                continue;
            }

            foreach (var succ in block.Successors)
            {
                if (!blockIdOf.TryGetValue(succ, out var si)) continue;
                edges.Add((bi, si));
                if (!blockRspDelta.TryGetValue(si, out var existing))
                {
                    blockRspDelta[si] = rspDelta;
                    framePtrDelta[si] = fpDelta;
                    queue.Enqueue(si);
                }
                else if (existing != rspDelta)
                {
                    // Ambiguous frame depth at join: bail out conservatively.
                    return Empty;
                }
            }
        }

        if (accesses.Count < 2) return Empty;
        return AnalyzeAbstract(accesses, edges, dynamicBlocks);
    }

    private static bool TryGetFrameAccess(
        InstructionInfoFactory factory, in Instruction ins, int pointerSize, long rspDelta, long? fpDelta,
        out long key, out int size, out bool isWrite, out bool isAddrTaken, out MemAccess access)
    {
        key = 0; size = 0; isWrite = false; isAddrTaken = false; access = MemAccess.None;
        if (ins.IsIPRelativeMemoryOperand || ins.MemoryIndex != Register.None) return false;

        long baseDelta;
        if (ins.MemoryBase is Register.RSP or Register.ESP) baseDelta = rspDelta;
        else if (fpDelta.HasValue && ins.MemoryBase is Register.RBP or Register.EBP) baseDelta = fpDelta.Value;
        else return false;

        if (ins.Mnemonic == Mnemonic.Lea)
        {
            if (ins.Op1Kind != OpKind.Memory) return false;
            key = SignExtendDisp(ins, pointerSize) - baseDelta;
            size = 128;
            isAddrTaken = true;
            return true;
        }

        // Direction comes from used-memory analysis, not operand
        // position: cmp/test read through operand 0, RMW reads and
        // writes. Conditional writes may leave the old value, so they
        // count as read+write.
        if (!MemoryAccessClassifier.TryClassify(factory, ins, out var entries))
            return false;
        foreach (var entry in entries)
        {
            if (entry.Base != ins.MemoryBase || entry.Index != Register.None)
                continue;
            key = SignExtendDisp(ins, pointerSize) - baseDelta;
            size = Math.Max(1, entry.Size);
            access = entry.Access.HasFlag(MemAccess.Conditional)
                ? MemAccess.Read | MemAccess.Write
                : entry.Access;
            isWrite = access.HasFlag(MemAccess.Write);
            return true;
        }
        return false;
    }

    private static long SignExtendDisp(in Instruction ins, int pointerSize)
    {
        var disp = unchecked((long)ins.MemoryDisplacement64);
        if (pointerSize == 4 && disp > int.MaxValue) disp = unchecked((int)ins.MemoryDisplacement32);
        return disp;
    }

    /// <summary>
    /// Architecture-independent reaching-definition lifetime-web partitioner.
    /// Groups overlapping byte intervals into webs connected by def→use chains;
    /// assigns disjoint synthetic slot keys whenever a group splits into 2+ independent webs.
    /// </summary>
    internal static StackSlotWebMap AnalyzeAbstract(
        IReadOnlyList<SlotAccess> accesses,
        IReadOnlyList<(int From, int To)> edges,
        IReadOnlySet<int>? dynamicBlocks = null)
    {
        if (accesses.Count < 2) return Empty;

        // Gather poisoned (address-taken or dynamic-block) intervals.
        var poisoned = new List<(long Start, long End)>();
        var maxBlock = 0;
        foreach (var a in accesses)
        {
            if (a.BlockId > maxBlock) maxBlock = a.BlockId;
            if (a.IsAddressTaken || dynamicBlocks?.Contains(a.BlockId) == true)
                poisoned.Add((a.Offset, a.Offset + Math.Max(1, a.Size)));
        }
        foreach (var e in edges)
        {
            if (e.From > maxBlock) maxBlock = e.From;
            if (e.To > maxBlock) maxBlock = e.To;
        }

        // Keep only non-poisoned local accesses.
        var tracked = new List<SlotAccess>();
        var trackedIndices = new List<int>();
        for (var i = 0; i < accesses.Count; i++)
        {
            var a = accesses[i];
            if (a.IsAddressTaken || a.Offset >= 0) continue;
            var start = a.Offset;
            var end = a.Offset + Math.Max(1, a.Size);
            var isPoisoned = false;
            for (var p = 0; p < poisoned.Count; p++)
            {
                if (start < poisoned[p].End && poisoned[p].Start < end)
                {
                    isPoisoned = true;
                    break;
                }
            }
            if (isPoisoned) continue;
            trackedIndices.Add(tracked.Count);
            tracked.Add(a);
        }

        if (tracked.Count < 2) return Empty;

        // Quick bail-out: check if any slot even has >= 2 writes (cannot split with 0 or 1 write).
        var writeCount = 0;
        for (var i = 0; i < tracked.Count; i++)
            if (tracked[i].IsWrite) writeCount++;
        if (writeCount < 2) return Empty;

        // Group accesses by block in appearance order.
        var byBlock = new List<int>[maxBlock + 1];
        var preds = new List<int>[maxBlock + 1];
        for (var i = 0; i <= maxBlock; i++)
        {
            byBlock[i] = [];
            preds[i] = [];
        }
        for (var i = 0; i < tracked.Count; i++)
            byBlock[tracked[i].BlockId].Add(i);
        foreach (var (from, to) in edges)
            if (from >= 0 && from <= maxBlock && to >= 0 && to <= maxBlock)
                preds[to].Add(from);

        // Compute reaching definitions (each write is a def bit indexed by tracked index).
        var writeIds = new List<int>();
        var defBitOf = new int[tracked.Count];
        Array.Fill(defBitOf, -1);
        for (var i = 0; i < tracked.Count; i++)
        {
            if (tracked[i].IsWrite)
            {
                defBitOf[i] = writeIds.Count;
                writeIds.Add(i);
            }
        }
        var numDefs = writeIds.Count;
        if (numDefs < 2 || numDefs > 256) return Empty;
        var wordCount = (numDefs + 63) / 64;

        var inSets = new ulong[maxBlock + 1][];
        var outSets = new ulong[maxBlock + 1][];
        for (var b = 0; b <= maxBlock; b++)
        {
            inSets[b] = new ulong[wordCount];
            outSets[b] = new ulong[wordCount];
        }

        // Iterative fixed-point reaching definitions.
        var changed = true;
        var work = new ulong[wordCount];
        var maxIter = Math.Max(8, (maxBlock + 1) * 4);
        for (var iter = 0; changed && iter < maxIter; iter++)
        {
            changed = false;
            for (var b = 0; b <= maxBlock; b++)
            {
                Array.Clear(work);
                foreach (var p in preds[b])
                {
                    var pOut = outSets[p];
                    for (var w = 0; w < wordCount; w++) work[w] |= pOut[w];
                }
                Array.Copy(work, inSets[b], wordCount);

                foreach (var ti in byBlock[b])
                {
                    var acc = tracked[ti];
                    if (!acc.IsWrite) continue;
                    var aStart = acc.Offset;
                    var aEnd = acc.Offset + Math.Max(1, acc.Size);
                    // Kill any prior def fully covered by this write.
                    for (var d = 0; d < numDefs; d++)
                    {
                        var word = d >> 6;
                        var bit = 1UL << (d & 63);
                        if ((work[word] & bit) == 0) continue;
                        var da = tracked[writeIds[d]];
                        var dStart = da.Offset;
                        var dEnd = da.Offset + Math.Max(1, da.Size);
                        if (aStart <= dStart && aEnd >= dEnd)
                            work[word] &= ~bit;
                    }
                    var myBit = defBitOf[ti];
                    work[myBit >> 6] |= 1UL << (myBit & 63);
                }

                for (var w = 0; w < wordCount; w++)
                {
                    if (outSets[b][w] != work[w])
                    {
                        outSets[b][w] = work[w];
                        changed = true;
                    }
                }
            }
        }

        // Union-Find connecting every reaching def to every overlapping read,
        // and connecting partial-overlapping writes that remain live together.
        var parent = new int[tracked.Count];
        for (var i = 0; i < parent.Length; i++) parent[i] = i;

        int Find(int x)
        {
            while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
            return x;
        }
        void Union(int a, int b)
        {
            var ra = Find(a); var rb = Find(b);
            if (ra != rb) parent[rb] = ra;
        }

        var uninitReads = new HashSet<int>();
        for (var b = 0; b <= maxBlock; b++)
        {
            Array.Copy(inSets[b], work, wordCount);
            foreach (var ti in byBlock[b])
            {
                var acc = tracked[ti];
                var aStart = acc.Offset;
                var aEnd = acc.Offset + Math.Max(1, acc.Size);

                if (acc.IsRead)
                {
                    // Read leg first (RMW observes the prior value):
                    // union with every reaching def overlapping the range.
                    var matchedDef = false;
                    for (var d = 0; d < numDefs; d++)
                    {
                        var word = d >> 6;
                        var bit = 1UL << (d & 63);
                        if ((work[word] & bit) == 0) continue;
                        var dIdx = writeIds[d];
                        var da = tracked[dIdx];
                        var dStart = da.Offset;
                        var dEnd = da.Offset + Math.Max(1, da.Size);
                        if (aStart < dEnd && dStart < aEnd)
                        {
                            Union(ti, dIdx);
                            matchedDef = true;
                        }
                    }
                    if (!matchedDef && !acc.IsAddressTaken)
                        uninitReads.Add(ti);
                }
                if (acc.IsWrite)
                {
                    // Kill covered defs; merge with partially overlapping live defs!
                    for (var d = 0; d < numDefs; d++)
                    {
                        var word = d >> 6;
                        var bit = 1UL << (d & 63);
                        if ((work[word] & bit) == 0) continue;
                        var dIdx = writeIds[d];
                        var da = tracked[dIdx];
                        var dStart = da.Offset;
                        var dEnd = da.Offset + Math.Max(1, da.Size);
                        if (aStart <= dStart && aEnd >= dEnd)
                        {
                            work[word] &= ~bit;
                        }
                        else if (aStart < dEnd && dStart < aEnd)
                        {
                            // Partial overlap: keep both in the same multi-word struct web.
                            Union(ti, dIdx);
                        }
                    }
                    var myBit = defBitOf[ti];
                    work[myBit >> 6] |= 1UL << (myBit & 63);
                }
            }
        }

        // Partition webs into overlapping byte-range clusters (groups).
        // Within each cluster, sort webs deterministically by minimum AccessId.
        var webMembers = new Dictionary<int, List<int>>();
        for (var i = 0; i < tracked.Count; i++)
        {
            var r = Find(i);
            if (!webMembers.TryGetValue(r, out var list))
                webMembers[r] = list = [];
            list.Add(i);
        }

        if (webMembers.Count < 2) return Empty;

        var webInfos = new List<(int Root, long MinOff, long MaxOff, int FirstAccess, List<int> Members)>();
        foreach (var (root, members) in webMembers)
        {
            long minOff = long.MaxValue, maxOff = long.MinValue;
            int firstAcc = int.MaxValue;
            foreach (var mi in members)
            {
                var a = tracked[mi];
                if (a.Offset < minOff) minOff = a.Offset;
                var end = a.Offset + Math.Max(1, a.Size);
                if (end > maxOff) maxOff = end;
                if (a.AccessId < firstAcc) firstAcc = a.AccessId;
            }
            webInfos.Add((root, minOff, maxOff, firstAcc, members));
        }

        // Merge webInfos whose byte intervals overlap into clusters.
        var clusterParent = new int[webInfos.Count];
        for (var i = 0; i < clusterParent.Length; i++) clusterParent[i] = i;
        int CFind(int x)
        {
            while (clusterParent[x] != x) { clusterParent[x] = clusterParent[clusterParent[x]]; x = clusterParent[x]; }
            return x;
        }
        for (var i = 0; i < webInfos.Count; i++)
        {
            for (var j = i + 1; j < webInfos.Count; j++)
            {
                if (webInfos[i].MinOff < webInfos[j].MaxOff && webInfos[j].MinOff < webInfos[i].MaxOff)
                {
                    var ri = CFind(i); var rj = CFind(j);
                    if (ri != rj) clusterParent[rj] = ri;
                }
            }
        }

        var clusters = new Dictionary<int, List<int>>();
        for (var i = 0; i < webInfos.Count; i++)
        {
            var cr = CFind(i);
            if (!clusters.TryGetValue(cr, out var list))
                clusters[cr] = list = [];
            list.Add(i);
        }

        Dictionary<(int InstIndex, long RawKey), long>? remap = null;
        var nextWebId = 1;
        foreach (var cluster in clusters.Values)
        {
            if (cluster.Count < 2) continue;
            // Soundness rules 4 & 5: decline the whole cluster if any web has an uninitialized read
            // (untracked writer) or lacks both a write and a read (outgoing args / dead / spill-only).
            var clusterSafe = true;
            foreach (var wi in cluster)
            {
                var hasWrite = false;
                var hasRead = false;
                foreach (var mi in webInfos[wi].Members)
                {
                    if (uninitReads.Contains(mi)) { clusterSafe = false; break; }
                    if (tracked[mi].IsWrite) hasWrite = true;
                    if (tracked[mi].IsRead) hasRead = true;
                }
                if (!clusterSafe || !hasWrite || !hasRead) { clusterSafe = false; break; }
            }
            if (!clusterSafe) continue;

            cluster.Sort((a, b) => webInfos[a].FirstAccess.CompareTo(webInfos[b].FirstAccess));
            // First web keeps its canonical offsets; webs 1..N receive disjoint synthetic keys.
            for (var wi = 1; wi < cluster.Count; wi++)
            {
                var info = webInfos[cluster[wi]];
                var syntheticBase = SplitSlotKeyThreshold - (long)nextWebId * WebStride;
                nextWebId++;
                remap ??= [];
                foreach (var mi in info.Members)
                {
                    var a = tracked[mi];
                    var sz = Math.Max(1, a.Size);
                    for (var sub = 0; sub < sz; sub++)
                        remap[(a.AccessId, a.Offset + sub)] = syntheticBase + (a.Offset - info.MinOff) + sub;
                }
            }
        }

        return remap is null ? Empty : new StackSlotWebMap(remap, nextWebId - 1);
    }
}
