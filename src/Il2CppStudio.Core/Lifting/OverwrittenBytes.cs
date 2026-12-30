using AsmResolver.DotNet.Signatures;
using Iced.Intel;
using Il2CppStudio.Core.Config;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Architecture-neutral memory event following a candidate wide store.</summary>
internal readonly record struct MemEvent(int Offset, int Size, bool IsWrite, bool SameBase, bool IsBarrier, MemAccess Access = MemAccess.None)
{
    public bool IsRead => Access != MemAccess.None ? Access.HasFlag(MemAccess.Read) : !IsWrite;
}

/// <summary>Exact contiguous byte slice of a wide store that survives subsequent overwrites.</summary>
internal readonly record struct SurvivingSlice(int ByteOffset, int ByteLength, bool FullyOverwritten);

/// <summary>
/// Clean-room intra-block surviving-byte analyzer for overlapping wide/unaligned stores.
/// When a 4/8/16-byte store writes across a field boundary or padding gap and a subsequent
/// store to the same base immediately overwrites the leading or trailing bytes with no
/// intervening load/call/branch/escape, this pass computes the exact surviving byte slice.
/// </summary>
internal static class OverwrittenBytesAnalyzer
{
    private const int MaxLookahead = 16;

    /// <summary>
    /// Architecture-neutral surviving byte mask for a store covering <c>[storeOffset, storeOffset + storeSize)</c>.
    /// Bit <c>i</c> is <c>1</c> if byte <c>storeOffset + i</c> may be observed after <paramref name="followingEvents"/>.
    /// </summary>
    internal static ushort ComputeSurvivingMask(int storeOffset, int storeSize, ReadOnlySpan<MemEvent> followingEvents)
    {
        if (storeSize is <= 0 or > 16) return 0;
        var fullMask = storeSize == 16 ? (ushort)0xFFFF : (ushort)((1 << storeSize) - 1);
        ushort liveMask = fullMask;
        ushort observedMask = 0;

        foreach (var ev in followingEvents)
        {
            if (ev.IsBarrier) break;
            if (!ev.SameBase)
            {
                // Potential alias to the same memory: stop conservatively.
                break;
            }

            var overlap = ComputeOverlapMask(storeOffset, storeSize, ev.Offset, ev.Size);
            if (overlap == 0) continue;

            if (ev.IsRead)
            {
                // Read leg first: an RMW observes its own bytes.
                observedMask |= overlap;
            }
            if (ev.IsWrite)
            {
                // Only bytes not yet observed by a preceding read can be trimmed.
                var kill = (ushort)(overlap & ~observedMask);
                liveMask = (ushort)(liveMask & ~kill);
                if (liveMask == 0) break;
            }
        }
        return liveMask;
    }

    private static ushort ComputeOverlapMask(int storeOffset, int storeSize, int otherOffset, int otherSize)
    {
        if (otherSize <= 0) return 0;
        var start = Math.Max(storeOffset, otherOffset);
        var end = Math.Min(storeOffset + storeSize, otherOffset + otherSize);
        if (start >= end) return 0;
        ushort mask = 0;
        for (var b = start; b < end; b++)
            mask |= (ushort)(1 << (b - storeOffset));
        return mask;
    }

    /// <summary>
    /// Analyzes a direct non-indexed x86/x64 store inside <paramref name="block"/> and returns
    /// the surviving contiguous byte slice if strictly narrower than the original store width.
    /// </summary>
    internal static SurvivingSlice? AnalyzeStore(BlockGraph graph, NativeBlock block, int storeIndex)
    {
        if (EnvSwitches.IsOn(EnvSwitches.NoOverwrittenBytes)) return null;
        if (storeIndex < block.Start || storeIndex >= block.End) return null;
        var store = graph.Instructions[storeIndex];
        if (store.Op0Kind != OpKind.Memory || store.IsIPRelativeMemoryOperand
            || store.MemoryIndex != Register.None || store.HasLockPrefix)
            return null;

        var storeSize = store.MemorySize.GetSize();
        if (storeSize is not (2 or 4 or 8 or 16)) return null;

        var baseReg = BlockGraph.Normalize(store.MemoryBase);
        if (baseReg == Register.None) return null;
        var storeDisp = SignDisp(store);
        var fullMask = storeSize == 16 ? (ushort)0xFFFF : (ushort)((1 << storeSize) - 1);

        var factory = new InstructionInfoFactory();
        // The candidate must be a pure store: an RMW/cmp through operand
        // 0 is not trimmable.
        if (!MemoryAccessClassifier.TryClassify(factory, store, out var storeEntries)
            || storeEntries.Count != 1
            || storeEntries[0].Access != MemAccess.Write)
            return null;
        var events = new List<MemEvent>(MaxLookahead);
        var steps = 0;
        for (var i = storeIndex + 1; i < block.End && steps < MaxLookahead; i++)
        {
            if (graph.Elided.Contains(i)) continue;
            steps++;
            var ins = graph.Instructions[i];

            if (ins.FlowControl != FlowControl.Next || ins.HasLockPrefix)
            {
                events.Add(new MemEvent(0, 0, false, false, IsBarrier: true));
                break;
            }

            // If baseReg is modified, later memory ops no longer share the same base.
            if (WritesReg(factory, ins, baseReg))
            {
                events.Add(new MemEvent(0, 0, false, false, IsBarrier: true));
                break;
            }

            if (ins.Mnemonic == Mnemonic.Lea) continue;

            // Every used-memory entry is an event with its true
            // direction, including implicit push/pop/string accesses;
            // an entry on another base may alias and barriers.
            if (!MemoryAccessClassifier.TryClassify(factory, ins, out var entries))
            {
                events.Add(new MemEvent(0, 0, false, false, IsBarrier: true));
                break;
            }
            var aliased = false;
            foreach (var entry in entries)
            {
                var same = entry.Index == Register.None
                    && BlockGraph.Normalize(entry.Base) == baseReg
                    && !entry.Access.HasFlag(MemAccess.Conditional);
                var delta = same ? unchecked((int)(entry.Displacement - storeDisp)) : 0;
                events.Add(new MemEvent(delta, Math.Max(1, entry.Size),
                    IsWrite: entry.Access.HasFlag(MemAccess.Write),
                    SameBase: same, IsBarrier: false, Access: entry.Access));
                if (!same) { aliased = true; break; }
            }
            if (aliased) break;
        }

        if (events.Count == 0) return null;
        var mask = ComputeSurvivingMask(0, storeSize, System.Runtime.InteropServices.CollectionsMarshal.AsSpan(events));
        if (mask == fullMask) return null;
        if (mask == 0) return new SurvivingSlice(0, 0, FullyOverwritten: true);

        // Require surviving live bits to form one contiguous slice.
        var first = -1;
        var last = -1;
        for (var b = 0; b < storeSize; b++)
        {
            if ((mask & (1 << b)) == 0) continue;
            if (first < 0) first = b;
            last = b;
        }
        for (var b = first; b <= last; b++)
            if ((mask & (1 << b)) == 0) return null;

        return new SurvivingSlice(first, last - first + 1, FullyOverwritten: false);
    }

    private static bool WritesReg(InstructionInfoFactory factory, in Instruction ins, Register normalized)
    {
        foreach (var r in factory.GetInfo(ins).GetUsedRegisters())
        {
            if (r.Access is OpAccess.Write or OpAccess.ReadWrite or OpAccess.CondWrite or OpAccess.ReadCondWrite
                && BlockGraph.Normalize(r.Register) == normalized)
                return true;
        }
        return false;
    }

    private static long SignDisp(in Instruction ins)
    {
        var disp = unchecked((long)ins.MemoryDisplacement64);
        if (ArgumentLocations.PointerSize == 4 && disp > int.MaxValue) disp = unchecked((int)ins.MemoryDisplacement32);
        return disp;
    }

    /// <summary>Extracts 3 consecutive float lanes (for a 12-byte <c>Vector3</c> surviving slice).</summary>
    internal static bool TryExtractThreeFloats(Expr value, int byteOffset, out Expr f0, out Expr f1, out Expr f2)
    {
        f0 = f1 = f2 = null!;
        if (byteOffset is not (0 or 4)) return false;
        var startLane = byteOffset / 4;
        if (value is PackedFloat4Expr pf4)
        {
            Expr[] lanes = [pf4.Lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3];
            f0 = lanes[startLane]; f1 = lanes[startLane + 1]; f2 = lanes[startLane + 2];
            return true;
        }
        if (value is VectorConstExpr vc && vc.Lanes.Count >= 4)
        {
            f0 = vc.Lane(startLane); f1 = vc.Lane(startLane + 1); f2 = vc.Lane(startLane + 2);
            return true;
        }
        return false;
    }

    /// <summary>
    /// Slices <paramref name="value"/> to the exact sub-expression spanning
    /// <c>[byteOffset, byteOffset + byteLength)</c>. Returns <c>false</c> when slicing is not exact.
    /// </summary>
    internal static bool TrySliceValue(Expr value, int totalSize, int byteOffset, int byteLength, out Expr sliced)
    {
        sliced = null!;
        if (byteOffset < 0 || byteLength <= 0 || byteOffset + byteLength > totalSize) return false;

        switch (value)
        {
            case PackedFloat4Expr pf4 when totalSize == 16 && byteOffset % 4 == 0:
            {
                Expr[] lanes = [pf4.Lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3];
                var l = byteOffset / 4;
                if (byteLength == 4) { sliced = lanes[l]; return true; }
                if (byteLength == 8 && l <= 2 && pf4.Type is { } ft)
                {
                    sliced = new PackedFloatsExpr(lanes[l], lanes[l + 1], ft);
                    return true;
                }
                return false;
            }
            case VectorConstExpr vc when totalSize == 16 && byteOffset % 4 == 0 && vc.Lanes.Count >= 4:
            {
                var l = byteOffset / 4;
                if (byteLength == 4) { sliced = vc.Lane(l); return true; }
                if (byteLength == 8 && l <= 2 && vc.Type is { } ft)
                {
                    sliced = new PackedFloatsExpr(vc.Lane(l), vc.Lane(l + 1), ft);
                    return true;
                }
                return false;
            }
            case PackedFloatsExpr pf when totalSize == 8 && byteLength == 4:
            {
                if (byteOffset == 0) { sliced = pf.Lane0; return true; }
                if (byteOffset == 4) { sliced = pf.Lane1; return true; }
                return false;
            }
            case PackedIntsExpr pi when totalSize == 8 && byteLength == 4:
            {
                if (byteOffset == 0) { sliced = pi.Lo; return true; }
                if (byteOffset == 4) { sliced = pi.Hi; return true; }
                return false;
            }
            case PackedLanesExpr pl:
            {
                var parts = new List<PackedLane>();
                foreach (var p in pl.Parts)
                {
                    var pEnd = p.Offset + p.Width;
                    var sEnd = byteOffset + byteLength;
                    if (pEnd <= byteOffset || p.Offset >= sEnd) continue;
                    if (p.Offset < byteOffset || pEnd > sEnd) return false;
                    parts.Add(new PackedLane(p.Offset - byteOffset, p.Width, p.Value));
                }
                if (parts.Count == 0) return false;
                if (parts.Count == 1 && parts[0].Offset == 0 && parts[0].Width == byteLength)
                {
                    sliced = parts[0].Value;
                    return true;
                }
                sliced = new PackedLanesExpr(parts, byteLength);
                return true;
            }
            case StructChunkExpr ch:
                sliced = new StructChunkExpr(ch.Source, ch.Offset + byteOffset, byteLength);
                return true;
            case ConstExpr c when byteLength is 1 or 2 or 4 or 8:
            {
                var raw = unchecked((ulong)c.Value) >> (byteOffset * 8);
                var kind = byteLength == 8 ? ValueKind.I8 : ValueKind.I4;
                var val = byteLength switch
                {
                    1 => (long)(raw & 0xFFUL),
                    2 => (long)(raw & 0xFFFFUL),
                    4 => unchecked((int)(raw & 0xFFFFFFFFUL)),
                    _ => unchecked((long)raw),
                };
                sliced = new ConstExpr(val, kind);
                return true;
            }
            case Const128Expr c128 when totalSize == 16 && byteLength is 4 or 8 && byteOffset is 0 or 4 or 8 or 12:
            {
                var word = byteOffset < 8 ? c128.Lo : c128.Hi;
                var shift = (byteOffset % 8) * 8;
                var raw = word >> shift;
                sliced = byteLength == 8
                    ? new ConstExpr(unchecked((long)raw), ValueKind.I8)
                    : new ConstExpr(unchecked((int)(raw & 0xFFFFFFFFUL)), ValueKind.I4);
                return true;
            }
            default:
                if (byteOffset == 0 && value.Kind is ValueKind.I4 or ValueKind.I8 && byteLength is 1 or 2 or 4)
                {
                    sliced = DemandedBits.Simplify(value, DemandedBits.MaskForWidth(byteLength));
                    return true;
                }
                return false;
        }
    }
}
