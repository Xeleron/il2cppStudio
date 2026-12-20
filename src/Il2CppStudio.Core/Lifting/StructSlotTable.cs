using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;

namespace Il2CppStudio.Core.Lifting;

/// <summary>Struct-typed stack slots (hidden return buffers, by-reference struct arguments), keyed by canonical offset.</summary>
public sealed class StructSlotTable(RegisterTracker regs)
{
    private readonly Dictionary<long, (CilLocalVariable Local, int Size, bool IsMutableLvalue)> _slots = [];
    private readonly Dictionary<NativeBlock, Dictionary<long, (CilLocalVariable Local, int Size, bool IsMutableLvalue)>> _exitSlots = [];
    private readonly HashSet<long> _pathTouched = [];
    private readonly Dictionary<NativeBlock, HashSet<long>> _exitTouched = [];
    private readonly Dictionary<long, Dictionary<TypeSignature, CilLocalVariable>> _firstLocalsBySlot = [];

    public bool TryFind(long key, out CilLocalVariable local, out long fieldOffset) =>
        TryFind(key, out local, out fieldOffset, out _);

    internal bool Overlaps(long key, int size) =>
        _slots.Any(slot => slot.Key < key + size && key < slot.Key + Math.Max(1, slot.Value.Size));

    public bool TryFind(long key, out CilLocalVariable local, out long fieldOffset, out bool isMutableLvalue)
    {
        foreach (var (k, v) in _slots)
        {
            if (key >= k && key < k + Math.Max(1, v.Size))
            {
                local = v.Local;
                fieldOffset = key - k;
                isMutableLvalue = v.IsMutableLvalue;
                return true;
            }
        }
        local = null!;
        fieldOffset = 0;
        isMutableLvalue = false;
        return false;
    }

    public void SaveExit(NativeBlock block)
    {
        _exitSlots[block] = new Dictionary<long, (CilLocalVariable Local, int Size, bool IsMutableLvalue)>(_slots);
        _exitTouched[block] = [.. _pathTouched];
    }

    public void EnterBlock(NativeBlock block, bool isEntry)
    {
        _slots.Clear();
        _pathTouched.Clear();
        if (isEntry) return;

        var liftedPreds = block.Predecessors.Where(_exitSlots.ContainsKey).ToList();
        if (liftedPreds.Count == 0) return;

        foreach (var p in liftedPreds)
            if (_exitTouched.TryGetValue(p, out var touched))
                _pathTouched.UnionWith(touched);

        foreach (var (k, v) in _exitSlots[liftedPreds[0]])
        {
            if (liftedPreds.All(p => _exitSlots[p].TryGetValue(k, out var pv)
                && pv.Local == v.Local && pv.Size == v.Size && pv.IsMutableLvalue == v.IsMutableLvalue))
                _slots[k] = v;
        }
    }

    /// <summary>Unbinds any struct local covering <paramref name="key"/> (the slot is being rebuilt piecewise).</summary>
    public void Forget(long key)
    {
        foreach (var k in _slots.Where(e => key >= e.Key && key < e.Key + Math.Max(1, e.Value.Size)).Select(e => e.Key).ToList())
        {
            _slots.Remove(k);
            _pathTouched.Add(k);
        }
    }

    /// <summary>
    /// Gets or creates the struct local for <paramref name="key"/>. For mutable by-reference (<c>out</c>/<c>ref</c>) slots,
    /// sibling paths that did not touch the slot on a shared ancestor reuse one local so post-branch joins see the merged
    /// value; rvalue temporaries and subsequent overwrites on the same path always allocate a fresh local.
    /// </summary>
    public CilLocalVariable GetOrCreate(long key, TypeSignature type, int size, bool isMutableLvalue = false)
    {
        var local = isMutableLvalue ? GetOrCreateMutableLocal(key, type) : regs.NewLocal(type);
        _slots[key] = (local, size, isMutableLvalue);
        _pathTouched.Add(key);
        return local;
    }

    private CilLocalVariable GetOrCreateMutableLocal(long key, TypeSignature type)
    {
        if (!_firstLocalsBySlot.TryGetValue(key, out var locals))
            _firstLocalsBySlot[key] = locals = new(SignatureComparer.Default);
        if (!_pathTouched.Contains(key) && locals.TryGetValue(type, out var shared)) return shared;
        var local = regs.NewLocal(type);
        locals.TryAdd(type, local);
        return local;
    }
}
