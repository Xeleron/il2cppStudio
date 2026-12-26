using System.Buffers.Binary;
using System.Collections.Concurrent;
using AsmArm64;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm64;

internal sealed partial class Arm64BlockTranslator
{
    private void SpillLiveOut(EmitContext ctx, Arm64Block block, int branchReadReg = -1)
    {
        var exit = _exit[block] = [];
        _exitSpDelta[block] = _spDelta;
        var liveOutList = block.LiveOut.ToList();
        for (var idx = 0; idx < liveOutList.Count; idx++)
        {
            var r = liveOutList[idx];
            if (!_regs.TryGetValue(r, out var e)) continue;
            exit[r] = e;
            if (e is MarkerExpr or ArgExpr) _lastRemat[r] = e; else _lastRemat.Remove(r);
            var hasJoinSucc = block.Successors.Any(s => s.Predecessors.Count > 1 && s.LiveIn.Contains(r));
            if (hasJoinSucc && e is BinaryExpr
                && TryResolveArrayElementAddress(e, _mem.ArrayDataOffset) is AddressExpr { Target: ArrayElementExpr { Type: { } arrElemType } } elemAddr)
            {
                var biasByRef = arrElemType.MakeByReferenceType();
                var biasLocal = block.Successors.Where(s => s.Predecessors.Count > 1)
                    .Select(s => _joinLocals.GetValueOrDefault((s, r)))
                    .FirstOrDefault(l => l is not null && SignatureComparer.Default.Equals(l.VariableType, biasByRef))
                    ?? SpillLocalFor(r, biasByRef);
                _byRefOffsetBias[biasLocal] = _mem.ArrayDataOffset;
                foreach (var s in block.Successors)
                    if (s.Predecessors.Count > 1 && s.LiveIn.Contains(r))
                        _joinLocals.TryAdd((s, r), biasLocal);
                elemAddr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, biasLocal);
                exit[r] = _regs[r] = new LocalExpr(biasLocal);
                continue;
            }
            if (hasJoinSucc && e.Type is SzArrayTypeSignature szArr
                && block.Successors.Where(s => s.Predecessors.Count > 1).Select(s => _joinLocals.GetValueOrDefault((s, r)))
                    .FirstOrDefault(l => l is not null && _byRefOffsetBias.ContainsKey(l)) is { } existingBiasLocal)
            {
                var elem0Addr = new AddressExpr(new ArrayElementExpr(e, new ConstExpr(0, ValueKind.I4), szArr.BaseType));
                elem0Addr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, existingBiasLocal);
                exit[r] = _regs[r] = new LocalExpr(existingBiasLocal);
                continue;
            }
            if (e is PackedFloatsExpr pf)
            {
                var single = pf.Type ?? _f.Single;
                var pair = block.Successors
                    .Select(s => _entryFloatPairs.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var ep)
                        ? ep : default((CilLocalVariable Lo, CilLocalVariable Hi)?))
                    .FirstOrDefault(p => p is not null) ?? SpillFloatPairFor(r, single);
                if (pf.Lane0 is not LocalExpr l0 || l0.Local != pair.Lo)
                {
                    Expr.EmitAs(ctx, pf.Lane0, pair.Lo.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Lo);
                }
                if (pf.Lane1 is not LocalExpr l1 || l1.Local != pair.Hi)
                {
                    Expr.EmitAs(ctx, pf.Lane1, pair.Hi.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, pair.Hi);
                }
                exit[r] = _regs[r] = new PackedFloatsExpr(new LocalExpr(pair.Lo), new LocalExpr(pair.Hi), single);
                continue;
            }
            if (e is PackedFloat4Expr pf4)
            {
                var single = pf4.Type ?? _f.Single;
                var quad = block.Successors
                    .Select(s => _entryFloat4s.GetValueOrDefault(s) is { } m && m.TryGetValue(r, out var eq)
                        ? eq : default((CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3)?))
                    .FirstOrDefault(q => q is not null) ?? SpillFloat4For(r, single);
                var srcLanes = new[] { pf4.Lane0, pf4.Lane1, pf4.Lane2, pf4.Lane3 };
                var dstLocals = new[] { quad.L0, quad.L1, quad.L2, quad.L3 };
                for (var li = 0; li < 4; li++)
                {
                    if (srcLanes[li] is not LocalExpr ll || ll.Local != dstLocals[li])
                    {
                        Expr.EmitAs(ctx, srcLanes[li], dstLocals[li].VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, dstLocals[li]);
                    }
                }
                exit[r] = _regs[r] = new PackedFloat4Expr(
                    new LocalExpr(quad.L0), new LocalExpr(quad.L1),
                    new LocalExpr(quad.L2), new LocalExpr(quad.L3), single);
                continue;
            }
            if (!hasJoinSucc && block.Successors.All(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r) is null)
                && TryExtractArrayDataBase(e, _mem.ArrayDataOffset, out var arrExpr)
                && arrExpr!.Type is SzArrayTypeSignature arrBaseSig
                && RegisterTracker.IsStorable(arrExpr))
            {
                var arrLocal = SpillLocalFor(r, arrBaseSig);
                if (arrExpr is not LocalExpr ale || ale.Local != arrLocal)
                {
                    var clobbersArrLocal = (_flagLeft is not null && ContainsLocal(_flagLeft, arrLocal))
                        || (_flagRight is not null && ContainsLocal(_flagRight, arrLocal))
                        || (branchReadReg >= 0 && branchReadReg != r && _regs.TryGetValue(branchReadReg, out var brExprA) && ContainsLocal(brExprA, arrLocal))
                        || Enumerable.Range(idx + 1, liveOutList.Count - idx - 1)
                            .Any(j => _regs.TryGetValue(liveOutList[j], out var later) && ContainsLocal(later, arrLocal))
                        || _slots.Values.Any(sv => ContainsLocal(sv, arrLocal));
                    if (clobbersArrLocal)
                    {
                        var snap = NewLocal(arrLocal.VariableType);
                        ctx.IL.Add(CilOpCodes.Ldloc, arrLocal);
                        ctx.IL.Add(CilOpCodes.Stloc, snap);
                        var snapExpr = new LocalExpr(snap);
                        if (_flagLeft is not null) _flagLeft = RewriteLocal(_flagLeft, arrLocal, snapExpr);
                        if (_flagRight is not null) _flagRight = RewriteLocal(_flagRight, arrLocal, snapExpr);
                        if (branchReadReg >= 0 && branchReadReg != r && _regs.TryGetValue(branchReadReg, out var brValA))
                            _regs[branchReadReg] = RewriteLocal(brValA, arrLocal, snapExpr);
                        for (var j = idx + 1; j < liveOutList.Count; j++)
                        {
                            var lr = liveOutList[j];
                            if (_regs.TryGetValue(lr, out var laterVal))
                                _regs[lr] = RewriteLocal(laterVal, arrLocal, snapExpr);
                        }
                        foreach (var sk in _slots.Keys.ToList())
                            _slots[sk] = RewriteLocal(_slots[sk], arrLocal, snapExpr);
                    }
                    Expr.EmitAs(ctx, arrExpr, arrBaseSig);
                    ctx.IL.Add(CilOpCodes.Stloc, arrLocal);
                }
                var preserved = new BinaryExpr(CilOpCodes.Add, new LocalExpr(arrLocal), new ConstExpr(_mem.ArrayDataOffset, ValueKind.I8), ValueKind.I8);
                exit[r] = _regs[r] = preserved;
                if (_flagLeft is not null) _flagLeft = RewriteExact(_flagLeft, e, preserved);
                if (_flagRight is not null) _flagRight = RewriteExact(_flagRight, e, preserved);
                continue;
            }
            if (!hasJoinSucc && block.Successors.All(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r) is null)
                && TryResolveEmbeddedArrayElementAddress(e, _mem.ArrayDataOffset) is AddressExpr { Target: ArrayElementExpr { Type: { } embElemType } } embAddr
                && embElemType is not ByReferenceTypeSignature)
            {
                var byRefLocal = SpillLocalFor(r, embElemType.MakeByReferenceType());
                embAddr.Emit(ctx);
                ctx.IL.Add(CilOpCodes.Stloc, byRefLocal);
                exit[r] = _regs[r] = new LocalExpr(byRefLocal);
                continue;
            }
            if (!RegisterTracker.IsStorable(e))
            {
                if (e is StackAddrPlaceholder spAddr && hasJoinSucc
                    && TryFindStackStruct(spAddr.Key, out var ssStart, out var ssEntry)
                    && ssStart == spAddr.Key)
                {
                    e = new AddressExpr(new LocalExpr(ssEntry.Local));
                }
                var addrElemType = e switch
                {
                    AddressExpr { Target: FieldExpr { Type: { } ft and not ByReferenceTypeSignature } } => ft,
                    AddressExpr { Target: ArrayElementExpr { Type: { } aet and not ByReferenceTypeSignature } } => aet,
                    AddressExpr { Target: LocalExpr { Local.VariableType: { } lt and not ByReferenceTypeSignature } } => lt,
                    _ => null,
                };
                var needsBaseRebase = e is AddressExpr { Target: FieldExpr }
                    && block.Successors.Any(s => s.Predecessors.Count > 1 && s.LiveIn.Contains(r) && s.NonZeroDispRegs.Contains(r));
                if (addrElemType is not null && hasJoinSucc && !needsBaseRebase)
                {
                    var joinSuccs = block.Successors.Where(s => s.Predecessors.Count > 1 && s.LiveIn.Contains(r)).ToList();
                    var onlyReadValue = e is AddressExpr { Target: FieldExpr or ArrayElementExpr } aeTarget
                        && !addrElemType.IsValueType
                        && joinSuccs.Count > 0
                        && joinSuccs.All(s => !s.WrittenOrEscapedRegs.Contains(r) && !s.NonZeroDispRegs.Contains(r) && !s.LiveOut.Contains(r));
                    if (onlyReadValue)
                    {
                        var valTarget = ((AddressExpr)e).Target;
                        var derefLocal = block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null && _derefedRefLocals.Contains(l))
                                         ?? joinSuccs.Select(s => _joinLocals.GetValueOrDefault((s, r))).FirstOrDefault(l => l is not null && _derefedRefLocals.Contains(l))
                                         ?? SpillLocalFor(r, addrElemType);
                        _derefedRefLocals.Add(derefLocal);
                        foreach (var s in joinSuccs)
                            _joinLocals.TryAdd((s, r), derefLocal);
                        Expr.EmitAs(ctx, valTarget, derefLocal.VariableType);
                        ctx.IL.Add(CilOpCodes.Stloc, derefLocal);
                        exit[r] = _regs[r] = new LocalExpr(derefLocal);
                    }
                    else
                    {
                        var byRefType = addrElemType.MakeByReferenceType();
                        var byRefLocal = block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null && SameSpillFamily(l.VariableType, byRefType, e))
                                         ?? block.Successors.Where(s => s.Predecessors.Count > 1)
                                             .Select(s => _joinLocals.GetValueOrDefault((s, r)))
                                             .FirstOrDefault(l => l is not null && SameSpillFamily(l.VariableType, byRefType, e))
                                         ?? SpillLocalFor(r, byRefType);
                        foreach (var s in block.Successors)
                            if (s.Predecessors.Count > 1 && s.LiveIn.Contains(r))
                                _joinLocals.TryAdd((s, r), byRefLocal);
                        e.Emit(ctx);
                        ctx.IL.Add(CilOpCodes.Stloc, byRefLocal);
                        exit[r] = _regs[r] = new LocalExpr(byRefLocal);
                    }
                }
                continue;
            }
            var eType = TypeFor(e);
            var local = block.Successors.Select(s => _entryLocals.GetValueOrDefault(s)?.GetValueOrDefault(r)).FirstOrDefault(l => l is not null)
                        ?? block.Successors.Where(s => s.Predecessors.Count > 1)
                            .Select(s => _joinLocals.GetValueOrDefault((s, r)))
                            .FirstOrDefault(l => l is not null && SameSpillFamily(l.VariableType, eType, e))
                        ?? SpillLocalFor(r, eType);
            foreach (var s in block.Successors)
                if (s.Predecessors.Count > 1 && s.LiveIn.Contains(r))
                    _joinLocals.TryAdd((s, r), local);
            if (e is LocalExpr le && le.Local == local) continue;

            // Preserve `local` if any flag operand, branch register, or later live-out still reads it before we overwrite `local`.
            var clobbersLiveLocal = (_flagLeft is not null && ContainsLocal(_flagLeft, local))
                || (_flagRight is not null && ContainsLocal(_flagRight, local))
                || (branchReadReg >= 0 && branchReadReg != r && _regs.TryGetValue(branchReadReg, out var brExpr) && ContainsLocal(brExpr, local))
                || Enumerable.Range(idx + 1, liveOutList.Count - idx - 1)
                    .Any(j => _regs.TryGetValue(liveOutList[j], out var later) && ContainsLocal(later, local))
                || _slots.Values.Any(sv => ContainsLocal(sv, local));
            if (clobbersLiveLocal)
            {
                var snap = NewLocal(local.VariableType);
                ctx.IL.Add(CilOpCodes.Ldloc, local);
                ctx.IL.Add(CilOpCodes.Stloc, snap);
                var snapExpr = new LocalExpr(snap);
                if (_flagLeft is not null) _flagLeft = RewriteLocal(_flagLeft, local, snapExpr);
                if (_flagRight is not null) _flagRight = RewriteLocal(_flagRight, local, snapExpr);
                if (branchReadReg >= 0 && branchReadReg != r && _regs.TryGetValue(branchReadReg, out var brVal))
                    _regs[branchReadReg] = RewriteLocal(brVal, local, snapExpr);
                for (var j = idx + 1; j < liveOutList.Count; j++)
                {
                    var lr = liveOutList[j];
                    if (_regs.TryGetValue(lr, out var laterVal))
                        _regs[lr] = RewriteLocal(laterVal, local, snapExpr);
                }
                foreach (var sk in _slots.Keys.ToList())
                    _slots[sk] = RewriteLocal(_slots[sk], local, snapExpr);
            }

            if (Expr.KindOf(local.VariableType) is ValueKind.I4 or ValueKind.I8 && e.Kind == ValueKind.Struct
                && TryEmitPackedSmallStruct(ctx, e, local.VariableType))
            {
                ctx.IL.Add(CilOpCodes.Stloc, local);
            }
            else if (Expr.KindOf(local.VariableType) == ValueKind.Struct && _mem.ValueSize(local.VariableType) <= 8
                && e.Kind is ValueKind.I4 or ValueKind.I8 && TryEmitUnpackedSmallStruct(ctx, local.VariableType, e))
            {
                ctx.IL.Add(CilOpCodes.Stloc, local);
            }
            else
            {
                Expr.EmitAs(ctx, e, local.VariableType);
                ctx.IL.Add(CilOpCodes.Stloc, local);
            }
            var isGot = _gotValues.Contains(e) || (e is LocalExpr gel && _gotLocals.Contains(gel.Local));
            if (isGot)
                _gotLocals.Add(local);
            var gotMarker = e as MarkerExpr ?? (e is LocalExpr srcGot && _gotLocalValues.TryGetValue(srcGot.Local, out var gmVal) ? gmVal : null);
            if (isGot && gotMarker is not null)
            {
                if (_gotLocalValues.TryGetValue(local, out var existingGm) && !SameValue(existingGm, gotMarker))
                    _gotLocalValues.Remove(local);
                else
                    _gotLocalValues[local] = gotMarker;
            }
            else
                _gotLocalValues.Remove(local);
            if (!IsRematerializable(e))
            {
                var spilled = new LocalExpr(local);
                if (isGot) _gotValues.Add(spilled);
                exit[r] = _regs[r] = spilled;
                if (_flagLeft is not null) _flagLeft = RewriteExact(_flagLeft, e, spilled);
                if (_flagRight is not null) _flagRight = RewriteExact(_flagRight, e, spilled);
            }
        }
    }

    private ulong[] ComputeLiveAfterMap(List<Arm64Insn> insns, Arm64Block b)
    {
        var count = b.End - b.Start;
        var map = new ulong[count];
        ulong live = 0;
        foreach (var r in b.LiveOut)
            if ((uint)r < 64) live |= 1UL << r;
        var defs = new List<int>(2);
        var reads = new List<int>(4);
        for (var i = b.End - 1; i >= b.Start; i--)
        {
            map[i - b.Start] = live;
            var ins = insns[i].Ins;
            defs.Clear();
            reads.Clear();
            Arm64Lifter.ClassifyOperands(ins, defs, reads);
            if (ins.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR)
            {
                for (var r = 0; r <= 18; r++) live &= ~(1UL << r);
                for (var r = 32; r <= 39; r++) live &= ~(1UL << r);
                for (var r = 48; r <= 63; r++) live &= ~(1UL << r);
                for (var r = 0; r <= 8; r++) live |= 1UL << r;
                for (var r = 32; r <= 39; r++) live |= 1UL << r;
            }
            else
            {
                foreach (var d in defs) if ((uint)d < 64) live &= ~(1UL << d);
                foreach (var r in reads) if ((uint)r < 64) live |= 1UL << r;
            }
        }
        return map;
    }

    private bool IsRegLiveAfterCurInsn(int r)
    {
        if (_curBlockLiveAfter is null || (uint)r >= 64) return false;
        var idx = _curInsnIdx - _curBlockStart;
        if ((uint)idx >= (uint)_curBlockLiveAfter.Length) return true;
        return (_curBlockLiveAfter[idx] & (1UL << r)) != 0;
    }

    private static bool SameFieldRef(Expr a, Expr b) => (a, b) switch
    {
        (FieldExpr fa, FieldExpr fb) => fa.Field.Name == fb.Field.Name
            && SignatureComparer.Default.Equals(fa.Field.DeclaringType, fb.Field.DeclaringType)
            && SameValue(fa.Instance, fb.Instance),
        (StaticFieldExpr sa, StaticFieldExpr sb) => sa.Field.Name == sb.Field.Name
            && SignatureComparer.Default.Equals(sa.Field.DeclaringType, sb.Field.DeclaringType),
        _ => false,
    };

    private static bool ContainsReadOf(Expr root, Expr fieldExpr, Expr? excludeExact)
    {
        if (excludeExact is not null && ReferenceEquals(root, excludeExact)) return false;
        if (root is AddressExpr) return false;
        if (SameFieldRef(root, fieldExpr)) return true;
        return root switch
        {
            FieldExpr fe => ContainsReadOf(fe.Instance, fieldExpr, excludeExact),
            BinaryExpr be => ContainsReadOf(be.Left, fieldExpr, excludeExact) || ContainsReadOf(be.Right, fieldExpr, excludeExact),
            UnaryExpr ue => ContainsReadOf(ue.Operand, fieldExpr, excludeExact),
            ConvExpr ce => ContainsReadOf(ce.Operand, fieldExpr, excludeExact),
            Arm64BitMoveExpr bm => ContainsReadOf(bm.Operand, fieldExpr, excludeExact),
            CompareExpr cmp => ContainsReadOf(cmp.Left, fieldExpr, excludeExact) || ContainsReadOf(cmp.Right, fieldExpr, excludeExact),
            CondSelectExpr cs => ContainsReadOf(cs.Cond, fieldExpr, excludeExact) || ContainsReadOf(cs.TrueVal, fieldExpr, excludeExact) || ContainsReadOf(cs.FalseVal, fieldExpr, excludeExact),
            MathCallExpr mc => mc.Args.Any(a => ContainsReadOf(a, fieldExpr, excludeExact)),
            ArrayElementExpr ae => ContainsReadOf(ae.Array, fieldExpr, excludeExact) || ContainsReadOf(ae.Index, fieldExpr, excludeExact),
            ArrayLengthExpr al => ContainsReadOf(al.Array, fieldExpr, excludeExact),
            StringLengthExpr sl => ContainsReadOf(sl.String, fieldExpr, excludeExact),
            StringCharExpr sc => ContainsReadOf(sc.String, fieldExpr, excludeExact) || ContainsReadOf(sc.Index, fieldExpr, excludeExact),
            IndirectExpr ie => ContainsReadOf(ie.Pointer, fieldExpr, excludeExact),
            IndirectStructExpr ise => ContainsReadOf(ise.Address, fieldExpr, excludeExact),
            StructChunkExpr sc => ContainsReadOf(sc.Source, fieldExpr, excludeExact),
            PackedFloatsExpr pf => ContainsReadOf(pf.Lane0, fieldExpr, excludeExact) || ContainsReadOf(pf.Lane1, fieldExpr, excludeExact),
            PackedFloat4Expr pf4 => ContainsReadOf(pf4.Lane0, fieldExpr, excludeExact) || ContainsReadOf(pf4.Lane1, fieldExpr, excludeExact)
                                     || ContainsReadOf(pf4.Lane2, fieldExpr, excludeExact) || ContainsReadOf(pf4.Lane3, fieldExpr, excludeExact),
            RodataTableLookupExpr rt => ContainsReadOf(rt.Index, fieldExpr, excludeExact),
            _ => false,
        };
    }

    private static Expr RewriteReadOf(Expr root, Expr fieldExpr, Expr? excludeExact, Expr replacement)
    {
        if (excludeExact is not null && ReferenceEquals(root, excludeExact)) return root;
        if (root is AddressExpr) return root;
        if (SameFieldRef(root, fieldExpr)) return replacement;
        return RewriteChildren(root, child => RewriteReadOf(child, fieldExpr, excludeExact, replacement));
    }

    private static Expr RewritePostFieldStore(Expr root, Expr? storedVal, Expr fieldExpr, Expr? inverseExpr)
    {
        if (storedVal is not null && ReferenceEquals(root, storedVal))
            return fieldExpr;
        if (inverseExpr is not null && root is not AddressExpr && SameFieldRef(root, fieldExpr))
            return inverseExpr;
        if (root is AddressExpr) return root;
        return RewriteChildren(root, child => RewritePostFieldStore(child, storedVal, fieldExpr, inverseExpr));
    }

    private static bool ContainsLocal(Expr root, CilLocalVariable local) => root switch
    {
        LocalExpr le => le.Local == local,
        AddressExpr ae => ContainsLocal(ae.Target, local),
        FieldExpr fe => ContainsLocal(fe.Instance, local),
        BinaryExpr be => ContainsLocal(be.Left, local) || ContainsLocal(be.Right, local),
        UnaryExpr ue => ContainsLocal(ue.Operand, local),
        ConvExpr ce => ContainsLocal(ce.Operand, local),
        Arm64BitMoveExpr bm => ContainsLocal(bm.Operand, local),
        CompareExpr cmp => ContainsLocal(cmp.Left, local) || ContainsLocal(cmp.Right, local),
        CondSelectExpr cs => ContainsLocal(cs.Cond, local) || ContainsLocal(cs.TrueVal, local) || ContainsLocal(cs.FalseVal, local),
        MathCallExpr mc => mc.Args.Any(a => ContainsLocal(a, local)),
        ArrayElementExpr ae => ContainsLocal(ae.Array, local) || ContainsLocal(ae.Index, local),
        ArrayLengthExpr al => ContainsLocal(al.Array, local),
        StringLengthExpr sl => ContainsLocal(sl.String, local),
        StringCharExpr sc => ContainsLocal(sc.String, local) || ContainsLocal(sc.Index, local),
        IndirectExpr ie => ContainsLocal(ie.Pointer, local),
        IndirectStructExpr ise => ContainsLocal(ise.Address, local),
        StructChunkExpr sc => ContainsLocal(sc.Source, local),
        PackedFloatsExpr pf => ContainsLocal(pf.Lane0, local) || ContainsLocal(pf.Lane1, local),
        PackedFloat4Expr pf4 => ContainsLocal(pf4.Lane0, local) || ContainsLocal(pf4.Lane1, local)
                                 || ContainsLocal(pf4.Lane2, local) || ContainsLocal(pf4.Lane3, local),
        RodataTableLookupExpr rt => ContainsLocal(rt.Index, local),
        _ => false,
    };

    private static Expr RewriteLocal(Expr root, CilLocalVariable local, Expr replacement)
    {
        if (root is LocalExpr le && le.Local == local) return replacement;
        if (root is AddressExpr) return root;
        return RewriteChildren(root, child => RewriteLocal(child, local, replacement));
    }

    private static Expr RewriteExact(Expr root, Expr oldExpr, Expr newExpr)
    {
        if (ReferenceEquals(root, oldExpr)) return newExpr;
        if (root is AddressExpr) return root;
        return RewriteChildren(root, child => RewriteExact(child, oldExpr, newExpr));
    }

    private static Expr RewriteChildren(Expr root, Func<Expr, Expr> fn)
    {
        switch (root)
        {
            case FieldExpr fe:
            {
                var ni = fn(fe.Instance);
                return ReferenceEquals(ni, fe.Instance) ? fe : new FieldExpr(ni, fe.Field, fe.Type);
            }
            case BinaryExpr be:
            {
                var nl = fn(be.Left);
                var nr = fn(be.Right);
                return ReferenceEquals(nl, be.Left) && ReferenceEquals(nr, be.Right) ? be : new BinaryExpr(be.Op, nl, nr, be.Kind);
            }
            case UnaryExpr ue:
            {
                var no = fn(ue.Operand);
                return ReferenceEquals(no, ue.Operand) ? ue : new UnaryExpr(ue.Op, no);
            }
            case ConvExpr ce:
            {
                var no = fn(ce.Operand);
                return ReferenceEquals(no, ce.Operand) ? ce : new ConvExpr(no, ce.Type);
            }
            case Arm64BitMoveExpr bm:
            {
                var no = fn(bm.Operand);
                return ReferenceEquals(no, bm.Operand) ? bm : new Arm64BitMoveExpr(no, bm.Type);
            }
            case CompareExpr cmp:
            {
                var nl = fn(cmp.Left);
                var nr = fn(cmp.Right);
                return ReferenceEquals(nl, cmp.Left) && ReferenceEquals(nr, cmp.Right) ? cmp : new CompareExpr(cmp.Condition, nl, nr);
            }
            case CondSelectExpr cs:
            {
                var nc = fn(cs.Cond);
                var nt = fn(cs.TrueVal);
                var nf = fn(cs.FalseVal);
                return ReferenceEquals(nc, cs.Cond) && ReferenceEquals(nt, cs.TrueVal) && ReferenceEquals(nf, cs.FalseVal)
                    ? cs
                    : new CondSelectExpr(nc, nt, nf, cs.Type);
            }
            case MathCallExpr mc:
            {
                var changed = false;
                var newArgs = new Expr[mc.Args.Count];
                for (var i = 0; i < mc.Args.Count; i++)
                {
                    newArgs[i] = fn(mc.Args[i]);
                    if (!ReferenceEquals(newArgs[i], mc.Args[i])) changed = true;
                }
                return !changed ? mc : new MathCallExpr(mc.Name, mc.Type!, newArgs) { RoundAwayFromZero = mc.RoundAwayFromZero };
            }
            case ArrayElementExpr ae:
            {
                var na = fn(ae.Array);
                var ni = fn(ae.Index);
                return ReferenceEquals(na, ae.Array) && ReferenceEquals(ni, ae.Index) ? ae : new ArrayElementExpr(na, ni, ae.Type);
            }
            case ArrayLengthExpr al:
            {
                var na = fn(al.Array);
                return ReferenceEquals(na, al.Array) ? al : new ArrayLengthExpr(na);
            }
            case StringLengthExpr sl:
            {
                var ns = fn(sl.String);
                return ReferenceEquals(ns, sl.String) ? sl : new StringLengthExpr(ns);
            }
            case StringCharExpr sc:
            {
                var ns = fn(sc.String);
                var ni = fn(sc.Index);
                return ReferenceEquals(ns, sc.String) && ReferenceEquals(ni, sc.Index) ? sc : new StringCharExpr(ns, ni);
            }
            case IndirectExpr ie:
            {
                var np = fn(ie.Pointer);
                return ReferenceEquals(np, ie.Pointer) ? ie : new IndirectExpr(np, ie.Type);
            }
            case IndirectStructExpr ise:
            {
                var na = fn(ise.Address);
                return ReferenceEquals(na, ise.Address) ? ise : new IndirectStructExpr(ise.Type, na);
            }
            case StructChunkExpr sc:
            {
                var ns = fn(sc.Source);
                return ReferenceEquals(ns, sc.Source) ? sc : new StructChunkExpr(ns, sc.Offset, sc.Size);
            }
            case PackedFloatsExpr pf:
            {
                var n0 = fn(pf.Lane0);
                var n1 = fn(pf.Lane1);
                return ReferenceEquals(n0, pf.Lane0) && ReferenceEquals(n1, pf.Lane1) ? pf : new PackedFloatsExpr(n0, n1, pf.Type!);
            }
            case PackedFloat4Expr pf4:
            {
                var n0 = fn(pf4.Lane0);
                var n1 = fn(pf4.Lane1);
                var n2 = fn(pf4.Lane2);
                var n3 = fn(pf4.Lane3);
                return ReferenceEquals(n0, pf4.Lane0) && ReferenceEquals(n1, pf4.Lane1)
                    && ReferenceEquals(n2, pf4.Lane2) && ReferenceEquals(n3, pf4.Lane3)
                    ? pf4 : new PackedFloat4Expr(n0, n1, n2, n3, pf4.Type!);
            }
            case RodataTableLookupExpr rt:
            {
                var ni = fn(rt.Index);
                return ReferenceEquals(ni, rt.Index) ? rt : new RodataTableLookupExpr(ni, rt.Values, rt.Size, rt.IsFloat, rt.Type!, rt.Body);
            }
            default:
                return root;
        }
    }

    private bool SameSpillFamily(TypeSignature existing, TypeSignature candidate, Expr e)
    {
        if (existing is ByReferenceTypeSignature && candidate is ByReferenceTypeSignature)
            return SignatureComparer.Default.Equals(existing, candidate);
        if (JoinPhiHelpers.AreCompatiblePhiTypes(existing, candidate, e, _mem))
            return true;
        var ek = Expr.KindOf(existing);
        var ck = Expr.KindOf(candidate);
        if (ek is ValueKind.I4 or ValueKind.I8 && ck == ValueKind.Struct && _mem.ValueSize(candidate) <= 8) return true;
        if (ek == ValueKind.Struct && _mem.ValueSize(existing) <= 8 && ck is ValueKind.I4 or ValueKind.I8) return true;
        if (ek is ValueKind.R4 or ValueKind.R8 && ck is ValueKind.R4 or ValueKind.R8) return true;
        return ek == ValueKind.Ref && ck == ValueKind.Ref && (existing.ElementType == AsmResolver.PE.DotNet.Metadata.Tables.ElementType.Object || SignatureComparer.Default.Equals(existing, candidate));
    }

    private (CilLocalVariable Lo, CilLocalVariable Hi) SpillFloatPairFor(int r, TypeSignature single)
    {
        if (_spillFloatPairs.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(single), NewLocal(single));
        _spillFloatPairs[r] = created;
        return created;
    }

    private (CilLocalVariable L0, CilLocalVariable L1, CilLocalVariable L2, CilLocalVariable L3) SpillFloat4For(int r, TypeSignature single)
    {
        if (_spillFloat4s.TryGetValue(r, out var existing)) return existing;
        var created = (NewLocal(single), NewLocal(single), NewLocal(single), NewLocal(single));
        _spillFloat4s[r] = created;
        return created;
    }

    private CilLocalVariable SpillLocalFor(int r, TypeSignature t)
    {
        var key = (r, t.FullName);
        if (_spillLocals.TryGetValue(key, out var existing)) return existing;
        var l = NewLocal(t);
        _spillLocals[key] = l;
        return l;
    }

    private TypeSignature TypeFor(Expr e) => e.Type ?? e.Kind switch
    {
        ValueKind.I4 => _f.Int32,
        ValueKind.R4 => _f.Single,
        ValueKind.R8 => _f.Double,
        ValueKind.Ref => _f.Object,
        ValueKind.Native => _f.IntPtr,
        _ => _f.Int64,
    };

    private static bool IsRematerializable(Expr e) =>
        e is AddressExpr or StackAddrPlaceholder or MarkerExpr or ConstExpr or FloatExpr or StringExpr or ArgExpr or StructChunkExpr { Source: LocalExpr };

    private static bool SameValue(Expr a, Expr b) => ReferenceEquals(a, b) || (a, b) switch
    {
        (LocalExpr x, LocalExpr y) => x.Local == y.Local,
        (AddressExpr x, AddressExpr y) => SameValue(x.Target, y.Target),
        (StackAddrPlaceholder x, StackAddrPlaceholder y) => x.Key == y.Key,
        (FieldExpr x, FieldExpr y) => SameFieldRef(x, y),
        (StaticFieldExpr x, StaticFieldExpr y) => SameFieldRef(x, y),
        (ArrayElementExpr x, ArrayElementExpr y) => SameValue(x.Array, y.Array) && SameValue(x.Index, y.Index),
        (StructChunkExpr x, StructChunkExpr y) => x.Offset == y.Offset && x.Size == y.Size && SameValue(x.Source, y.Source),
        (ArgExpr x, ArgExpr y) => x.Parameter == y.Parameter,
        (ConstExpr x, ConstExpr y) => x.Value == y.Value && x.Kind == y.Kind,
        (FloatExpr x, FloatExpr y) => x.Value.Equals(y.Value) && x.Kind == y.Kind,
        (StringExpr x, StringExpr y) => x.Value == y.Value,
        (MarkerExpr x, MarkerExpr y) => x.Marker == y.Marker && x.Index == y.Index,
        _ => false,
    };

}
