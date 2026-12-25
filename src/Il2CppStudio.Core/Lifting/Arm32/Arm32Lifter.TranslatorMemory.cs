using System.Globalization;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using AsmResolver.PE.DotNet.Metadata.Tables;
using Il2CppStudio.Core.Analysis;
using Il2CppStudio.Core.Diagnostics;
using Il2CppStudio.Core.Disassembly;
using Il2CppStudio.Core.Metadata;
using Il2CppStudio.Core.Registration;

namespace Il2CppStudio.Core.Lifting.Arm32;

public sealed partial class Arm32Lifter
{
    private sealed partial class Translator
    {
        private Expr LoadMemory(ulong pc, string memStr, int size, bool isF, bool isD = false)
        {
            ParseMem(memStr, out var baseReg, out var idxReg, out var disp);
            if (baseReg == "pc")
            {
                var pcVal = PcVal(pc);
                if (idxReg is not null && ReadReg(idxReg) is ConstExpr cOff) disp = cOff.Value;
                var targetVa = unchecked((uint)((long)pcVal + disp));
                if (_v16Usages.TryGetValue(targetVa, out var vu1)) return UsageValue(vu1);
                if (_sym.TryGetUsage(targetVa, out var u)) return UsageValue(u);
                var rdr = _sym.Registration.Reader;
                if (isD && size == 8 && rdr.IsMapped(targetVa))
                {
                    var lo = rdr.ReadU32(targetVa);
                    var hi = rdr.IsMapped(targetVa + 4) ? rdr.ReadU32(targetVa + 4) : 0u;
                    var dVal = BitConverter.Int64BitsToDouble(unchecked((long)(((ulong)hi << 32) | lo)));
                    return new FloatExpr(dVal, false);
                }
                var val = rdr.IsMapped(targetVa) ? rdr.ReadU32(targetVa) : 0;
                if (idxReg is null && _v16Usages.TryGetValue(val, out var vu2)) return UsageValue(vu2);
                if (idxReg is null && _sym.TryGetUsage(val, out var u2)) return UsageValue(u2);
                if (idxReg is not null && rdr.IsWritableData(targetVa) && (_v16Usages.TryGetValue(val, out var vgu) ? vgu : (_sym.TryGetUsage(val, out var gu) ? gu : (MetadataUsage?)null)) is { } gotU)
                {
                    var ge = UsageValue(gotU);
                    _gotValues.Add(ge);
                    return ge;
                }
                return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
            }
            if (baseReg == "sp")
                return ProjectScalarFromStruct(ReadFrameOrSlot(disp - _spDelta, isD ? ValueKind.R8 : isF ? ValueKind.R4 : ValueKind.I4), size, isF, isD);

            var baseExpr = ReadReg(baseReg);
            if (baseExpr is ConstExpr cb)
            {
                var idxConst = idxReg is null ? 0L : (ReadReg(idxReg) is ConstExpr ic ? ic.Value : long.MinValue);
                if (idxConst != long.MinValue)
                {
                    var addr = unchecked((uint)(cb.Value + idxConst + disp));
                    if (_v16InitFlags.Contains(addr)) return new MarkerExpr(MarkerKind.InitFlag, -1, "init_flag");
                    if (idxReg is null && disp == 0 && _v16Usages.TryGetValue(addr, out var lu)) return UsageValue(lu);
                    if (_sym.TryGetUsage(addr, out var u)) return UsageValue(u);
                    var rdr = _sym.Registration.Reader;
                    if (idxReg is not null && size == 4 && rdr.IsMapped(addr))
                    {
                        var val = rdr.ReadU32(addr);
                        if (_v16InitFlags.Contains(val)) return new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{val:X}");
                        if (_v16Usages.TryGetValue(val, out var v16gu)) { var ge = UsageValue(v16gu); _gotValues.Add(ge); return ge; }
                        if (_sym.TryGetUsage(val, out var gu)) { var ge = UsageValue(gu); _gotValues.Add(ge); return ge; }
                        return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
                    }
                    if (idxReg is null && disp == 0 && size == 4 && rdr.IsMapped(addr) && !rdr.IsWritableData(addr))
                    {
                        var val = rdr.ReadU32(addr);
                        if (_v16Usages.TryGetValue(val, out var vlu)) return UsageValue(vlu);
                        if (_sym.TryGetUsage(val, out var vsu)) return UsageValue(vsu);
                        return isF ? new FloatExpr(BitConverter.Int32BitsToSingle((int)val), true) : new ConstExpr(unchecked((int)val), ValueKind.I4);
                    }
                    if (size == 1 && rdr.IsWritableData(addr)) return new MarkerExpr(MarkerKind.InitFlag, -1, $"arm32_init_{addr:X}");
                }
            }
            if (baseExpr is MarkerExpr { Marker: MarkerKind.TypeInfo } && idxReg is null && disp is 0xAD or 0x60 or 0xBF or 0x70)
                return new MarkerExpr(MarkerKind.InitFlag, -1, "cctor_guard");
            if (_gotValues.Contains(baseExpr) && disp == 0 && idxReg is null) return baseExpr;
            if (baseExpr is Array2DElementPtrExpr ptr2d && idxReg is null && disp == 0)
                return new Array2DGetExpr(ptr2d.Array, ptr2d.Idx0, ptr2d.Idx1, ptr2d.ElemType);
            if (baseExpr is StackAddrPlaceholder sp && idxReg is null)
                return ProjectScalarFromStruct(ReadFrameOrSlot(sp.Key + disp, isD ? ValueKind.R8 : isF ? ValueKind.R4 : ValueKind.I4), size, isF, isD);
            var idx = idxReg is null ? null : ReadReg(idxReg);
            return _mem.Load(baseExpr, idx, 1, disp, size)
                   ?? new NativeExpr($"*({baseExpr.Describe()}+0x{disp:X})", isD ? ValueKind.R8 : isF ? ValueKind.R4 : ValueKind.I4);
        }

        private Expr ProjectScalarFromStruct(Expr val, int size, bool isF, bool isD)
        {
            if (val.Kind == ValueKind.Struct && val.Type is not null
                && (size <= 4 || (size == 8 && (isD || isF)))
                && _mem.TypeDefOf(val.Type) is >= 0 and var td
                && _mem.StructField(val, td, 0) is { } fieldExpr)
            {
                return fieldExpr;
            }
            return val;
        }

        private void WriteFrameOrSlot(EmitContext ctx, long key, Expr value, int size)
        {
            if (value is NewObjExpr { IsMaterialized: false } newObj)
            {
                _constSlotValues.Remove(key);
                _pendingNewObjAtSlot[key] = newObj;
                _slots[key] = newObj;
                return;
            }
            _pendingNewObjAtSlot.Remove(key);

            if (value is ConstExpr ce && _frameAnalyzer.Slots.TryGetValue(key, out var si)
                && si.WriteCount <= 1 && !si.WrittenInLoop && !si.AddressTakenForCall)
            {
                _constSlotValues[key] = ce;
                _slots[key] = ce;
                return;
            }
            _constSlotValues.Remove(key);

            if (_frameAnalyzer.PromotedKeys.Contains(key) || _promotedLocals.ContainsKey(key))
            {
                var hintType = value is ConstExpr { Value: 0 } ? null : value.Type;
                if (hintType is null && size == 1) hintType = _f.Boolean;
                else if (hintType is null && value.Kind == ValueKind.R4) hintType = _f.Single;
                else if (hintType is null && value.Kind == ValueKind.R8) hintType = _f.Double;
                else if (hintType is null && value.Kind == ValueKind.I8) hintType = _f.Int64;
                else if (hintType is null && value is not ConstExpr { Value: 0 })
                    hintType = value.Kind == ValueKind.Ref ? _f.Object : _f.Int32;
                var loc = GetOrCreatePromotedLocal(key, hintType, value.Kind);
                if (value is ConstExpr { Value: 0 })
                {
                    var zeroIns = Expr.KindOf(loc.VariableType) switch
                    {
                        ValueKind.Ref => ctx.IL.Add(CilOpCodes.Ldnull),
                        ValueKind.R4 => ctx.IL.Add(CilOpCodes.Ldc_R4, 0f),
                        ValueKind.R8 => ctx.IL.Add(CilOpCodes.Ldc_R8, 0d),
                        ValueKind.I8 => ctx.IL.Add(CilOpCodes.Ldc_I8, 0L),
                        _ => ctx.IL.Add(CilOpCodes.Ldc_I4_0),
                    };
                    if (_promotedZeroOnly.GetValueOrDefault(key))
                        _zeroInits.Add((zeroIns, loc));
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                }
                else
                {
                    Expr.EmitAs(ctx, value, loc.VariableType);
                    ctx.IL.Add(CilOpCodes.Stloc, loc);
                }
                _slots[key] = new LocalExpr(loc);
                if (value is ConstExpr or MarkerExpr)
                    _blockLocalSlotValues[key] = value;
                else
                    _blockLocalSlotValues.Remove(key);
                return;
            }
            _blockLocalSlotValues.Remove(key);
            _slots[key] = value;
        }

        private void SnapshotMemoryReads(EmitContext ctx, Expr skipBase, Expr skipVal)
        {
            static bool NeedsSnapshot(Expr e) => e is IndirectExpr or FieldExpr or StaticFieldExpr or ArrayElementExpr;
            var cache = new Dictionary<Expr, LocalExpr>(ReferenceEqualityComparer.Instance);
            LocalExpr Materialize(Expr e)
            {
                if (cache.TryGetValue(e, out var existing)) return existing;
                var t = e.Type ?? (e.Kind == ValueKind.R8 ? _f.Double : e.Kind == ValueKind.R4 ? _f.Single : e.Kind == ValueKind.I8 ? _f.Int64 : e.Kind == ValueKind.Ref ? _f.Object : _f.Int32);
                var loc = NewLocal(t);
                Expr.EmitAs(ctx, e, t);
                ctx.IL.Add(CilOpCodes.Stloc, loc);
                var le = new LocalExpr(loc);
                cache[e] = le;
                return le;
            }
            foreach (var k in _slots.Keys.ToList())
            {
                var e = _slots[k];
                if (!ReferenceEquals(e, skipBase) && !ReferenceEquals(e, skipVal) && NeedsSnapshot(e))
                    _slots[k] = Materialize(e);
            }
            foreach (var r in _regs.Keys.ToList())
            {
                var e = _regs[r];
                if (!ReferenceEquals(e, skipBase) && !ReferenceEquals(e, skipVal) && NeedsSnapshot(e))
                    _regs[r] = Materialize(e);
            }
        }

        private void StoreMemory(EmitContext ctx, in Arm32Insn ins, string memStr, int size, Expr value)
        {
            ParseMem(memStr, out var baseReg, out var idxReg, out var disp);
            if (baseReg == "sp")
            {
                WriteFrameOrSlot(ctx, disp - _spDelta, value, size);
                return;
            }
            var baseExpr = ReadReg(baseReg);
            if (baseExpr is ConstExpr or MarkerExpr) return;
            if (baseExpr is Array2DElementPtrExpr ptr2d && idxReg is null && disp == 0)
            {
                SnapshotMemoryReads(ctx, baseExpr, value);
                ptr2d.Array.Emit(ctx);
                Expr.EmitAs(ctx, ptr2d.Idx0, _f.Int32);
                Expr.EmitAs(ctx, ptr2d.Idx1, _f.Int32);
                Expr.EmitAs(ctx, value, ptr2d.ElemType);
                var arrSig = ptr2d.Array.Type as ArrayTypeSignature ?? new ArrayTypeSignature(ptr2d.ElemType, 2);
                var mr = new MemberReference(new TypeSpecification(arrSig), "Set",
                    MethodSignature.CreateInstance(_f.Void, [_f.Int32, _f.Int32, ptr2d.ElemType]));
                ctx.IL.Add(CilOpCodes.Call, mr);
                return;
            }
            if (baseExpr is StackAddrPlaceholder sp && idxReg is null)
            {
                WriteFrameOrSlot(ctx, sp.Key + disp, value, size);
                return;
            }
            if (idxReg is null && baseExpr.Kind == ValueKind.Ref && _mem.TypeDefOf(baseExpr.Type) is var ownerTd and >= 0)
            {
                if (_writtenStructSlice.Contains((ownerTd, disp))) return;
                if (value is FieldExpr { Instance: var srcStruct } && Expr.KindOf(srcStruct.Type) == ValueKind.Struct
                    && _mem.FindInstanceField(ownerTd, disp) is { } dstF && _mem.FieldRef(dstF) is { } dstFr
                    && _mem.FieldType(dstF, baseExpr.Type).FullName == srcStruct.Type?.FullName)
                {
                    baseExpr.Emit(ctx);
                    Expr.EmitAs(ctx, srcStruct, srcStruct.Type!);
                    ctx.IL.Add(CilOpCodes.Stfld, dstFr);
                    var structSz = _mem.ValueSize(srcStruct.Type!);
                    for (var off = 4; off < structSz; off += 4)
                        _writtenStructSlice.Add((ownerTd, disp + off));
                    return;
                }
            }
            var idx = idxReg is null ? null : ReadReg(idxReg);
            SnapshotMemoryReads(ctx, baseExpr, value);
            if (_mem.Store(ctx, baseExpr, idx, 1, disp, size, value)) return;
            Unsupported++;
            ctx.IL.Add(CilOpCodes.Ldstr, $"{ins.Mnemonic} {ins.Operands} ; value = {value.Describe()}");
            ctx.IL.Add(CilOpCodes.Call, ctx.Intrinsics.Stmt);
        }

    }
}
